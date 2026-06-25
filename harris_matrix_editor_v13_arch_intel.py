
import json, zipfile, re, copy, math, xml.etree.ElementTree as ET
import tkinter as tk
from tkinter import filedialog, messagebox, simpledialog
from pathlib import Path
from collections import defaultdict, deque, Counter

APP_TITLE = "Harris Matrix Editor V13 Archaeological Intelligence"
LEFT_MARGIN = 520   # plads til fase-tekst yderst til venstre
TOP_MARGIN = 120
BOX_W, BOX_H = 132, 48
X_STEP, Y_STEP = 184, 108

PALETTE = {
    "Structural": "#B9D7EF",
    "Deposit": "#F8E8A8",
    "Cut": "#F4B2B2",
    "Fill": "#F7C986",
    "Surface": "#C7E9BF",
    "Natural": "#D8D8D8",
    "Geology": "#CFCFCF",
    "Unexcavated": "#C5C5C5",
    "Same context": "#F3B8C8",
    "Unknown": "#F3F3F3",
}

def pnum(s):
    m = re.search(r"\d+", str(s))
    return int(m.group()) if m else 10**9

def is_fake_context(cid):
    return bool(re.fullmatch(r"[AP]\d+", str(cid).strip()))

def norm_id(cid):
    cid = str(cid).strip()
    if cid == "F!10":
        return "F110"
    if cid in ("F8","F29"):
        return "F8=F29"
    if cid in ("U","Unexcavated"):
        return "Unexcavated"
    if cid in ("G","Natural","Geology","Natural/Geology"):
        return "Natural/Geology"
    return cid

def norm_type(t):
    if not t:
        return "Unknown"
    s = str(t).lower()
    if "struct" in s or "wall" in s or "stone" in s or "sten" in s or "bygning" in s:
        return "Structural"
    if "fill" in s:
        return "Fill"
    if "cut" in s:
        return "Cut"
    if "surface" in s or "interface" in s or "top" in s:
        return "Surface"
    if "unexcavated" in s:
        return "Unexcavated"
    if "geology" in s:
        return "Geology"
    if "natural" in s:
        return "Natural"
    if "deposit" in s or "layer" in s or "lag" in s:
        return "Deposit"
    if "=" in str(t):
        return "Same context"
    return str(t) if str(t) in PALETTE else "Unknown"

def infer_type_from_id(nid, old_type=""):
    if nid in ("T","Topsoil"):
        return "Surface"
    if nid == "Unexcavated":
        return "Unexcavated"
    if nid == "Natural/Geology":
        return "Geology"
    if nid in ("F14","F22","F4","F7"):
        return "Structural"
    if nid in ("F21","F104","F8=F29","F1","F2","F3","F5","F6"):
        return "Deposit"
    t = norm_type(old_type)
    return "Deposit" if t == "Unknown" else t

def box_width(label):
    return max(BOX_W, min(300, len(str(label))*8 + 56))

def esc(s):
    return str(s).replace("&","&amp;").replace("<","&lt;").replace(">","&gt;").replace('"',"&quot;")

class V13App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(APP_TITLE)
        self.geometry("1780x1040")
        self.nodes = {}
        self.edges = []
        self.groups = []
        self.phases = []
        self.selected = set()
        self.selected_group = None
        self.selected_phase = None
        self.drag = (0,0)
        self.resizing_group = False
        self.moving_group = False
        self.moving_phase = False
        self.zoom = 1.0
        self.undo_stack = []
        self.last_layout_report = {}
        self._ui()
        self.new_project()

    def _ui(self):
        top = tk.Frame(self)
        top.pack(fill=tk.X)
        buttons = [
            ("Ny/Ryd flade", self.clear_canvas),
            ("Åbn HMCX", self.open_hmcx),
            ("Gem HMCX", self.save_hmcx),
            ("Åbn JSON", self.open_json),
            ("Gem JSON", self.save_json),
            ("Tilføj context", self.add_context),
            ("Tilføj relation", self.add_relation),
            ("Tilføj struktur-boks", self.add_group),
            ("Tilføj fase-linje", self.add_phase),
            ("Ret fase-tekst", self.edit_selected_phase),
            ("Auto-layout V13", self.auto_layout),
            ("Auto-fit faser/bokse", self.auto_annotations),
            ("Rens A/P fejl", self.remove_fake_contexts),
            ("Slet valgte", self.delete_selected),
            ("Fortryd", self.undo),
            ("Analyse", self.validate_show),
            ("PDF", self.export_pdf),
            ("PNG", self.export_png),
            ("SVG", self.export_svg),
            ("Graph", self.export_graph),
            ("Zoom +", lambda:self.set_zoom(self.zoom*1.15)),
            ("Zoom -", lambda:self.set_zoom(self.zoom/1.15)),
            ("Fit", self.fit),
            ("Søg", self.search),
        ]
        for text,cmd in buttons:
            tk.Button(top,text=text,command=cmd).pack(side=tk.LEFT,padx=1,pady=2)

        main = tk.PanedWindow(self, orient=tk.HORIZONTAL)
        main.pack(fill=tk.BOTH, expand=True)

        left = tk.Frame(main)
        main.add(left, stretch="always")
        self.canvas = tk.Canvas(left, bg="white", scrollregion=(0,0,9800,6000))
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        ys = tk.Scrollbar(left, orient=tk.VERTICAL, command=self.canvas.yview)
        ys.pack(side=tk.RIGHT, fill=tk.Y)
        xs = tk.Scrollbar(left, orient=tk.HORIZONTAL, command=self.canvas.xview)
        xs.pack(side=tk.BOTTOM, fill=tk.X)
        self.canvas.configure(yscrollcommand=ys.set, xscrollcommand=xs.set)

        right = tk.Frame(main, width=450)
        main.add(right)
        tk.Label(right, text="V13 Archaeological Intelligence", font=("Segoe UI", 12, "bold")).pack(anchor="w", padx=8, pady=6)
        self.info = tk.Text(right, height=13, width=54)
        self.info.pack(fill=tk.X, padx=8)
        tk.Button(right, text="Opdater valgt", command=self.update_selected).pack(fill=tk.X, padx=8, pady=3)

        tk.Label(right, text="Relationer", font=("Segoe UI", 12, "bold")).pack(anchor="w", padx=8, pady=6)
        self.rels = tk.Listbox(right, height=12, selectmode=tk.EXTENDED)
        self.rels.pack(fill=tk.BOTH, expand=True, padx=8)
        tk.Button(right, text="Slet valgte relationer", command=self.delete_relation).pack(fill=tk.X, padx=8, pady=3)

        tk.Label(right, text="Analyse", font=("Segoe UI", 12, "bold")).pack(anchor="w", padx=8, pady=6)
        self.report = tk.Text(right, height=9, width=54)
        self.report.pack(fill=tk.X, padx=8)

        tk.Label(right, text="Principper", font=("Segoe UI", 12, "bold")).pack(anchor="w", padx=8, pady=6)
        self.legend = tk.Canvas(right, height=255, bg="#FBFBFB")
        self.legend.pack(fill=tk.X, padx=8)
        self.draw_legend()

        self.status = tk.StringVar(value="V13 klar")
        tk.Label(self, textvariable=self.status, anchor="w").pack(fill=tk.X)

        self.canvas.bind("<ButtonPress-1>", self.press)
        self.canvas.bind("<B1-Motion>", self.drag_motion)
        self.canvas.bind("<Double-Button-1>", self.double)
        self.canvas.bind("<MouseWheel>", self.wheel)
        self.canvas.bind("<ButtonPress-3>", self.pan_start)
        self.canvas.bind("<B3-Motion>", self.pan_move)

    def draw_legend(self):
        self.legend.delete("all")
        y=10
        for k,c in PALETTE.items():
            self.legend.create_rectangle(10,y,34,y+16,fill=c,outline="#555")
            self.legend.create_text(44,y+8,text=k,anchor="w",font=("Segoe UI",9))
            y += 20
        y += 8
        lines = [
            ("Topsoil centreret øverst.", True),
            ("Unexcavated centreret nederst.", False),
            ("Natural/Geology under Unexcavated.", False),
            ("Fase-tekst ligger i fri venstre margen.", False),
            ("Fase-linjer/bokse tegnes bag matrixen.", False),
            ("Kun direkte relationer styrer matrixen.", False),
            ("Transitive linjer skjules i layoutet.", False),
        ]
        for txt,bold in lines:
            self.legend.create_text(10,y,text=txt,anchor="w",font=("Segoe UI",9,"bold" if bold else "normal"))
            y += 18

    def sx(self,x): return x*self.zoom
    def sy(self,y): return y*self.zoom
    def ux(self,x): return x/self.zoom
    def uy(self,y): return y/self.zoom

    def snapshot(self):
        return copy.deepcopy((self.nodes,self.edges,self.groups,self.phases,self.last_layout_report))

    def restore(self,s):
        self.nodes,self.edges,self.groups,self.phases,self.last_layout_report = copy.deepcopy(s)
        self.selected=set(); self.selected_group=None; self.selected_phase=None
        self.draw()

    def push_undo(self):
        self.undo_stack.append(self.snapshot())
        if len(self.undo_stack)>90:
            self.undo_stack.pop(0)

    def undo(self):
        if not self.undo_stack:
            messagebox.showinfo("Fortryd","Der er ikke noget at fortryde.")
            return
        self.restore(self.undo_stack.pop())

    def clear_canvas(self):
        if self.nodes and not messagebox.askyesno("Ryd flade","Ryd hele fladen?"):
            return
        self.push_undo()
        self.nodes={}; self.edges=[]; self.groups=[]; self.phases=[]; self.selected=set()
        self.last_layout_report={}
        self.draw()
        self.status.set("Fladen er ryddet")

    def new_project(self):
        self.nodes = {
            "Topsoil":{"id":"Topsoil","label":"Topsoil","type":"Surface","x":LEFT_MARGIN+350,"y":TOP_MARGIN,"w":155,"h":BOX_H},
            "Unexcavated":{"id":"Unexcavated","label":"Unexcavated","type":"Unexcavated","x":LEFT_MARGIN+310,"y":TOP_MARGIN+430,"w":260,"h":BOX_H},
            "Natural/Geology":{"id":"Natural/Geology","label":"Natural/Geology","type":"Geology","x":LEFT_MARGIN+295,"y":TOP_MARGIN+540,"w":280,"h":BOX_H},
        }
        self.edges=[
            {"source":"Topsoil","target":"Unexcavated"},
            {"source":"Unexcavated","target":"Natural/Geology"},
        ]
        self.groups=[]; self.phases=[]; self.selected=set()
        self.last_layout_report={}
        self.draw()

    def is_top(self,nid):
        txt=(nid+" "+str(self.nodes.get(nid,{}).get("label",""))).lower()
        return nid.upper() in ("T","TOP","TOPSOIL") or "topsoil" in txt or "top surface" in txt or "græstørv" in txt

    def is_unexcavated(self,nid):
        txt=(nid+" "+str(self.nodes.get(nid,{}).get("label",""))).lower()
        return nid=="Unexcavated" or norm_type(self.nodes.get(nid,{}).get("type"))=="Unexcavated" or "unexcavated" in txt

    def is_geology(self,nid):
        txt=(nid+" "+str(self.nodes.get(nid,{}).get("label",""))).lower()
        return nid=="Natural/Geology" or norm_type(self.nodes.get(nid,{}).get("type")) in ("Natural","Geology") or "natural" in txt or "geology" in txt

    # ---------- Drawing ----------
    def draw(self):
        self.canvas.delete("all")
        # subtle grid begins after left margin
        for y in range(80,5500,Y_STEP):
            self.canvas.create_line(self.sx(LEFT_MARGIN-20),self.sy(y),self.sx(9300),self.sy(y),fill="#F8F8F8")

        # Phase lines and text first, behind nodes.
        # Text is fixed in far-left free margin so boxes/nodes never cover it.
        for i,p in enumerate(self.phases):
            col="#A58E42" if i!=self.selected_phase else "#C22"
            y=p["y"]
            self.canvas.create_line(self.sx(LEFT_MARGIN-12),self.sy(y),self.sx(9300),self.sy(y),
                                    fill=col,dash=(10,6),width=1.4,tags=("phase",str(i)))
            # background chip behind phase text
            tx=40
            self.canvas.create_rectangle(self.sx(tx-8),self.sy(y-25),self.sx(LEFT_MARGIN-38),self.sy(y-5),
                                         fill="white",outline="",tags=("phase",str(i)))
            self.canvas.create_text(self.sx(tx),self.sy(y-10),text=p.get("name","Fase"),anchor="w",
                                    fill=col,font=("Segoe UI",10,"bold"),tags=("phase",str(i)))

        # structure/construction boxes behind relation lines and nodes
        for i,g in enumerate(self.groups):
            col="#5D84AF" if i!=self.selected_group else "#C22"
            self.canvas.create_rectangle(self.sx(g["x"]),self.sy(g["y"]),self.sx(g["x"]+g["w"]),self.sy(g["y"]+g["h"]),
                                         outline=col,dash=(7,5),width=2,tags=("group",str(i)))
            # label chip inside box, but in top-left corner with white background
            self.canvas.create_rectangle(self.sx(g["x"]+6),self.sy(g["y"]+4),self.sx(g["x"]+260),self.sy(g["y"]+25),
                                         fill="white",outline="",tags=("group",str(i)))
            self.canvas.create_text(self.sx(g["x"]+12),self.sy(g["y"]+18),text=g.get("name","Konstruktion"),
                                    anchor="w",fill=col,font=("Segoe UI",10,"bold"),tags=("group",str(i)))
            self.canvas.create_rectangle(self.sx(g["x"]+g["w"]-12),self.sy(g["y"]+g["h"]-12),
                                         self.sx(g["x"]+g["w"]+2),self.sy(g["y"]+g["h"]+2),
                                         fill=col,outline="",tags=("gresize",str(i)))

        for e in self.edges:
            if e["source"] in self.nodes and e["target"] in self.nodes:
                self.draw_edge(e)
        for n in self.nodes.values():
            self.draw_node(n)
        self.update_panel()

    def draw_edge(self,e):
        a,b=self.nodes[e["source"]],self.nodes[e["target"]]
        x1=a["x"]+a.get("w",BOX_W)/2; y1=a["y"]+a.get("h",BOX_H)
        x2=b["x"]+b.get("w",BOX_W)/2; y2=b["y"]
        mid=(y1+y2)/2
        self.canvas.create_line(self.sx(x1),self.sy(y1),self.sx(x1),self.sy(mid),
                                self.sx(x2),self.sy(mid),self.sx(x2),self.sy(y2),
                                fill="#222",width=max(1,int(1.15*self.zoom)),capstyle=tk.ROUND,joinstyle=tk.ROUND)

    def draw_node(self,n):
        x,y,w,h=n["x"],n["y"],n.get("w",BOX_W),n.get("h",BOX_H)
        col=PALETTE.get(norm_type(n.get("type")),PALETTE["Unknown"])
        outline="#C22" if n["id"] in self.selected else "#333"
        width=2.2 if n["id"] in self.selected else 1.25
        self.canvas.create_rectangle(self.sx(x),self.sy(y),self.sx(x+w),self.sy(y+h),
                                     fill=col,outline=outline,width=width,tags=("node",n["id"]))
        label=str(n.get("label",n["id"]))
        maxchars=max(8,int(w/7))
        if len(label)>maxchars: label=label[:maxchars-1]+"…"
        self.canvas.create_text(self.sx(x+w/2),self.sy(y+h/2),text=label,
                                font=("Segoe UI",8,"bold"),tags=("node",n["id"]))

    def hit(self,event):
        x,y=self.canvas.canvasx(event.x),self.canvas.canvasy(event.y)
        for item in reversed(self.canvas.find_overlapping(x,y,x,y)):
            tags=self.canvas.gettags(item)
            if "node" in tags:
                for t in tags:
                    if t in self.nodes: return ("node",t)
            if "gresize" in tags:
                for t in tags:
                    if t.isdigit(): return ("gresize",int(t))
            if "group" in tags:
                for t in tags:
                    if t.isdigit(): return ("group",int(t))
            if "phase" in tags:
                for t in tags:
                    if t.isdigit(): return ("phase",int(t))
        return None,None

    # ---------- Interaction ----------
    def press(self,event):
        kind,val=self.hit(event)
        self.resizing_group=self.moving_group=self.moving_phase=False
        x,y=self.ux(self.canvas.canvasx(event.x)),self.uy(self.canvas.canvasy(event.y))
        if kind=="node":
            if event.state & 0x0004:
                if val in self.selected: self.selected.remove(val)
                else: self.selected.add(val)
            else:
                self.selected={val}
            n=self.nodes[val]; self.drag=(x-n["x"],y-n["y"])
            self.selected_group=None; self.selected_phase=None
        elif kind=="gresize":
            self.selected=set(); self.selected_group=val; self.resizing_group=True
            g=self.groups[val]; self.drag=(x-(g["x"]+g["w"]),y-(g["y"]+g["h"]))
        elif kind=="group":
            self.selected=set(); self.selected_group=val; self.moving_group=True
            g=self.groups[val]; self.drag=(x-g["x"],y-g["y"])
        elif kind=="phase":
            self.selected=set(); self.selected_phase=val; self.moving_phase=True
            p=self.phases[val]; self.drag=(0,y-p["y"])
        else:
            if not (event.state & 0x0004): self.selected=set()
            self.selected_group=None; self.selected_phase=None
        self.draw()

    def drag_motion(self,event):
        if not (self.selected or self.selected_group is not None or self.selected_phase is not None):
            return
        if not hasattr(self,"_undo_for_drag"):
            self.push_undo(); self._undo_for_drag=True
        x,y=self.ux(self.canvas.canvasx(event.x)),self.uy(self.canvas.canvasy(event.y))
        dx,dy=self.drag
        if self.selected:
            primary=next(iter(self.selected))
            nx=round(x-dx); ny=round(y-dy)
            odx=nx-self.nodes[primary]["x"]; ody=ny-self.nodes[primary]["y"]
            for nid in self.selected:
                self.nodes[nid]["x"]+=odx; self.nodes[nid]["y"]+=ody
        elif self.selected_group is not None:
            g=self.groups[self.selected_group]
            if self.resizing_group:
                g["w"]=max(110,round(x-dx-g["x"])); g["h"]=max(68,round(y-dy-g["y"]))
            elif self.moving_group:
                g["x"]=round(x-dx); g["y"]=round(y-dy)
        elif self.selected_phase is not None:
            self.phases[self.selected_phase]["y"]=round(y-dy)
        self.draw()

    def double(self,event):
        kind,val=self.hit(event)
        if kind=="node":
            self.push_undo()
            n=self.nodes[val]
            lab=simpledialog.askstring("Label","Label:",initialvalue=n.get("label",val),parent=self)
            if lab is None: return
            typ=simpledialog.askstring("Feature Type","Structural / Deposit / Cut / Fill / Surface / Natural / Geology / Unexcavated:",initialvalue=n.get("type","Deposit"),parent=self)
            n["label"]=lab; n["type"]=norm_type(typ); n["w"]=box_width(lab)
        elif kind=="group":
            self.push_undo()
            name=simpledialog.askstring("Struktur-boks","Navn:",initialvalue=self.groups[val].get("name",""),parent=self)
            if name is not None: self.groups[val]["name"]=name
        elif kind=="phase":
            self.push_undo()
            name=simpledialog.askstring("Fase","Navn:",initialvalue=self.phases[val].get("name",""),parent=self)
            if name is not None: self.phases[val]["name"]=name
        self.draw()

    def wheel(self,event): self.set_zoom(self.zoom*(1.08 if event.delta>0 else 1/1.08))
    def set_zoom(self,z): self.zoom=max(0.28,min(2.6,z)); self.draw()
    def pan_start(self,event): self.pan=(event.x,event.y)
    def pan_move(self,event):
        dx=event.x-self.pan[0]; dy=event.y-self.pan[1]
        self.canvas.xview_scroll(int(-dx/2),"units")
        self.canvas.yview_scroll(int(-dy/2),"units")
        self.pan=(event.x,event.y)

    def update_panel(self):
        self.info.delete("1.0",tk.END)
        if len(self.selected)==1:
            nid=next(iter(self.selected)); n=self.nodes[nid]
            self.info.insert("1.0",f"id={n['id']}\nlabel={n.get('label','')}\ntype={n.get('type','')}\nx={n.get('x',0)}\ny={n.get('y',0)}\nw={n.get('w',BOX_W)}\n")
        elif len(self.selected)>1:
            self.info.insert("1.0",f"{len(self.selected)} contexts valgt\nCtrl+klik vælger/fravælger.\nSlet valgte sletter alle valgte contexts.\n")
        elif self.selected_group is not None:
            g=self.groups[self.selected_group]
            self.info.insert("1.0",f"group={g.get('name','')}\nx={g.get('x',0)}\ny={g.get('y',0)}\nw={g.get('w',0)}\nh={g.get('h',0)}\n")
        elif self.selected_phase is not None:
            p=self.phases[self.selected_phase]
            self.info.insert("1.0",f"phase={p.get('name','')}\ny={p.get('y',0)}\n")
        self.rels.delete(0,tk.END)
        if len(self.selected)==1:
            nid=next(iter(self.selected))
            for i,e in enumerate(self.edges):
                if e["source"]==nid or e["target"]==nid:
                    self.rels.insert(tk.END,f"{i}: {e['source']} over {e['target']}")
        self.report.delete("1.0",tk.END)
        if self.last_layout_report:
            r=self.last_layout_report
            lines=[
                f"Contexts: {len(self.nodes)}",
                f"Relationer: {len(self.edges)}",
                f"Layout-relationer: {r.get('layout_edges',0)}",
                f"Transitive skjult: {r.get('transitive_removed',0)}",
                f"A/P fjernet: {r.get('fake_removed',0)}",
                f"Cykler ignoreret: {len(r.get('cycle_removed',[]))}",
                f"Topsoil/unexcavated centreret: ja",
            ]
            self.report.insert("1.0","\n".join(lines))

    def update_selected(self):
        self.push_undo()
        d={}
        for line in self.info.get("1.0",tk.END).splitlines():
            if "=" in line:
                k,v=line.split("=",1); d[k.strip()]=v.strip()
        if len(self.selected)==1:
            old=next(iter(self.selected)); n=self.nodes[old]
            new=norm_id(d.get("id",old))
            if new!=old:
                if is_fake_context(new):
                    messagebox.showerror("Fejl","A/P pseudo-contexts må ikke bruges som Harris contexts.")
                    return
                if new in self.nodes:
                    messagebox.showerror("Fejl","ID findes allerede.")
                    return
                self.nodes[new]=self.nodes.pop(old); self.nodes[new]["id"]=new
                for e in self.edges:
                    if e["source"]==old: e["source"]=new
                    if e["target"]==old: e["target"]=new
                self.selected={new}; n=self.nodes[new]
            if "label" in d: n["label"]=d["label"]; n["w"]=box_width(d["label"])
            if "type" in d: n["type"]=norm_type(d["type"])
            for k in ("x","y","w"):
                if k in d:
                    try: n[k]=float(d[k])
                    except Exception: pass
        elif self.selected_group is not None:
            g=self.groups[self.selected_group]
            if "group" in d: g["name"]=d["group"]
            for k in ("x","y","w","h"):
                if k in d:
                    try: g[k]=float(d[k])
                    except Exception: pass
        elif self.selected_phase is not None:
            p=self.phases[self.selected_phase]
            if "phase" in d: p["name"]=d["phase"]
            if "y" in d:
                try: p["y"]=float(d["y"])
                except Exception: pass
        self.draw()

    def edit_selected_phase(self):
        if self.selected_phase is None:
            messagebox.showinfo("Fase", "Vælg en fase-linje først, eller dobbeltklik direkte på fase-teksten.")
            return
        self.push_undo()
        p=self.phases[self.selected_phase]
        name=simpledialog.askstring("Ret fase-tekst","Fase-tekst:",initialvalue=p.get("name","Fase"),parent=self)
        if name is not None:
            p["name"]=name
        self.draw()

    # ---------- Editing ----------
    def add_context(self):
        cid=norm_id(simpledialog.askstring("Ny context","Context ID:",parent=self) or "")
        if not cid: return
        if is_fake_context(cid):
            messagebox.showerror("Fejl","A/P pseudo-contexts må ikke oprettes som Harris contexts.")
            return
        if cid in self.nodes:
            messagebox.showerror("Fejl","Findes allerede.")
            return
        typ=simpledialog.askstring("Feature Type","Structural / Deposit / Cut / Fill:",initialvalue="Deposit",parent=self) or "Deposit"
        self.push_undo()
        self.nodes[cid]={"id":cid,"label":cid,"type":norm_type(typ),"x":LEFT_MARGIN,"y":TOP_MARGIN,"w":box_width(cid),"h":BOX_H}
        self.draw()

    def add_relation(self):
        a=norm_id(simpledialog.askstring("Relation","Yngre / over:",parent=self) or "")
        b=norm_id(simpledialog.askstring("Relation","Ældre / under:",parent=self) or "")
        if not a or not b: return
        if is_fake_context(a) or is_fake_context(b):
            messagebox.showerror("Fejl","A/P pseudo-contexts må ikke bruges i relationer.")
            return
        self.push_undo()
        self.ensure(a); self.ensure(b)
        if not any(e["source"]==a and e["target"]==b for e in self.edges):
            self.edges.append({"source":a,"target":b})
        self.draw()

    def ensure(self,cid):
        if cid not in self.nodes:
            self.nodes[cid]={"id":cid,"label":cid,"type":infer_type_from_id(cid),"x":LEFT_MARGIN,"y":TOP_MARGIN,"w":box_width(cid),"h":BOX_H}

    def add_group(self):
        name=simpledialog.askstring("Struktur/konstruktion","Navn:",initialvalue="Konstruktion",parent=self)
        if name:
            self.push_undo()
            self.groups.append({"name":name,"x":LEFT_MARGIN+140,"y":TOP_MARGIN+170,"w":450,"h":230})
            self.draw()

    def add_phase(self):
        name=simpledialog.askstring("Fase-linje","Navn:",initialvalue="Fase",parent=self)
        if name:
            self.push_undo()
            self.phases.append({"name":name,"y":TOP_MARGIN+260})
            self.draw()

    def delete_selected(self):
        if not (self.selected or self.selected_group is not None or self.selected_phase is not None):
            return
        self.push_undo()
        if self.selected:
            doomed=set(self.selected)
            for nid in doomed:
                self.nodes.pop(nid,None)
            self.edges=[e for e in self.edges if e["source"] not in doomed and e["target"] not in doomed]
            self.selected=set()
        elif self.selected_group is not None:
            del self.groups[self.selected_group]; self.selected_group=None
        elif self.selected_phase is not None:
            del self.phases[self.selected_phase]; self.selected_phase=None
        self.draw()

    def delete_relation(self):
        sel=list(self.rels.curselection())
        if not sel: return
        self.push_undo()
        idxs=sorted([int(self.rels.get(i).split(":",1)[0]) for i in sel], reverse=True)
        for idx in idxs:
            if 0 <= idx < len(self.edges):
                del self.edges[idx]
        self.draw()

    def remove_fake_contexts(self):
        fake=[n for n in self.nodes if is_fake_context(n)]
        if not fake:
            messagebox.showinfo("Rens","Ingen A/P pseudo-contexts fundet.")
            return
        self.push_undo()
        for n in fake:
            self.nodes.pop(n,None)
        self.edges=[e for e in self.edges if e["source"] not in fake and e["target"] not in fake]
        self.last_layout_report["fake_removed"]=self.last_layout_report.get("fake_removed",0)+len(fake)
        self.draw()
        messagebox.showinfo("Rens",f"Fjernede {len(fake)} A/P pseudo-contexts.")

    # ---------- V13 Engine ----------
    def raw_clean_edges(self):
        clean=[]
        for e in self.edges:
            a,b=e["source"],e["target"]
            if a not in self.nodes or b not in self.nodes or a==b:
                continue
            if is_fake_context(a) or is_fake_context(b):
                continue
            if self.is_geology(a):
                continue
            if self.is_top(b):
                continue
            if self.is_unexcavated(a) and not self.is_geology(b):
                continue
            clean.append((a,b))
        return list(dict.fromkeys(clean))

    def transitive_reduction(self, edge_list):
        edges=set(edge_list)
        g=defaultdict(set)
        for a,b in edges:
            g[a].add(b)
        def reaches(start,target,skip):
            q=deque([start]); seen={start}
            while q:
                n=q.popleft()
                for m in g.get(n,set()):
                    if (n,m)==skip:
                        continue
                    if m==target:
                        return True
                    if m not in seen:
                        seen.add(m); q.append(m)
            return False
        removed=[]
        for a,b in list(edges):
            if reaches(a,b,(a,b)):
                edges.remove((a,b))
                g[a].discard(b)
                removed.append((a,b))
        return list(edges), removed

    def add_boundary_anchors(self, edge_list):
        out=list(dict.fromkeys(edge_list))
        indeg=Counter(b for a,b in out)
        outdeg=Counter(a for a,b in out)
        tops=[n for n in self.nodes if self.is_top(n)]
        unex=[n for n in self.nodes if self.is_unexcavated(n)]
        geol=[n for n in self.nodes if self.is_geology(n)]
        top=tops[0] if tops else None
        u=unex[0] if unex else None
        g=geol[0] if geol else None
        for n in self.nodes:
            if is_fake_context(n) or n in (top,u,g):
                continue
            if top and indeg[n]==0:
                out.append((top,n))
            if u and outdeg[n]==0:
                out.append((n,u))
        out=[(a,b) for a,b in out if not (a==u and b!=g)]
        if u and g and (u,g) not in out:
            out.append((u,g))
        return list(dict.fromkeys(out))

    def find_and_remove_cycles(self, edges):
        edges=list(edges); removed=[]
        while True:
            g=defaultdict(list)
            for a,b in edges: g[a].append(b)
            temp=set(); perm=set(); cyc=[]
            def visit(n,path):
                nonlocal cyc
                if cyc: return
                if n in temp:
                    cyc=path[path.index(n):]+[n] if n in path else path+[n]
                    return
                if n in perm: return
                temp.add(n)
                for m in g.get(n,[]):
                    visit(m,path+[n])
                temp.remove(n); perm.add(n)
            for n in self.nodes:
                visit(n,[])
                if cyc: break
            if not cyc: break
            cyc_edges=list(zip(cyc,cyc[1:]))
            cand=cyc_edges[-1]
            for e in cyc_edges:
                if e != ("Unexcavated","Natural/Geology") and pnum(e[0]) > pnum(e[1]):
                    cand=e; break
            if cand in edges:
                edges.remove(cand); removed.append(cand)
            else:
                break
        return edges, removed

    def build_layout_graph(self):
        fake=[n for n in self.nodes if is_fake_context(n)]
        for n in fake:
            self.nodes.pop(n,None)
        self.edges=[e for e in self.edges if e["source"] not in fake and e["target"] not in fake]
        raw=self.raw_clean_edges()
        reduced, transitive_removed = self.transitive_reduction(raw)
        anchored=self.add_boundary_anchors(reduced)
        final, cycle_removed = self.find_and_remove_cycles(anchored)
        self.last_layout_report={
            "fake_removed": len(fake),
            "raw_edges": len(raw),
            "transitive_removed": len(transitive_removed),
            "cycle_removed": cycle_removed,
            "layout_edges": len(final),
        }
        return final

    def compute_levels(self, edges):
        children=defaultdict(list)
        indeg={n:0 for n in self.nodes}
        for a,b in edges:
            if a in self.nodes and b in self.nodes:
                children[a].append(b)
                indeg[b]=indeg.get(b,0)+1
                indeg.setdefault(a,0)
        q=deque([n for n,d in indeg.items() if d==0])
        level={n:0 for n in self.nodes}
        seen=set()
        while q:
            n=q.popleft(); seen.add(n)
            for m in children[n]:
                level[m]=max(level[m],level[n]+1)
                indeg[m]-=1
                if indeg[m]==0:
                    q.append(m)
        default_mid=max(1,max(level.values())//2 if level else 1)
        for n in self.nodes:
            if n not in seen and not self.is_top(n) and not self.is_unexcavated(n) and not self.is_geology(n):
                level[n]=default_mid
        max_exc=max([level[n] for n in self.nodes if not self.is_unexcavated(n) and not self.is_geology(n)] or [0])
        for n in self.nodes:
            if self.is_top(n):
                level[n]=0
            elif self.is_unexcavated(n):
                level[n]=max_exc+2
            elif self.is_geology(n):
                level[n]=max_exc+3
            else:
                level[n]=max(1,level[n])
        return level

    def order_buckets(self, level, edges):
        buckets=defaultdict(list)
        for n,l in level.items():
            buckets[l].append(n)
        parents=defaultdict(list); children=defaultdict(list)
        for a,b in edges:
            parents[b].append(a); children[a].append(b)

        positions={}
        for lev in sorted(buckets):
            arr=buckets[lev]
            def parent_bary(n):
                ps=[positions[p] for p in parents[n] if p in positions]
                if ps: return sum(ps)/len(ps)
                return pnum(n)/10000
            arr=sorted(arr,key=lambda n:(parent_bary(n), self.branch_priority(n), pnum(n), n))
            for i,n in enumerate(arr): positions[n]=i
            buckets[lev]=arr

        for lev in sorted(buckets, reverse=True):
            arr=buckets[lev]
            def child_bary(n):
                cs=[positions[c] for c in children[n] if c in positions]
                if cs: return sum(cs)/len(cs)
                return positions.get(n,0)
            arr=sorted(arr,key=lambda n:(child_bary(n), positions.get(n,0), self.branch_priority(n), pnum(n), n))
            for i,n in enumerate(arr): positions[n]=i
            buckets[lev]=arr
        return buckets

    def branch_priority(self,n):
        if n in ("F14","F21","F5","F4"):
            return 0
        if n in ("F7","F22"):
            return 1
        if n in ("Unexcavated","Natural/Geology"):
            return 99
        return 5

    def auto_layout(self):
        self.push_undo()
        edges=self.build_layout_graph()
        level=self.compute_levels(edges)
        buckets=self.order_buckets(level,edges)

        # First assign all non-anchor nodes.
        for lev in sorted(buckets):
            arr=[n for n in buckets[lev] if not self.is_top(n) and not self.is_unexcavated(n) and not self.is_geology(n)]
            for i,nid in enumerate(arr):
                self.nodes[nid]["x"]=LEFT_MARGIN+i*X_STEP
                self.nodes[nid]["y"]=TOP_MARGIN+lev*Y_STEP
                self.nodes[nid]["w"]=box_width(self.nodes[nid].get("label",nid))
                self.nodes[nid]["h"]=BOX_H

        # Center anchors over/under the full matrix width.
        normal_nodes=[n for n in self.nodes if not self.is_top(n) and not self.is_unexcavated(n) and not self.is_geology(n)]
        if normal_nodes:
            minx=min(self.nodes[n]["x"] for n in normal_nodes)
            maxx=max(self.nodes[n]["x"]+self.nodes[n].get("w",BOX_W) for n in normal_nodes)
            center=(minx+maxx)/2
        else:
            center=LEFT_MARGIN+400
        for nid in list(self.nodes):
            if self.is_top(nid):
                self.nodes[nid]["w"]=box_width(self.nodes[nid].get("label",nid))
                self.nodes[nid]["x"]=center-self.nodes[nid]["w"]/2
                self.nodes[nid]["y"]=TOP_MARGIN
            elif self.is_unexcavated(nid):
                self.nodes[nid]["w"]=280
                self.nodes[nid]["x"]=center-140
                self.nodes[nid]["y"]=TOP_MARGIN+level[nid]*Y_STEP
            elif self.is_geology(nid):
                self.nodes[nid]["w"]=300
                self.nodes[nid]["x"]=center-150
                self.nodes[nid]["y"]=TOP_MARGIN+level[nid]*Y_STEP

        self.auto_annotations(level)
        self.draw(); self.fit()
        msg="V13 auto-layout færdig"
        if self.last_layout_report.get("transitive_removed"):
            msg += f" — skjulte {self.last_layout_report['transitive_removed']} transitive linjer"
        self.status.set(msg)

    def auto_annotations(self, level=None):
        if level is None:
            level={n:int((self.nodes[n]["y"]-TOP_MARGIN)/Y_STEP) for n in self.nodes}
        maxlev=max(level.values()) if level else 7
        if not self.phases:
            # Put phase lines between levels; keep text in left margin.
            self.phases=[
                {"name":"Sen tildækning / post-abandonment","y":TOP_MARGIN+Y_STEP*2.5},
                {"name":"Kollaps / forfald","y":TOP_MARGIN+Y_STEP*4.5},
                {"name":"Brugsfase / aktivitet","y":TOP_MARGIN+Y_STEP*6.5},
                {"name":"Tidlig konstruktion / undergrund","y":TOP_MARGIN+Y_STEP*(maxlev-0.75)},
            ]
        if not self.groups:
            for name,members in {
                "Bygningskonstruktion": ["F14","F21","F5","F4"],
                "Gærde / struktur F7": ["F7"],
                "F22 stenrække / struktur": ["F22"],
            }.items():
                present=[self.nodes[m] for m in members if m in self.nodes]
                if present:
                    self.groups.append(self.box_around(name,present))
        else:
            for g in self.groups:
                name=g.get("name","")
                members=[]
                if "Bygning" in name or "building" in name.lower():
                    members=[self.nodes[m] for m in ("F14","F21","F5","F4") if m in self.nodes]
                elif "F7" in name or "Gærde" in name:
                    members=[self.nodes[m] for m in ("F7",) if m in self.nodes]
                elif "F22" in name:
                    members=[self.nodes[m] for m in ("F22",) if m in self.nodes]
                if members:
                    g.update(self.box_around(name,members))

    def box_around(self,name,node_list):
        minx=min(n["x"] for n in node_list)-55
        miny=min(n["y"] for n in node_list)-70
        maxx=max(n["x"]+n.get("w",BOX_W) for n in node_list)+55
        maxy=max(n["y"]+n.get("h",BOX_H) for n in node_list)+55
        return {"name":name,"x":minx,"y":miny,"w":maxx-minx,"h":maxy-miny}

    def validate_show(self):
        edges=self.build_layout_graph()
        msgs=[]
        r=self.last_layout_report
        msgs.append(f"Layout-relationer: {r.get('layout_edges',0)}")
        msgs.append(f"Transitive relationer skjult: {r.get('transitive_removed',0)}")
        msgs.append(f"A/P pseudo-contexts fjernet: {r.get('fake_removed',0)}")
        if r.get("cycle_removed"):
            msgs.append("Cykler/back-edges ignoreret: "+", ".join(f"{a}->{b}" for a,b in r["cycle_removed"]))
        else:
            msgs.append("Ingen cykler i layout-grafen.")
        messagebox.showinfo("V13 analyse","\n".join(msgs))
        self.draw()

    # ---------- I/O ----------
    def open_hmcx(self):
        if self.nodes and not messagebox.askyesno("Åbn HMCX","Ryd fladen og åbn ny HMCX?"):
            return
        p=filedialog.askopenfilename(filetypes=[("HMCX","*.hmcx"),("All files","*.*")])
        if p:
            self.push_undo()
            self.load_hmcx(p)

    def load_hmcx(self,path):
        try:
            with zipfile.ZipFile(path) as z:
                names=z.namelist()
                xmlname="matrix.xml" if "matrix.xml" in names else next(n for n in names if n.endswith(".xml"))
                xml=z.read(xmlname).decode("utf-8",errors="ignore")
                meta=z.read("project.xml").decode("utf-8",errors="ignore") if "project.xml" in names else ""
        except Exception as e:
            messagebox.showerror("HMCX fejl",str(e)); return
        self.nodes={}; self.edges=[]; self.groups=[]; self.phases=[]; self.selected=set()
        root=ET.fromstring(xml)
        gid={}
        skipped_fake=0
        for el in root.iter():
            if el.tag.endswith("node"):
                graphid=el.attrib.get("id","")
                for sub in el.iter():
                    if sub.tag.endswith("hmcnode"):
                        cid=norm_id(sub.attrib.get("id") or graphid)
                        if is_fake_context(cid):
                            skipped_fake += 1
                            gid[graphid]=None
                            break
                        gid[graphid]=cid
                        x=float(sub.attrib.get("x","0") or 0); y=float(sub.attrib.get("y","0") or 0)
                        typ=infer_type_from_id(cid, sub.attrib.get("type","Deposit"))
                        self.nodes[cid]={"id":cid,"label":cid,"type":typ,"x":x,"y":y,"w":box_width(cid),"h":BOX_H}
                        break
            elif el.tag.endswith("edge"):
                a=el.attrib.get("source"); b=el.attrib.get("target")
                if a and b:
                    a,b=gid.get(a,a),gid.get(b,b)
                    if not a or not b: continue
                    a,b=norm_id(a),norm_id(b)
                    if a!=b and not is_fake_context(a) and not is_fake_context(b):
                        if not any(e["source"]==a and e["target"]==b for e in self.edges):
                            self.edges.append({"source":a,"target":b})
        for m in re.finditer(r'<phase name="([^"]+)" y="([^"]+)"',meta):
            self.phases.append({"name":m.group(1),"y":float(m.group(2))})
        for m in re.finditer(r'<group name="([^"]+)" x="([^"]+)" y="([^"]+)" w="([^"]+)" h="([^"]+)"',meta):
            self.groups.append({"name":m.group(1),"x":float(m.group(2)),"y":float(m.group(3)),"w":float(m.group(4)),"h":float(m.group(5))})
        self.last_layout_report={"fake_removed": skipped_fake}
        self.auto_layout()
        self.status.set(f"Åbnede {Path(path).name}: {len(self.nodes)} contexts, {len(self.edges)} relationer")

    def open_json(self):
        if self.nodes and not messagebox.askyesno("Åbn JSON","Ryd fladen og åbn ny JSON?"):
            return
        p=filedialog.askopenfilename(filetypes=[("JSON","*.json")])
        if p:
            self.push_undo()
            d=json.load(open(p,encoding="utf-8"))
            self.nodes={n["id"]:n for n in d.get("nodes",[]) if not is_fake_context(n.get("id",""))}
            self.edges=[e for e in d.get("edges",[]) if e.get("source") in self.nodes and e.get("target") in self.nodes]
            self.groups=d.get("groups",[])
            self.phases=d.get("phases",[])
            self.selected=set()
            self.auto_layout()

    def save_json(self):
        p=filedialog.asksaveasfilename(defaultextension=".json",filetypes=[("JSON","*.json")])
        if p:
            json.dump({"nodes":list(self.nodes.values()),"edges":self.edges,"groups":self.groups,"phases":self.phases,"layout_report":self.last_layout_report},open(p,"w",encoding="utf-8"),ensure_ascii=False,indent=2)

    def hmc_type(self,t):
        t=norm_type(t)
        if t=="Surface": return "SURFACE"
        if t=="Unexcavated": return "UNEXCAVATED"
        if t in ("Geology","Natural"): return "GEOLOGY"
        if t=="Cut": return "SURFACE"
        return "DEPOSIT"

    def save_hmcx(self):
        p=filedialog.asksaveasfilename(defaultextension=".hmcx",filetypes=[("HMCX","*.hmcx")])
        if not p: return
        graphml=ET.Element("graphml",{"xmlns":"http://graphml.graphdrawing.org/xmlns/graphml"})
        graph=ET.SubElement(graphml,"graph",{"id":"G","edgedefault":"directed"})
        for nid,n in self.nodes.items():
            if is_fake_context(nid): continue
            node=ET.SubElement(graph,"node",{"id":nid})
            data=ET.SubElement(node,"data",{"key":"d0"})
            desc=f"V13 type={n.get('type','Unknown')}"
            ET.SubElement(data,"hmcnode",{"id":nid,"name":str(n.get("label",nid)),"description":desc,"type":self.hmc_type(n.get("type")),"valid":"true","x":str(n.get("x",0)),"y":str(n.get("y",0)),"layer":"0","index":"0","bookmarked":"false"})
        for i,e in enumerate(self.edges):
            if e["source"] in self.nodes and e["target"] in self.nodes:
                edge=ET.SubElement(graph,"edge",{"id":f"e{i}","source":e["source"],"target":e["target"]})
                data=ET.SubElement(edge,"data",{"key":"d1"})
                ET.SubElement(data,"hmcedge",{"type":"ABOVE","valid":"true"})
        annotations="<annotations>"+"".join(f'<phase name="{esc(p.get("name","Fase"))}" y="{p.get("y",0)}"/>' for p in self.phases)+"".join(f'<group name="{esc(g.get("name","Konstruktion"))}" x="{g.get("x",0)}" y="{g.get("y",0)}" w="{g.get("w",0)}" h="{g.get("h",0)}"/>' for g in self.groups)+"</annotations>"
        desc="V13 Archaeological Intelligence: centered anchors, left phase margin, protected phases/boxes, direct Harris relations."
        with zipfile.ZipFile(p,"w",zipfile.ZIP_DEFLATED) as z:
            z.writestr("project.xml",f'<?xml version="1.0" ?><ProjectProperties Name="Harris Matrix Editor V13 Archaeological Intelligence" Description="{esc(desc)}">{annotations}</ProjectProperties>')
            z.writestr("matrix.xml",ET.tostring(graphml,encoding="utf-8",xml_declaration=True))

    # ---------- Export ----------
    def bounds(self):
        xs=[20, LEFT_MARGIN-30]; ys=[]
        for n in self.nodes.values():
            xs += [n["x"],n["x"]+n.get("w",BOX_W)]
            ys += [n["y"],n["y"]+n.get("h",BOX_H)]
        for g in self.groups:
            xs += [g["x"],g["x"]+g["w"]]
            ys += [g["y"],g["y"]+g["h"]]
        for p in self.phases:
            ys += [p["y"]]
        return (min(xs)-80,min(ys)-130,max(xs)+130,max(ys)+130) if ys else (0,0,1000,700)

    def fit(self):
        minx,miny,maxx,maxy=self.bounds()
        self.zoom=max(0.30,min(1.6,min(1280/max(1,maxx-minx),850/max(1,maxy-miny))))
        self.draw()
        self.canvas.xview_moveto(max(0,self.sx(minx-120)/9800))
        self.canvas.yview_moveto(max(0,self.sy(miny-140)/6000))

    def to_svg(self):
        minx,miny,maxx,maxy=self.bounds(); w=maxx-minx; h=maxy-miny
        parts=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="{minx} {miny} {w} {h}"><rect x="{minx}" y="{miny}" width="{w}" height="{h}" fill="white"/>']
        for p in self.phases:
            parts.append(f'<line x1="{LEFT_MARGIN-12}" y1="{p["y"]}" x2="{maxx-24}" y2="{p["y"]}" stroke="#A58E42" stroke-width="1.4" stroke-dasharray="10 6"/>')
            parts.append(f'<rect x="30" y="{p["y"]-25}" width="{LEFT_MARGIN-70}" height="22" fill="white"/>')
            parts.append(f'<text x="40" y="{p["y"]-10}" font-family="Segoe UI, Arial" font-size="13" font-weight="bold" fill="#A58E42">{esc(p.get("name","Fase"))}</text>')
        for g in self.groups:
            parts.append(f'<rect x="{g["x"]}" y="{g["y"]}" width="{g["w"]}" height="{g["h"]}" fill="none" stroke="#5D84AF" stroke-width="2" stroke-dasharray="7 5"/>')
            parts.append(f'<rect x="{g["x"]+6}" y="{g["y"]+4}" width="260" height="22" fill="white"/>')
            parts.append(f'<text x="{g["x"]+12}" y="{g["y"]+18}" font-family="Segoe UI, Arial" font-size="13" font-weight="bold" fill="#5D84AF">{esc(g.get("name","Konstruktion"))}</text>')
        for e in self.edges:
            if e["source"] in self.nodes and e["target"] in self.nodes:
                a,b=self.nodes[e["source"]],self.nodes[e["target"]]
                x1=a["x"]+a["w"]/2; y1=a["y"]+a["h"]
                x2=b["x"]+b["w"]/2; y2=b["y"]; mid=(y1+y2)/2
                parts.append(f'<polyline points="{x1},{y1} {x1},{mid} {x2},{mid} {x2},{y2}" fill="none" stroke="#222" stroke-width="1.4"/>')
        for n in self.nodes.values():
            c=PALETTE.get(norm_type(n.get("type")),PALETTE["Unknown"])
            parts.append(f'<rect x="{n["x"]}" y="{n["y"]}" width="{n["w"]}" height="{n["h"]}" fill="{c}" stroke="#333" stroke-width="1.2"/>')
            parts.append(f'<text x="{n["x"]+n["w"]/2}" y="{n["y"]+n["h"]/2+4}" text-anchor="middle" font-family="Segoe UI, Arial" font-size="11" font-weight="bold">{esc(n.get("label",n["id"]))}</text>')
        parts.append("</svg>")
        return "\n".join(parts)

    def export_svg(self):
        p=filedialog.asksaveasfilename(defaultextension=".svg",filetypes=[("SVG","*.svg")])
        if p: Path(p).write_text(self.to_svg(),encoding="utf-8")

    def export_png(self):
        p=filedialog.asksaveasfilename(defaultextension=".png",filetypes=[("PNG","*.png")])
        if p:
            import cairosvg
            cairosvg.svg2png(bytestring=self.to_svg().encode("utf-8"),write_to=p,output_width=3300)

    def export_pdf(self):
        p=filedialog.asksaveasfilename(defaultextension=".pdf",filetypes=[("PDF","*.pdf")])
        if not p: return
        from reportlab.pdfgen import canvas
        from reportlab.lib.pagesizes import A3, landscape
        from reportlab.lib.colors import HexColor, black
        c=canvas.Canvas(p,pagesize=landscape(A3)); pw,ph=landscape(A3)
        minx,miny,maxx,maxy=self.bounds(); scale=min((pw-60)/(maxx-minx),(ph-60)/(maxy-miny))
        def tx(x): return 30+(x-minx)*scale
        def ty(y): return ph-(30+(y-miny)*scale)
        c.setLineWidth(.75)
        for pz in self.phases:
            c.setDash(6,4); c.setStrokeColor(HexColor("#A58E42"))
            c.line(tx(LEFT_MARGIN-12),ty(pz["y"]),tx(maxx-24),ty(pz["y"]))
            c.setDash(); c.setFillColor(HexColor("#A58E42")); c.setFont("Helvetica-Bold",8)
            c.drawString(tx(40),ty(pz["y"]-10),pz.get("name","Fase"))
        c.setStrokeColor(black)
        for e in self.edges:
            if e["source"] in self.nodes and e["target"] in self.nodes:
                a,b=self.nodes[e["source"]],self.nodes[e["target"]]
                x1=a["x"]+a["w"]/2; y1=a["y"]+a["h"]; x2=b["x"]+b["w"]/2; y2=b["y"]; mid=(y1+y2)/2
                for (xa,ya),(xb,yb) in zip([(x1,y1),(x1,mid),(x2,mid)],[(x1,mid),(x2,mid),(x2,y2)]):
                    c.line(tx(xa),ty(ya),tx(xb),ty(yb))
        for g in self.groups:
            c.setDash(5,4); c.setStrokeColor(HexColor("#5D84AF"))
            c.rect(tx(g["x"]),ty(g["y"]+g["h"]),g["w"]*scale,g["h"]*scale,fill=0,stroke=1)
            c.setDash(); c.setFillColor(HexColor("#5D84AF")); c.setFont("Helvetica-Bold",8)
            c.drawString(tx(g["x"]+12),ty(g["y"]+18),g.get("name","Konstruktion"))
        c.setDash(); c.setStrokeColor(black)
        for n in self.nodes.values():
            c.setFillColor(HexColor(PALETTE.get(norm_type(n.get("type")),PALETTE["Unknown"])))
            c.rect(tx(n["x"]),ty(n["y"]+n["h"]),n["w"]*scale,n["h"]*scale,fill=1,stroke=1)
            label=str(n.get("label",n["id"]))
            fs=max(5,min(8.5,(n["w"]*scale)/(max(1,len(label))*0.5)))
            c.setFillColor(black); c.setFont("Helvetica-Bold",fs)
            c.drawCentredString(tx(n["x"]+n["w"]/2),ty(n["y"]+n["h"]/2)-fs/3,label[:32])
        c.save()

    def export_graph(self):
        p=filedialog.asksaveasfilename(defaultextension=".dot",filetypes=[("Graphviz DOT","*.dot"),("Graph JSON","*.json")])
        if not p: return
        if p.lower().endswith(".json"):
            json.dump({"nodes":list(self.nodes.values()),"edges":self.edges,"groups":self.groups,"phases":self.phases,"layout_report":self.last_layout_report},open(p,"w",encoding="utf-8"),ensure_ascii=False,indent=2)
        else:
            lines=["digraph HarrisMatrix {","  rankdir=TB;","  node [shape=box, fontname=\"Arial\"];"]
            for nid,n in self.nodes.items():
                lines.append(f'  "{nid}" [label="{n.get("label",nid)}"];')
            for e in self.edges:
                lines.append(f'  "{e["source"]}" -> "{e["target"]}";')
            lines.append("}")
            Path(p).write_text("\n".join(lines),encoding="utf-8")

    def search(self):
        q=simpledialog.askstring("Søg","Context:",parent=self)
        if not q: return
        q=q.lower()
        for nid,n in self.nodes.items():
            if q in nid.lower() or q in str(n.get("label","")).lower():
                self.selected={nid}; self.draw()
                self.canvas.xview_moveto(max(0,self.sx(n["x"]-280)/9800))
                self.canvas.yview_moveto(max(0,self.sy(n["y"]-210)/6000))
                return

if __name__=="__main__":
    V13App().mainloop()

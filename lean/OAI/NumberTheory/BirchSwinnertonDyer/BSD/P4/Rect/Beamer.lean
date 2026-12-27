module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System

/-!
# Formally reading a meromorphic system

This part works for any star system in inner ind-pro, given step
readings satisfying the turn and thick compatibilities and local
finiteness. Pass to formal faces in the outer pro category. See
ReadG for the application to the meromorphic star system of the
port functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open SharedCat Category

attribute [local instance_reducible] Tunnel.id
attribute [local instance_reducible] IP.const PIP.const

universe v
variable {p : Cfg}
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E]
    {X : Raw p C} {Y : Raw p D} {Z : Raw p E}
    {x : Valid X} {y : Valid Y} {z : Valid Z}

structure Beamer (x : Valid X) (M : p.Plays ⥤ IP C) where
  see (s : p.Plays) (I : Slab) : M.obj s ⟶ IP.const.obj (X.sight.step s I)
  turn {s t : p.Plays} {I J} (h : Pass s t I J) :
    see s I ≫ IP.const.map (X.sight.turn h) = M.map (homOfLE h.le) ≫ see t J
  thick {s t : p.Plays} (st : s ≤ t) {A B} (ab : A ≤ B)
      (f : Thick p.height s A) (g : Thick p.height t B) :
    see s _ ≫ IP.const.map (X.sight.showCell f ≫ X.sight.act ab) =
      M.map (homOfLE st) ≫ see t _ ≫ IP.const.map (X.sight.showCell g)
  sparse (s) {Z} (z : Ind.yoneda.obj Z ⟶ M.obj s) :
    ∃ b, ∀ I, b ≤ I.lo → z ≫ see s I = 0

attribute [reassoc] Beamer.turn Beamer.thick


namespace Beamer
variable {M : p.Plays ⥤ IP C}
    (b : Beamer x M)

@[instance_reducible] def packet (s : p.Plays) (a) :
    (x.panel s).ip.Packet a (M.obj s) where
  row := fun _ ↦ b.see s _
  narrow := fun _ ij ↦ (b.turn (.self _ ij)).trans
    ((M.map_id s =≫ _).trans (id_comp _))

lemma packet_sparse (s : p.Plays) (a) : (b.packet s a).Sparse := by
  intro _ z
  obtain ⟨c,h⟩ := b.sparse s z
  exact ⟨c,fun _ ↦ h _⟩

/-- The finite tail at every star. -/
def tail (s : p.Plays) (a) : M.obj s ⟶ (x.E s).obj a :=
  (b.packet s a).into (b.packet_sparse s a)

variable {s t : p.Plays} {a d : ℝ}

@[reassoc] lemma tail_get (s) {I : Slab} (i : a ≤ I.lo) :
    b.tail s a ≫ (x.E s).get i = b.see s I :=
  (b.packet s a).into_get _ i

@[reassoc] lemma tail_go (h : Flow s t a d) :
    b.tail s a ≫ x.eMove.go h = M.map (homOfLE h.le) ≫ b.tail t d := by
  refine (x.E t).ext ?_
  intro J j
  obtain ⟨I,i,g⟩ := h.lift j
  rw [assoc,x.eMove.get h j i g,b.tail_get_assoc,b.turn,assoc,b.tail_get]


variable (F : FaceLimit (M ⋙ Pro.const))

def formalSee {i} (s : p.Plays) (hs : i ⊆ s.val.face) (I) :
    F.diagram.obj i ⟶ PIP.const.obj (X.sight.step s I) :=
  F.proj s hs ≫ Pro.const.map (b.see s I)

@[reassoc] lemma map_formalSee {i j} (u : i ⟶ j) (s : p.Plays) hs (I) :
    F.diagram.map u ≫ b.formalSee F s hs I =
      b.formalSee F s (u.le.trans hs) I :=
  F.map_proj_assoc u.le ..

@[instance_reducible]
def beam (i) : Beam (X.sight.post PIP.const) i (F.diagram.obj i) where
  atStep := b.formalSee F
  turn := by
    intro s t I J h hs
    rw [formalSee,formalSee,assoc]
    change _ ≫ _ ≫ Pro.const.map (IP.const.map (X.sight.turn h)) = _
    rw [← Pro.const.map_comp,b.turn,Pro.const.map_comp]
    exact F.proj_map_assoc (homOfLE h.le) hs _
  thick := by
    intro s t st A B ab f g hs
    rw [formalSee,formalSee,assoc,assoc,
      View.post_showCell,View.post_act,← PIP.const.map_comp]
    change _ ≫ _ ≫ Pro.const.map (IP.const.map (X.sight.showCell f ≫ X.sight.act ab)) = _
    rw [← Pro.const.map_comp,b.thick st ab f g,Pro.const.map_comp,Pro.const.map_comp]
    exact F.proj_map_assoc (homOfLE st) hs _


/-- Plate reading (no floor required). -/
def plate {i} (A : Plate) (hi : i ⊆ A.face) :
    F.diagram.obj i ⟶ PIP.const.obj (X.sight.cell A) :=
  (b.beam F i).fill (x.sight.post _) A hi

variable {i j : Finset ℝ} {A B : Plate}

@[reassoc] lemma plate_act (ab : A ≤ B) (hi : i ⊆ A.face) :
    b.plate F A hi ≫ PIP.const.map (X.sight.act ab) = b.plate F B (hi.trans ab.1) :=
  (b.beam F i).fill_act (x.sight.post _) ab hi

@[reassoc] lemma formalSee_show (f : Thick p.height s A) (hs : i ⊆ s.val.face) :
    b.formalSee F s hs _ ≫ PIP.const.map (X.sight.showCell f) =
      b.plate F A (hs.trans f.face.le) :=
  (b.beam F i).atStep_showCell (x.sight.post _) f hs

@[reassoc] lemma plate_skim (g : Gen s A) (hi : i ⊆ A.face) :
    b.plate F A hi ≫ PIP.const.map (X.sight.skim g) =
      b.formalSee F s (hi.trans g.face.ge) _ :=
  (b.beam F i).fill_skim (x.sight.post _) g hi

@[reassoc] lemma map_plate (u : i ⟶ j) (A hi) :
    F.diagram.map u ≫ b.plate F A hi = b.plate F A (u.le.trans hi) :=
  (b.beam F i).pre_fill (x.sight.post _) (b.beam F j) _ _ _ _
    (fun _ _ _ _ _ ↦ b.map_formalSee ..)

section
variable [fl : Flooring p]
def pane : F.diagram ⟶ x.A :=
  x.liftA {
    empty := F.empty
    read := fun A _ ↦ b.plate F A
    act := fun ab _ _ _ ↦ b.plate_act F ab _
    res := fun _ _ _ _ ↦ b.map_plate ..
  }


@[reassoc] lemma pane_cell (i A hi he) :
    (b.pane F).app i ≫ x.cell A hi he = b.plate F A he := by
  rw [pane,Valid.liftA_cell]

/-- The compact reading on formal faces. -/
def read : F.diagram ⟶ x.R :=
  x.liftR {
    top := b.pane F
    empty := F.empty
    probe := fun s hs a _ ↦ F.proj s hs ≫ Pro.const.map (b.tail s a)
    pass := by
      intro i s t a d p ha hd hs
      rw [assoc,Valid.EvGo,← Pro.const.map_comp,b.tail_go,Pro.const.map_comp]
      exact F.proj_map_assoc (homOfLE p.le) hs _
    agree := by
      intro i s B g a ha le hi hs
      rw [assoc, Valid.EvGet, Panel.vGet,← Pro.const.map_comp,b.tail_get]
      rw [b.pane_cell_assoc,b.plate_skim]
      rfl
    res := fun u _ _ _ _ ↦ F.map_proj_assoc u.le ..
  }

@[reassoc] lemma read_RA (i) :
    (b.read F).app i ≫ x.RA.app i = (b.pane F).app i := by
  rw [read,Valid.liftR_RA]

@[reassoc] lemma read_cell (i A hi he) :
    (b.read F).app i ≫ x.RA.app i ≫ x.cell A hi he = b.plate F A he := by
  rw [read_RA_assoc,pane_cell]

@[reassoc] lemma read_probe (i s hs a ha) :
    (b.read F).app i ≫ x.probe s hs a ha =
      F.proj s hs ≫ Pro.const.map (b.tail s a) := by
  rw [read,Valid.liftR_probe]

end

section
variable {N : p.Plays ⥤ IP C} (c : Beamer x N) (G : FaceLimit (N ⋙ Pro.const))
    (f : M ⟶ N) (hf : ∀ s I, f.app s ≫ c.see s I = b.see s I)
    (g : F.diagram.obj i ⟶ G.diagram.obj i)
    (hg : ∀ s hs, g ≫ G.proj s hs = F.proj s hs ≫ Pro.const.map (f.app s))

include hf

@[reassoc] lemma pre_tail (s a) :
    f.app s ≫ c.tail s a = b.tail s a :=
  (x.E s).ext (fun _ ↦ by rw [assoc,tail_get,hf,tail_get])

include hg

@[reassoc] lemma pre_formalSee (s hs I) :
    g ≫ c.formalSee G s hs I = b.formalSee F s hs I := by
  rw [formalSee,← assoc,hg,assoc,← Pro.const.map_comp,hf,formalSee]

@[reassoc] lemma pre_plate (A hi) :
    g ≫ c.plate G A hi = b.plate F A hi :=
  (b.beam F i).pre_fill _ (c.beam G i) _ _ _ _
    (fun s hs _ I _ ↦ b.pre_formalSee F c G f hf g hg s hs I)

@[reassoc] lemma pre_read [fl : Flooring p] :
    g ≫ (c.read G).app i = (b.read F).app i := by
  apply x.R_ext
  · refine x.roof_ext fun _ _ _ _ ↦ ?_
    rw [assoc,assoc,read_cell,assoc,read_cell]
    exact b.pre_plate F c G f hf g hg ..
  · intro s hs a ha
    rw [assoc,read_probe,read_probe,← assoc,hg,assoc,← Pro.const.map_comp,
      b.pre_tail c f hf]

end

section
variable {N : p.Plays ⥤ IP D} (c : Beamer y N) (G : FaceLimit (N ⋙ Pro.const))
    (u : Between x y)
    (f : ∀ s, u.t.ip.obj (M.obj s) ⟶ N.obj s)
    (hf : ∀ s I, u.t.ip.map (b.see s I) ≫ u.hereIP (markStep s I) =
      f s ≫ c.see s I)
    (g : u.t.pip.obj (F.diagram.obj i) ⟶ G.diagram.obj i)
    (hg : ∀ s hs, u.t.pip.map (F.proj s hs) ≫ u.t.ipPIP.up (f s) =
      g ≫ G.proj s hs)

include hf

@[reassoc] lemma nat_tail (s a) :
    u.t.ip.map (b.tail s a) ≫ u.eMap s a = f s ≫ c.tail s a :=
  (y.E s).ext fun _ ↦ by
    rw [assoc,u.eMap_get,← Functor.map_comp_assoc,tail_get,hf,assoc,tail_get]

include hg

@[reassoc] lemma nat_formalSee (s hs I) :
    u.t.pip.map (b.formalSee (i := i) F s hs I) ≫ u.herePIP (markStep s I) =
      g ≫ c.formalSee G s hs I := by
  rw [formalSee,Functor.map_comp_assoc,Between.herePIP,Tunnel.up_basePIP,
    u.t.ipPIP.up_square (hf s I), ← assoc,hg,assoc,formalSee]


@[reassoc] lemma nat_plate (A hi) :
    u.t.pip.map (b.plate (i := i) F A hi) ≫ u.herePIP (markPlate A) =
      g ≫ c.plate G A hi := by
  let α : (X.sight.post PIP.const).post u.t.pip ⟶ Y.sight.post PIP.const := {
    app := fun j ↦ u.herePIP (Frame.eye j)
    naturality := fun e ↦ u.herePIP_square (Frame.Edge.eyeEdge e)
  }
  exact (b.beam F i).naturality (x.sight.post _) (y.sight.post _) (c.beam G i) α g A hi hi
    (fun s hs _ I _ ↦ b.nat_formalSee F c G u f hf g hg s hs I)

@[reassoc] lemma nat_read [fl : Flooring p] :
    u.t.pip.map ((b.read F).app i) ≫ u.RMap.app i =
      g ≫ (c.read G).app i := by
  apply y.R_ext
  · refine y.roof_ext fun _ A hi he ↦ ?_
    rw [assoc,assoc,u.RMap_RA_assoc,u.AMap_cell,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
      assoc,b.read_cell,b.nat_plate F c G u f hf g hg,assoc,assoc,c.read_cell]
  · intro s hs a ha
    rw [assoc,u.RMap_probe,← Functor.map_comp_assoc,b.read_probe,assoc,c.read_probe,
      Functor.map_comp_assoc, Between.EvMap,
      u.t.ipPIP.up_square (b.nat_tail c u f hf s a), ← assoc,hg,assoc]

end

end Beamer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

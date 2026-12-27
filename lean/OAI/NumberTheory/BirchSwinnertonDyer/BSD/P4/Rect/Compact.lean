module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Pane
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

/-!
# Compact readings

A pane reading together with a finite-tail probe for each star over
the face (at each clear start). They agree via generous plates, and
the probes respect transfers. We always use zero at the empty face.

All of this in pro-ind-pro; the word "finite" contrasts the completed
inner-product probes and refers to representing the corresponding
tail by an ind-object.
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
variable {p : Cfg} [fl : Flooring p]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E]
    {X : Raw p C} {Y : Raw p D} {Z : Raw p E}
    {x : Valid X} {y : Valid Y} {z : Valid Z}

namespace Valid
variable (x : Valid X)

/-- Data of a compact reading. `top` is the family of pane readings,
`probe` reads the finite tails. -/
structure Reading (i : Finset ℝ) (W : PIP C) where
  top : W ⟶ x.A.obj i
  probe (s : p.Plays) (hs : i ⊆ s.val.face) (a) (ha : Clear p.level s a) : W ⟶ x.Ev s a
  pass {s t : p.Plays} {a b} (p : PassTail s t a b) ha hb hs :
    probe s hs a ha ≫ x.EvGo (p.flow ha hb) =
      probe t (hs.trans p.le.1) b hb
  agree {s : p.Plays} {B} (g : Gen s B) {a} ha (le : a ≤ (B.slab s.val.root).lo) hi hs :
    probe s hs a ha ≫ x.EvGet s le =
      top ≫ x.cell B hi (hs.trans g.face.le) ≫ PIP.const.map (X.sight.skim g)
  zero (ei : i = ∅) s hs a ha : probe s hs a ha = 0

attribute [reassoc] Reading.pass Reading.agree Reading.zero


structure Compact (i : Finset ℝ) where
  obj : PIP C
  reading : x.Reading i obj
  uniq {W} {f g : W ⟶ obj}
    (top : f ≫ reading.top = g ≫ reading.top)
    (probe : ∀ s hs a ha, f ≫ reading.probe s hs a ha = g ≫ reading.probe s hs a ha) : f = g
  lift {W} (r : x.Reading i W) : ∃ f, f ≫ reading.top = r.top ∧
    ∀ s hs a ha, f ≫ reading.probe s hs a ha = r.probe s hs a ha

namespace Construction

inductive Port (p : Cfg) [Flooring p] (i : Finset ℝ)
  | top
  | probe (s : p.Plays) (hs : i ⊆ s.val.face) (a : ℝ) (ha : Clear p.level s a)

inductive Link (p : Cfg) [Flooring p] (i : Finset ℝ)
  | pass {s t : p.Plays} {a b} (h : PassTail s t a b)
    (ha : Clear p.level s a) (hb : Clear p.level t b) (hs : i ⊆ s.val.face)
  | agree {s : p.Plays} {B} (g : Gen s B) {a}
    (ha : Clear p.level s a) (le : a ≤ (B.slab s.val.root).lo)
    (hi : B.Above p.level) (hs : i ⊆ s.val.face)
  | zero (ei : i = ∅) (s : p.Plays) (hs : i ⊆ s.val.face) (a) (ha : Clear p.level s a)



@[instance_reducible] def shape (p : Cfg) [Flooring p] (i : Finset ℝ) : MulticospanShape where
  L := Port p i
  R := Link p i
  fst
    | .pass _ ha _ hs => .probe _ hs _ ha
    | .agree _ ha _ _ hs => .probe _ hs _ ha
    | .zero _ s hs a ha => .probe s hs a ha
  snd
    | .pass h _ hb hs => .probe _ (hs.trans h.le.1) _ hb
    | _ => .top

@[instance_reducible]
def index (i) : MulticospanIndex (shape p i) (PIP C) where
  left
    | Port.top => x.A.obj i
    | Port.probe s _ a _ => x.Ev s a
  right
    | @Link.pass _ _ _ _ t _ b .. => x.Ev t b
    | @Link.agree _ _ _ s B .. =>
      PIP.const.obj (X.sight.step s (B.slab s.val.root))
    | Link.zero _ s _ a _ => x.Ev s a
  fst
    | Link.pass h ha hb _ => x.EvGo (h.flow ha hb)
    | Link.agree _ _ le _ _ => x.EvGet _ le
    | Link.zero .. => 𝟙 _
  snd
    | Link.pass .. => 𝟙 _
    | Link.agree g _ _ hi hs =>
      x.cell _ hi (hs.trans g.face.le) ≫ PIP.const.map (X.sight.skim g)
    | Link.zero .. => 0


open Multiequalizer

lemma exists_compact (i) : Nonempty (x.Compact i) :=
  ⟨{
    obj := multiequalizer (index x i)
    reading := {
      top := ι (index x i) Port.top
      probe := fun s hs a ha ↦ ι (index x i) (Port.probe s hs a ha)
      pass := fun h ha hb hs ↦ (condition (index x i) (Link.pass h ha hb hs)).trans (comp_id _)
      agree := fun g _ ha le hi hs ↦ condition (index x i) (Link.agree g ha le hi hs)
      zero := fun ei s hs a ha ↦ (comp_id _).symm.trans
        ((condition (index x i) (Link.zero ei s hs a ha)).trans comp_zero)
    }
    uniq := fun top probe ↦ Multiequalizer.hom_ext _ _ _ (by
      intro k; cases k with
      | top => exact top
      | probe s hs a ha => exact probe s hs a ha)
    lift := by
      intro W r
      let k : ∀ a, W ⟶ (index x i).left a
        | Port.top => r.top
        | Port.probe s hs a ha => r.probe s hs a ha
      have w : ∀ b, k ((shape p i).fst b) ≫ (index x i).fst b =
          k ((shape p i).snd b) ≫ (index x i).snd b := by
        rintro (⟨h,ha,hb,hs⟩ | ⟨g,ha,l,hi,hs⟩ | ⟨e,s,hs,a,ha⟩)
        · exact (r.pass h ha hb hs).trans (comp_id _).symm
        · exact r.agree g ha l hi hs
        · exact (comp_id _).trans ((r.zero e s hs a ha).trans comp_zero.symm)
      exact ⟨_, lift_ι _ _ k w Port.top, fun s hs a ha ↦ lift_ι _ _ k w (Port.probe s hs a ha)⟩
  }⟩
end Construction

def compact (i) : x.Compact i := (Construction.exists_compact x i).some

variable {i j : Finset ℝ} {W : PIP C}

def ra (i) := (x.compact i).reading.top

def probe (s : p.Plays) (hs : i ⊆ s.val.face) (a) (ha : Clear p.level s a) :=
  (x.compact i).reading.probe s hs a ha

def read (r : x.Reading i W) :=
  ((x.compact i).lift r).choose

@[reassoc] lemma read_ra (r : x.Reading i W) :
    x.read r ≫ x.ra i = r.top :=
  ((x.compact i).lift r).choose_spec.1

@[reassoc] lemma read_probe (r : x.Reading i W) (s hs a ha) :
    x.read r ≫ x.probe s hs a ha = r.probe s hs a ha :=
  ((x.compact i).lift r).choose_spec.2 ..

@[reassoc] lemma probe_go {s t : p.Plays} {a b} (p : PassTail s t a b) ha hb
    (hs : i ⊆ s.val.face) :
    x.probe s hs a ha ≫ x.EvGo (p.flow ha hb) =
      x.probe t (hs.trans p.le.1) b hb :=
  (x.compact i).reading.pass p ..

@[reassoc] lemma probe_get {s : p.Plays} {B} (g : Gen s B) {a} ha
    (le : a ≤ (B.slab s.val.root).lo) hi (hs : i ⊆ s.val.face) :
    x.probe s hs a ha ≫ x.EvGet s le =
      x.ra i ≫ x.cell B hi (hs.trans g.face.le) ≫ PIP.const.map (X.sight.skim g) :=
  (x.compact i).reading.agree ..


lemma compact_ext {l r : W ⟶ (x.compact i).obj}
    (top : l ≫ x.ra i = r ≫ x.ra i)
    (p : ∀ s hs a ha, l ≫ x.probe s hs a ha = r ≫ x.probe s hs a ha) :
    l = r :=
  (x.compact i).uniq top p

def compactRes (u : i ⟶ j) : (x.compact i).obj ⟶ (x.compact j).obj :=
  x.read {
    top := x.ra i ≫ x.A.map u
    probe := fun s hs a ha ↦ x.probe s (u.le.trans hs) a ha
    pass := fun p _ _ _ ↦ x.probe_go p ..
    agree := by
      intro s B g a ha le hi hs
      rw [assoc,x.A_cell_assoc]
      exact x.probe_get ..
    zero := by
      rintro rfl s hs a ha
      exact (x.compact i).reading.zero (Finset.subset_empty.mp u.le) ..
  }

@[reassoc] lemma compactRes_ra (u : i ⟶ j) :
    x.compactRes u ≫ x.ra j = x.ra i ≫ x.A.map u := by
  rw [compactRes,x.read_ra]

@[reassoc] lemma compactRes_probe (u : i ⟶ j) (s hs a ha) :
    x.compactRes u ≫ x.probe s hs a ha = x.probe s (u.le.trans hs) a ha := by
  rw [compactRes,x.read_probe]


/-- Compact readings, face diagram. -/
@[instance_reducible]
def R : Finset ℝ ⥤ PIP C where
  obj i := (x.compact i).obj
  map := x.compactRes
  map_id _ := by
    refine x.compact_ext ?_ fun _ _ _ _ ↦ ?_
    · rw [compactRes_ra,x.A.map_id,comp_id,id_comp]
    · rw [compactRes_probe,id_comp]
  map_comp _ _ := by
    refine x.compact_ext ?_ fun _ _ _ _ ↦ ?_
    · rw [compactRes_ra,assoc,compactRes_ra,compactRes_ra_assoc,x.A.map_comp]
    · rw [compactRes_probe,assoc,compactRes_probe,compactRes_probe]

/-- Projection, forgetting finite tails. -/
@[instance_reducible] def RA : x.R ⟶ x.A where
  app := x.ra
  naturality _ _ _ := x.compactRes_ra _

lemma R_ext {l r : W ⟶ x.R.obj i}
    (top : l ≫ x.RA.app i = r ≫ x.RA.app i)
    (p : ∀ s hs a ha, l ≫ x.probe s hs a ha = r ≫ x.probe s hs a ha) :
    l = r :=
  x.compact_ext top p

lemma R_empty : IsZero (x.R.obj ∅) := by
  refine (IsZero.iff_id_eq_zero _).mpr (x.R_ext (x.A_empty.eq_of_tgt ..) (fun s hs a ha ↦ ?_))
  have e : x.probe s hs a ha = 0 := (x.compact ∅).reading.zero rfl ..
  rw [e,comp_zero,comp_zero]

@[reassoc] lemma R_probe (u : i ⟶ j) (s hs a ha) :
    x.R.map u ≫ x.probe s hs a ha = x.probe s (u.le.trans hs) a ha :=
  x.compactRes_probe ..


lemma ra_eq (i) : x.ra i = x.RA.app i := rfl

structure Reader (D : Finset ℝ ⥤ PIP C) where
  top : D ⟶ x.A
  empty : IsZero (D.obj ∅)
  probe {i : Finset ℝ} (s : p.Plays) (hs : i ⊆ s.val.face) (a) (ha : Clear p.level s a) :
    D.obj i ⟶ x.Ev s a
  pass {i : Finset ℝ} {s t : p.Plays} {a b} (p : PassTail s t a b) ha hb
      (hs : i ⊆ s.val.face) :
    probe s hs a ha ≫ x.EvGo (p.flow ha hb) =
      probe t (hs.trans p.le.1) b hb
  agree {i : Finset ℝ} {s : p.Plays} {B} (g : Gen s B) {a} ha
      (le : a ≤ (B.slab s.val.root).lo) hi (hs : i ⊆ s.val.face) :
    probe s hs a ha ≫ x.EvGet s le =
      top.app i ≫ x.cell B hi (hs.trans g.face.le) ≫ PIP.const.map (X.sight.skim g)
  res {i j : Finset ℝ} (u : i ⟶ j) s hs a ha :
    D.map u ≫ probe s hs a ha = probe s (u.le.trans hs) a ha

variable {S : Finset ℝ ⥤ PIP C} (d : x.Reader S)

def Reader.atFace (i) : x.Reading i (S.obj i) where
  top := d.top.app i
  probe := d.probe
  pass := d.pass
  agree := d.agree
  zero := by rintro rfl; exact fun _ _ _ _ ↦ d.empty.eq_of_src ..


def liftR : S ⟶ x.R where
  app i := x.read (d.atFace x i)
  naturality i j u := by
    refine x.compact_ext ?_ fun s hs a ha ↦ ?_
    · change _ = (_ ≫ x.compactRes u) ≫ _
      rw [assoc,read_ra,assoc,compactRes_ra,read_ra_assoc]
      exact d.top.naturality u
    · rw [assoc,read_probe,assoc,R_probe,read_probe]
      exact d.res ..

@[reassoc] lemma liftR_RA (i) :
    (x.liftR d).app i ≫ x.RA.app i = d.top.app i :=
  x.read_ra _

@[reassoc] lemma liftR_probe (i s hs a ha) :
    (x.liftR d).app i ≫ x.probe s hs a ha = d.probe s hs a ha :=
  x.read_probe ..

end Valid

namespace Between
variable (f : Between x y)

def RMap : x.R ⋙ f.t.pip ⟶ y.R :=
  y.liftR {
    top := Functor.whiskerRight x.RA _ ≫ f.AMap
    empty := f.t.pip.map_isZero x.R_empty
    probe := fun s hs a ha ↦ f.t.pip.map (x.probe s hs a ha) ≫ f.EvMap s a
    pass := by
      intro i s t a b p ha hb hs
      rw [assoc,← f.EvMap_go,← Functor.map_comp_assoc,x.probe_go p]
    agree := by
      intro i s B g a ha le hi hs
      rw [assoc,f.EvMap_get,← Functor.map_comp_assoc,x.probe_get g ha le hi hs,
        x.ra_eq,Functor.map_comp_assoc,Functor.map_comp_assoc,
        NatTrans.comp_app,Functor.whiskerRight_app,assoc,f.AMap_cell_assoc]
      exact _ ≫= _ ≫= f.herePIP_square (Frame.Edge.eyeEdge (Eye.Edge.skim g))

    res := by
      intro i j u s hs a ha
      rw [Functor.comp_map, ← Functor.map_comp_assoc,x.R_probe]
  }

@[reassoc] lemma RMap_RA (i) :
    f.RMap.app i ≫ y.RA.app i =
      f.t.pip.map (x.RA.app i) ≫ f.AMap.app i := by
  rw [RMap,Valid.liftR_RA]
  rfl

@[reassoc] lemma RMap_probe (i s hs a ha) :
    f.RMap.app i ≫ y.probe s hs a ha =
      f.t.pip.map (x.probe s hs a ha) ≫ f.EvMap s a := by
  rw [RMap,Valid.liftR_probe]


lemma Tri.RMap {f : Between x y} {g : Between y z} {k : Between x z}
    (tr : Tri f g k) (i) :
    Arc (F := f.t.pip) (G := g.t.pip) (x := x.R.obj i)
      tr.η.pip (f.RMap.app i) (g.RMap.app i) (k.RMap.app i) := by
  apply z.R_ext
  · exact (tr.AMap i).post (x := x.R.obj i) (y := y.R.obj i) (z := z.R.obj i)
      (a := x.RA.app i) (b := y.RA.app i) (c := z.RA.app i)
      (f := f.RMap.app i) (g := g.RMap.app i) (h := k.RMap.app i)
      (f.RMap_RA i).symm (g.RMap_RA i).symm (k.RMap_RA i).symm
  · intro s hs a ha
    exact (tr.EvMap s a).post (x := x.R.obj i) (y := y.R.obj i) (z := z.R.obj i)
      (a := x.probe s hs a ha) (b := y.probe s hs a ha) (c := z.probe s hs a ha)
      (f := f.RMap.app i) (g := g.RMap.app i) (h := k.RMap.app i)
      (f.RMap_probe i s hs a ha).symm (g.RMap_probe i s hs a ha).symm
      (k.RMap_probe i s hs a ha).symm

end Between
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

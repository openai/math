module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Measure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Comparing section systems from rectangles

We want to compare two systems knowing a comparison just on rectangles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Rect SharedCat _root_.CategoryTheory CategoryTheory Limits

attribute [local instance 2000] Preorder.smallCategory

abbrev T (I : Type) := Twist I Pole Seam
abbrev Row (I : Type) := SeamTuple I Seam

variable {I : Type} {C : Type*} [Category* C]

section

variable (V : T I ⥤ C)

/-- One row, keeping all poles. -/
def row (s : Row I) : (I → Pole) ⥤ C where
  obj B := V.obj ⟨B,s⟩
  map f := V.go ⟨f.le, le_rfl⟩
  map_id _ := V.go_refl _
  map_comp _ _ := (V.go_go ..).symm

variable {s t u : Row I}

def up (h : s ≤ t) : row V s ⟶ row V t where
  app _ := V.go ⟨le_rfl,h⟩
  naturality _ _ _ := (V.go_go ..).trans (V.go_go ..).symm

@[reassoc]
lemma up_up (h : s ≤ t) (k : t ≤ u) : up V h ≫ up V k = up V (h.trans k) :=
  NatTrans.ext (funext fun _ => V.go_go ..)

lemma up_refl (h : s ≤ s) : up V h = 𝟙 _ :=
  NatTrans.ext (funext fun _ => V.go_refl ..)

end

section

variable {V W : T I ⥤ C}

/-- Restrict a comparison to a row (especially rectangles). -/
def strip (s : Row I) (f : V ⟶ W) : row V s ⟶ row W s where
  app B := f.app ⟨B,s⟩
  naturality B D g := f.go_naturality (show (⟨B,s⟩ : T I) ≤ ⟨D,s⟩ from ⟨g.le,le_rfl⟩)

lemma strip_natural (f : V ⟶ W) {s t} (h : s ≤ t) :
    up V h ≫ strip t f = strip s f ≫ up W h :=
  NatTrans.ext (funext fun B => f.go_naturality
    (show (⟨B,s⟩ : T I) ≤ ⟨B,t⟩ from ⟨le_rfl,h⟩))

end

variable [Abelian C]

def drop (V : T I ⥤ C) (d) (p : Cut (T I)) : Subobject (V.obj d) :=
  imageSubobject (V.go (sub_le_self d p.2))

/-- The incidence inclusion for a test through the given seam. -/
def Pass (V : T I ⥤ C) (d : T I) (i j : I) (c : Cut Seam) (x y : Tick) : Prop :=
  drop V d (seamCut i j c) ≤ drop V d (unaryCut i ⟨x.pole,x.nonneg⟩) ⊔
    drop V d (unaryCut j ⟨y.pole,y.nonneg⟩)

/-- A test is funded if after the two decrements there is still width. -/
def Funded (d : T I) (i j : I) (x y : Tick) : Prop :=
  0 ≤ (d - Twist.unary i x.pole - Twist.unary j y.pole).width

variable [Length C]

/-- Section comparison law. -/
structure Law (V : T I ⥤ C) (c : ℝ) : Prop where
  mono {d e} (h : d ≤ e) : Mono (V.go h)
  unary (i) {x y} (h : apart x.val y.val) : CartSq V (unaryCut i x) (unaryCut i y)
  seam {i j} (ij : i ≠ j) {x y} (h : Separated x.val y.val) :
    CartSq V (seamCut i j x) (seamCut i j y)
  volume {s : Row I} (n : s.Null) : VolumeLaw s.offset c (row V s)
  pass {d : T I} (n : d.Null)
    {i j} (ij : i ≠ j)
    {p : Cut Seam} {x y : Tick} (qual : p.val.Qual x y) (money : Funded d i j x y) :
    Pass V d i j p x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior

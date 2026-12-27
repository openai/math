module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SliceCore

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Word


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

open P3.Stars

universe v u

/-- Geometry parameters. `F` is the window used for direct removal.
All windows are in physical leaf units; argument **leaf minus center** time.
Thus if displayed thickness in center units is `f s`, our window value
is `scale * exp (-s) * f s`. -/
structure Config where
  T : ℝ
  large : 120 ≤ T
  scale : ℝ
  scale_pos : 0 < scale
  F : Window
  lo : ℝ
  min_le : 10 ≤ lo
  le_max : lo ≤ T - 20
  F_spec (s : ℝ) (h : 0 < F s) :
    s ∈ Set.Icc lo (T - 20) ∧ F s ≤ scale * (1 - 2 * Real.exp (-s))

def width (k : ℕ) : ℝ := 10 * 4 ^ k


/-- Window with arbitrary cutoff function. -/
def Config.withCut (P : Config) (k : ℕ) (cutoff : Window) : Window where
  toFun s := P.scale * (1 + width k * Real.exp (-s)) * cutoff s
  nonneg' s := mul_nonneg
    (mul_nonneg P.scale_pos.le (by unfold width; positivity)) (cutoff.nonneg s)
  smooth' := ContDiff.mul (by fun_prop) cutoff.smooth
  compact' := HasCompactSupport.mul_left cutoff.compact

/-- Shortened root window, tier k. This at k=0 is our endpoint window. -/
def Config.window (P : Config) (k : ℕ) : Window :=
  P.withCut k (.plateau (-0.05) (P.T + 0.05) 0.05)

/-- Unshortened window at tier k. -/
def Config.full (P : Config) (k : ℕ) : Window :=
  P.withCut k (.plateau (-P.T - 3) (P.T + 3) 1)

/-- Full window clipped around [-5,0], used at the
attachment in a branch removal. -/
def Config.near (P : Config) (k : ℕ) : Window :=
  P.withCut k (.plateau (-5) 0 0.1)

def base : Base ℕ Unit := ⟨Set.univ, .mono Unit⟩

abbrev short (P : Config) := base.Short (5 * P.T)
abbrev Test (P : Config) := Slice.Test (short P)

namespace Test
variable {P : Config}

/-- The inserted leaf has the removal window. -/
structure Direct (a b : Test P) (j : ℕ) : Prop extends a.Graft b j where
  win : b.wind j = P.F

/-- Shape needed for a branch removal of j attached to r. The
full window on j covers the branch through r and F (by the explicit
numerical assumptions). -/
structure Branch (a b : Test P) (j r k : ℕ) : Prop extends a.Graft b j where
  attach : a.Leaf r
  shape : ∀ i, b.Leaf i → b.wind i = if i = r then P.near k else P.full k

end Test

/-- Elementary operations on tests. -/
inductive Step (P : Config) : Test P → Test P → Type
  | arr {a b} : a ≤ b → Step P a b
  | cut {a} (s : Set (ℕ → ℝ)) : IsSector a.face s → Step P a a
  | inv {a b} (s : Set (ℕ → ℝ)) : a.Clip b s → Step P b a
  | direct {a b} (j : ℕ) : a.Direct b j → Step P b a
  | branch {a b} (j r k : ℕ) : a.Branch b j r k → Step P b a

open CategoryTheory

/-- Unconstrained data for a system. -/
structure Sys (P : Config) (C : Type u) [Category.{v} C] extends Slice (short P) C where
  direct {a b : Test P} {j} : a.Direct b j → (obj b ⟶ obj a)
  branch {a b : Test P} {j r k} : a.Branch b j r k → (obj b ⟶ obj a)

namespace Sys
variable {P : Config} {C : Type u} [Category.{v} C] (X : Sys P C)

/-- Interpret the elementary operations. -/
@[simp] def step {a b} : Step P a b → (X.obj a ⟶ X.obj b)
  | .arr h => X.arr h
  | .cut s _ => X.cut a s
  | .inv _ h => X.inv h
  | .direct _ h => X.direct h
  | .branch _ _ _ h => X.branch h

@[instance_reducible] def val : Word.Val (Step P) C := .total X.obj X.step

/-- Image under a functor. -/
@[instance_reducible] def map {D : Type*} [Category* D] (H : C ⥤ D) : Sys P D where
  toSlice := X.toSlice.map H
  direct h := H.map (X.direct h)
  branch h := H.map (X.branch h)


/-- Identities required on star objects. Apply an additive realization to
retain these. We separately require epicity (`Epic`). -/
structure Laws [Preadditive C] : Prop extends X.toSlice.Laws where
  section_direct {a b : Test P} {j} (h : a.Direct b j) :
    X.arr h.le ≫ X.direct h = 𝟙 _
  direct_arr {a b a' b' : Test P} {j}
      (h : a.Direct b j) (h' : a'.Direct b' j)
      (f : a ≤ a') (g : b ≤ b') (hc : a.center = a'.center) :
    X.direct h ≫ X.arr f = X.arr g ≫ X.direct h'
  direct_cut {a b : Test P} {j} (h : a.Direct b j) {s} (hs : IsSector a.face s) :
    X.direct h ≫ X.cut a s = X.cut b s ≫ X.direct h
  direct_comm {a b c d : Test P} {j k}
      (h : a.Direct b j) (h' : c.Direct d j) (f : a.Direct c k) (f' : b.Direct d k) :
    X.direct h' ≫ X.direct f = X.direct f' ≫ X.direct h
  branch_cut {a b : Test P} {j r k} (h : a.Branch b j r k) {s} (hs : IsSector a.face s) :
    X.branch h ≫ X.cut a s = X.cut b s ≫ X.branch h
  arr_branch {a b u v w : Test P} {j r k}
      (h : a.Branch b j r k)
      (f : u ≤ a) (g : v ≤ b) (gr : u.Graft v j)
      (face : u.face = a.face) (center : u.center = r)
      (h' : u.Direct w j) (sh : v.Shrink w)
      (hw : ∀ z ∈ Set.Icc 0 P.T,
        P.scale * (1000000 * width k * Real.exp (-z) + 1000) ≤ v.wind j z) :
    X.arr g ≫ X.branch h = X.arr sh.le ≫ X.direct h' ≫ X.arr f

attribute [reassoc] Laws.section_direct Laws.direct_arr Laws.direct_cut Laws.direct_comm
  Laws.branch_cut Laws.arr_branch

/-- A map commuting with all the operations; no laws required. -/
@[ext] structure Hom (Y : Sys P C) where
  app (a : Test P) : X.obj a ⟶ Y.obj a
  naturality {a b} (e : Step P a b) :
    X.step e ≫ app b = app a ≫ Y.step e

attribute [reassoc] Hom.naturality

instance : Category (Sys P C) where
  Hom := Hom
  id _ :=
    { app := fun _ => 𝟙 _
      naturality := by intros; simp }
  comp f g :=
    { app := fun a => f.app a ≫ g.app a
      naturality := by intros; rw [f.naturality_assoc, g.naturality, Category.assoc] }
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc ..)

@[simp] theorem id_app (a : Test P) : Hom.app (𝟙 X) a = 𝟙 _ := rfl

variable {X} {Y Z : Sys P C}

@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (a : Test P) :
    Hom.app (f ≫ g) a = f.app a ≫ g.app a := rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ a, f.app a = g.app a) : f = g :=
  Hom.ext (funext h)

@[instance_reducible] def Hom.slice (f : X ⟶ Y) : X.toSlice ⟶ Y.toSlice where
  app := f.app
  arr h := f.naturality (.arr h)
  cut hs := f.naturality (.cut _ hs)
  inv h := f.naturality (.inv _ h)

/-- Evaluate an expression. -/
def eval [Preadditive C] {a b} (X : Sys P C) (p : Expr (Step P) a b) :
    X.obj a ⟶ X.obj b := p.eval X.val

end Sys

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

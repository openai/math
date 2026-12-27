module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary

/-!
Coordinatewise binary and arc laws.

For a functor with source a Pi (or Prod), beware a category instance diamond.
Use `attribute [local instance 2000] Preorder.smallCategory`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
attribute [local instance 2000] Preorder.smallCategory
variable {C : Type*} [Category* C]

variable {I : Type*}

/-- Preorder functor. The abbreviation is to fix category instance. -/
abbrev Net (A : Type*) [Preorder A] (C : Type*) [Category* C] := A ⥤ C

/-- Change coordinate i (using classical decidability). -/
def put {A : Type*} (i : I) (s : I → A) (a : A) : I → A := by
  classical exact Function.update s i a

section
variable {A : Type*} (i : I) (s : I → A) (a : A)

@[simp] theorem put_self : put i s a i = a := by classical exact Function.update_self ..

@[simp] theorem put_ne {j : I} (h : j ≠ i) : put i s a j = s j := by classical exact Function.update_of_ne h ..

@[simp] theorem put_rfl : put i s (s i) = s := by
  ext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem put_put (b : A) : put i (put i s a) b = put i s b := by
  ext j
  by_cases h : j = i <;> simp [h]

variable [Preorder A]

theorem put_le {s t : I → A} {a b : A} (h : s ≤ t) (w : a ≤ b) :
    put i s a ≤ put i t b := by
  intro j
  by_cases e : j = i
  · simpa [e]
  · simpa [e] using h j

theorem put_mono : Monotone (put i s) := fun _ _ => put_le i le_rfl

/-- Vary at one coordinate. -/
def line (V : Net (I → A) C) (i : I) (s : I → A) : A ⥤ C :=
  (put_mono i s).functor ⋙ V

end

section
variable {P : Type*} [Preorder P]

def sections (a : I → P) : I → Arc P := fun i => sec (a i)
theorem sections_mono : Monotone (sections (P := P) (I := I)) := fun _ _ h i => secLE (h i)

/-- Restrict to sections. -/
def secsNet (V : Net (I → Arc P) C) : Net (I → P) C :=
  sections_mono.functor ⋙ V

def secsNat {V V' : Net (I → Arc P) C} (α : V ⟶ V') : secsNet V ⟶ secsNet V' :=
  Functor.whiskerLeft sections_mono.functor α

end

variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [AddCommGroup W] [Lattice W] [Mass P W]
  [Preadditive C]

def BoxLaw (o : I → W) (V : Net (I → P) C) : Prop :=
  ∀ i s, Binary (o i) (line V i s)

def ArcLaw (o : I → W) (F : Net (I → Arc P) C) : Prop :=
  ∀ i s, Arced (o i) (line F i s)

def CalLaw {o : I → W} (z : ∀ i, Zoom P (o i)) (F : Net (I → Arc P) C) : Prop :=
  ∀ i s, Calibrated (z i) (line F i s)

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Wire.Square
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Rounding

/-!
Wire calculus. Cf. PeriodBounds LabelOperators, DigitWindows for terminology/strategy.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

variable [M : World] [Arith M]

def Wire.mass (ρ : ★ ℝ) (A : Wire) := zoom ρ A.cost
def Wire.Narrow (ρ : ★ ℝ) (A : Wire) := Limited (A.mass ρ)

/-- The external wire calculus. Use namespace functions (implicit board),
not the underscore-suffixed fields. -/
structure ValuedLattice [ExactWireKit M] (ρ : ★ ℝ) where
  huge : Huge ρ
  Obj (A : Wire) : Type 1
  [lattice (A : Wire) : Lattice (Obj A)]
  [bounds (A : Wire) : BoundedOrder (Obj A)]
  size_ {A : Wire} (x : Obj A) : ★ ℝ
  prod_ {A B : Wire} (x : Obj A) (y : Obj B) : Obj (A.prod B)
  push_ {A B : Wire} (f : Hom A B) (x : Obj A) : Obj B
  pull_ {A B : Wire} (f : Hom A B) (y : Obj B) : Obj A
  Arr_ {A B : Wire} (f : Hom A B) (x : Obj A) (y : Obj B) : Prop

  size_strict_ {A : Wire} : StrictMono (@size_ A)
  size_trim_ {A : Wire} (x : Obj A) : trim (size_ x) = size_ x
  size_bot_ {A : Wire} : size_ (⊥ : Obj A) = 0
  size_top_ {A : Wire} : size_ (⊤ : Obj A) = A.mass ρ
  size_prod_ {A B : Wire} (x : Obj A) (y : Obj B) : size_ (prod_ x y) = size_ x + size_ y

  arr_id_ {A : Wire} (x y : Obj A) : Arr_ (.id A) x y ↔ x ≤ y
  arr_comp_ {A B C : Wire} {f : Hom A B} {g : Hom B C} {x : Obj A} {y : Obj B} {z : Obj C} :
    Arr_ g y z → Arr_ f x y → Arr_ (g.comp f) x z
  arr_zero_ {A B : Wire} (x : Obj A) (y : Obj B) : Arr_ 0 x y
  arr_add_ {A B : Wire} {f g : Hom A B} {x : Obj A} {y : Obj B} :
    Arr_ f x y → Arr_ g x y → Arr_ (f + g) x y
  arr_neg_ {A B : Wire} {f : Hom A B} {x : Obj A} {y : Obj B} : Arr_ f x y → Arr_ (-f) x y
  arr_inl_ {A B : Wire} (x : Obj A) (y : Obj B) : Arr_ (.inl A B) x (prod_ x y)
  arr_inr_ {A B : Wire} (x : Obj A) (y : Obj B) : Arr_ (.inr A B) y (prod_ x y)
  arr_fst_ {A B : Wire} (x : Obj A) (y : Obj B) : Arr_ (.fst A B) (prod_ x y) x
  arr_snd_ {A B : Wire} (x : Obj A) (y : Obj B) : Arr_ (.snd A B) (prod_ x y) y

  push_arr_ {A B C : Wire} (f : Hom A B) (g : Hom B C) (x : Obj A) (z : Obj C) :
    Arr_ g (push_ f x) z ↔ Arr_ (g.comp f) x z
  arr_pull_ {A B C : Wire} (f : Hom A B) (g : Hom B C) (x : Obj A) (z : Obj C) :
    Arr_ f x (pull_ g z) ↔ Arr_ (g.comp f) x z

  size_grade_ {A B C : Wire} {f : Hom A B} {g : Hom B C}
      (h : f.SES g) (y : Obj B) : size_ (pull_ f y) + size_ (push_ g y) = size_ y

attribute [instance] ValuedLattice.lattice ValuedLattice.bounds

namespace ValuedLattice
variable [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}

def size {A : Wire} (x : b.Obj A) : ★ ℝ :=
  b.size_ x

def prod {A B : Wire} (x : b.Obj A) (y : b.Obj B) : b.Obj (A.prod B) :=
  b.prod_ x y

def push {A B : Wire} (f : Hom A B) (x : b.Obj A) : b.Obj B :=
  b.push_ f x

def pull {A B : Wire} (f : Hom A B) (y : b.Obj B) : b.Obj A :=
  b.pull_ f y

def Arr {A B : Wire} (f : Hom A B) (x : b.Obj A) (y : b.Obj B) : Prop :=
  b.Arr_ f x y

theorem size_strict {A : Wire} : StrictMono (fun x : b.Obj A => size x) :=
  b.size_strict_

@[simp] theorem size_trim {A : Wire} (x : b.Obj A) : trim (size x) = size x :=
  b.size_trim_ x

@[simp] theorem size_bot {A : Wire} : size (⊥ : b.Obj A) = 0 :=
  b.size_bot_

@[simp] theorem size_top {A : Wire} : size (⊤ : b.Obj A) = A.mass ρ :=
  b.size_top_

@[simp] theorem size_prod {A B : Wire} (x : b.Obj A) (y : b.Obj B) : size (prod x y) = size x + size y :=
  b.size_prod_ x y

@[simp] theorem arr_id {A : Wire} (x y : b.Obj A) : Arr (.id A) x y ↔ x ≤ y :=
  b.arr_id_ x y

theorem Arr.comp {A B C : Wire} {f : Hom A B} {g : Hom B C} {x : b.Obj A} {y : b.Obj B} {z : b.Obj C} :
    Arr g y z → Arr f x y → Arr (g.comp f) x z :=
  b.arr_comp_

@[simp] theorem arr_zero {A B : Wire} (x : b.Obj A) (y : b.Obj B) : Arr 0 x y :=
  b.arr_zero_ x y

theorem Arr.add {A B : Wire} {f g : Hom A B} {x : b.Obj A} {y : b.Obj B} :
    Arr f x y → Arr g x y → Arr (f + g) x y :=
  b.arr_add_

theorem Arr.neg {A B : Wire} {f : Hom A B} {x : b.Obj A} {y : b.Obj B} : Arr f x y → Arr (-f) x y :=
  b.arr_neg_

theorem arr_inl {A B : Wire} (x : b.Obj A) (y : b.Obj B) : Arr (.inl A B) x (prod x y) :=
  b.arr_inl_ x y

theorem arr_inr {A B : Wire} (x : b.Obj A) (y : b.Obj B) : Arr (.inr A B) y (prod x y) :=
  b.arr_inr_ x y

theorem arr_fst {A B : Wire} (x : b.Obj A) (y : b.Obj B) : Arr (.fst A B) (prod x y) x :=
  b.arr_fst_ x y

theorem arr_snd {A B : Wire} (x : b.Obj A) (y : b.Obj B) : Arr (.snd A B) (prod x y) y :=
  b.arr_snd_ x y

theorem push_arr {A B C : Wire} (f : Hom A B) (g : Hom B C) (x : b.Obj A) (z : b.Obj C) :
    Arr g (push f x) z ↔ Arr (g.comp f) x z :=
  b.push_arr_ f g x z

theorem arr_pull {A B C : Wire} (f : Hom A B) (g : Hom B C) (x : b.Obj A) (z : b.Obj C) :
    Arr f x (pull g z) ↔ Arr (g.comp f) x z :=
  b.arr_pull_ f g x z

theorem size_grade {A B C : Wire} {f : Hom A B} {g : Hom B C}
      (h : f.SES g) (y : b.Obj B) : size (pull f y) + size (push g y) = size y :=
  b.size_grade_ h y

end ValuedLattice

variable [ExactWireKit M] {ρ : ★ ℝ} {A B C : Wire}

lemma Hom.SES.mass {f : Hom A B} {g : Hom B C} (h : f.SES g) (ρ : ★ ℝ) :
    A.mass ρ + C.mass ρ = B.mass ρ := by
  rw [Wire.mass,Wire.mass,Wire.mass,← _root_.map_add,ExactWireKit.balance h]

namespace Wire

@[simp] lemma mass_prod : (A.prod B).mass ρ = A.mass ρ + B.mass ρ :=
  ((Hom.ses_inl_snd ..).mass ρ).symm

lemma mass_nonneg (hρ : 0 ≤ ρ) (A : Wire) : 0 ≤ A.mass ρ :=
  zoom_nonneg hρ (ExactWireKit.cost_nonneg A)

lemma Narrow.prod (a : A.Narrow ρ) (b : B.Narrow ρ) : (A.prod B).Narrow ρ := by
  rw [Narrow,mass_prod]; exact Limited.add a b

omit [ExactWireKit M] in
lemma narrow_iff : A.Narrow ρ ↔ Limited (A.cost / ρ) := limited_trim

end Wire

namespace Hom
variable {f : Hom A B}

lemma Inj.mass (h : f.Inj) (hρ : 0 ≤ ρ) : A.mass ρ ≤ B.mass ρ :=
  (le_add_of_nonneg_right (Wire.mass_nonneg hρ _)).trans_eq (h.ses.mass ρ)

lemma Surj.mass (h : f.Surj) (hρ : 0 ≤ ρ) : B.mass ρ ≤ A.mass ρ :=
  (le_add_of_nonneg_left (Wire.mass_nonneg hρ _)).trans_eq (h.ses.mass ρ)

lemma Bij.mass (h : f.Bij) (hρ : 0 ≤ ρ) : A.mass ρ = B.mass ρ :=
  (h.inj.mass hρ).antisymm (h.surj.mass hρ)

lemma Inj.narrow (h : f.Inj) (hρ : 0 ≤ ρ) (b : B.Narrow ρ) : A.Narrow ρ :=
  Limited.of_le b (Wire.mass_nonneg hρ _) (h.mass hρ)

lemma Surj.narrow (h : f.Surj) (hρ : 0 ≤ ρ) (a : A.Narrow ρ) : B.Narrow ρ :=
  Limited.of_le a (Wire.mass_nonneg hρ _) (h.mass hρ)
end Hom

end OAI.AlgebraicGeometry.ZilberPink.Grid

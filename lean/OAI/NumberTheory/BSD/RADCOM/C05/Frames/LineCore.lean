module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.FilterProduct
public import OAI.NumberTheory.RankCircuits.Trop

/-!
# An ultrapower of the real line

A sequencing line (`OAI.NumberTheory.BSD.RADCOM.Frames.Line`) bundles a free ultrafilter on ℕ. Here
we establish an opaque package for its ordered field of real sequences
modulo eventual equality; actually the ultraproduct of ℝ. For the
asymptotic API see `Line`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.RankCircuits.Growth

/-- Filter along the sequence of stages. -/
structure Line where
  ul : Ultrafilter ℕ
  top : (ul : Filter ℕ) ≤ atTop

namespace Line

variable (u : Line)

/-- Filter. -/
abbrev l : Filter ℕ := u.ul

/-- Presentation. -/
structure Package where
  K : Type
  [field : Field K]
  [order : LinearOrder K]
  [strict : IsStrictOrderedRing K]
  g : (ℕ → ℝ) →+* K
  inv : ∀ f, g (fun n => (f n)⁻¹) = (g f)⁻¹
  abs : ∀ f, g (fun n => |f n|) = |g f|
  surj : Function.Surjective g
  le_iff : ∀ f g', g f ≤ g g' ↔ ∀ᶠ n in u.l, f n ≤ g' n

attribute [instance] Package.field Package.order Package.strict

/-- Opaque for kernel performance. -/
opaque pkg : Package u := {
  K := Germ (u.ul : Filter ℕ) ℝ
  g :=
    { toFun := fun f => (f : Germ (u.ul : Filter ℕ) ℝ)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  inv _ := rfl
  abs _ := rfl
  surj x := Germ.inductionOn x fun f => ⟨f, rfl⟩
  le_iff _ _ := Germ.coe_le
}

def K : Type := u.pkg.K

instance : Field u.K := u.pkg.field
instance : LinearOrder u.K := u.pkg.order
instance : IsStrictOrderedRing u.K := u.pkg.strict

/-- Germ in the ultraproduct. -/
def g (f : ℕ → ℝ) : u.K := u.pkg.g f

theorem surj : Function.Surjective u.g := u.pkg.surj

variable {f h : ℕ → ℝ}

theorem le_iff : u.g f ≤ u.g h ↔ ∀ᶠ n in u.l, f n ≤ h n := u.pkg.le_iff ..

theorem lt_iff : u.g f < u.g h ↔ ∀ᶠ n in u.l, f n < h n := by
  simp only [← not_le, u.le_iff, l, Ultrafilter.eventually_not]

theorem eq_iff : u.g f = u.g h ↔ ∀ᶠ n in u.l, f n = h n := by
  simp only [le_antisymm_iff, eventually_and, u.le_iff]

theorem le (p : ∀ n, f n ≤ h n) : u.g f ≤ u.g h :=
  u.le_iff.mpr (Eventually.of_forall p)

theorem lt (p : ∀ n, f n < h n) : u.g f < u.g h :=
  u.lt_iff.mpr (Eventually.of_forall p)

theorem eq (p : ∀ n, f n = h n) : u.g f = u.g h :=
  u.eq_iff.mpr (Eventually.of_forall p)

/-- Standard value. -/
def c (x : ℝ) : u.K := u.g (fun _ => x)

theorem c_le_iff {x y} : u.c x ≤ u.c y ↔ x ≤ y :=
  u.le_iff.trans eventually_const

theorem c_lt_iff {x y} : u.c x < u.c y ↔ x < y :=
  u.lt_iff.trans eventually_const

theorem c_eq_iff {x y} : u.c x = u.c y ↔ x = y :=
  u.eq_iff.trans eventually_const

end Line

/-- Equal up to infinitesimals. -/
scoped notation:50 x:51 " ≈ᵢ " y:51 => AlmostEq 2 x y
/-- Inequality up to infinitesimals. -/
scoped notation:50 x:51 " ≤ᵢ " y:51 => AlmostLE 2 x y

end OAI.NumberTheory.BSD.RADCOM.Frames

/-- Move arithmetic operations out of `Line.g` and `Line.c`. -/
register_simp_attr g_pull

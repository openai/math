module

public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
public import OAI.Combinatorics.Langlands.WalkDefs
public import Mathlib.Algebra.Module.FinitePresentation

/-!
# Box size, length and rectangles

For Paper 1 (measurements, Witt register), Paper 8 §F5.2 and related arguments.
We work on all modules. On small modules this agrees with the manuscript's length;
on larger ones, it also agrees whenever defined as a filtered colimit of small modules
with injective transition maps.

Length and gap use natural-log units (i.e. atom `(p,Θ r)` has length `r * log p`).
Depth uses `p` units.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Combinatorics.Langlands NumberTheory.Langlands

open scoped ENNReal

variable (p : ℕ) [Fact p.Prime]
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]

/-- Valuation on AinfC through mod `p`, in natural-log units. -/
def boxVal (x : AinfC p) : ℝ≥0∞ :=
  if ‖x.coeff 0‖ = 0 then ∞ else ENNReal.ofReal (-Real.log ‖x.coeff 0‖)

opaque boxOutData (X Y : Submodule (AinfC p) M) :
    {t : ℝ≥0∞ // t = valGap (boxVal p) X Y} := ⟨_, rfl⟩

/-- The length of X modulo Y (directed gap). -/
def boxOut (X Y : Submodule (AinfC p) M) : ℝ≥0∞ := (boxOutData p X Y).1

theorem boxOut_eq (X Y : Submodule (AinfC p) M) :
    boxOut p X Y = valGap (boxVal p) X Y := (boxOutData p X Y).2

/-- The real-valued length of X modulo Y. Use only if finite. -/
def boxGap (X Y : Submodule (AinfC p) M) : ℝ := (boxOut p X Y).toReal

variable (M)

/-- The length of an AinfC module. Normalization: natural log. -/
def boxLen : ℝ≥0∞ := boxOut p (M := M) ⊤ ⊥

/-- Real-valued box length; use only if finite. -/
def boxReal : ℝ := (boxLen p M).toReal

/-- Two-generator ideal. -/
def boxPair {T : Type*} [CommRing T] (x y : T) : Ideal T := Ideal.span {x, y}

/-- Rectangle ideal. -/
def boxRect (n : ℕ) (r : ℚ) : Ideal (AinfC p) := boxPair (p^n) (boxBracket p r)

/-- Module killed by a rectangle. -/
structure BoxBound (n : ℕ) (r : ℚ) : Prop where
  pow (x : M) : ((p : AinfC p)^n) • x = 0
  bracket (x : M) : boxBracket p r • x = 0

/-- Small modules: finitely presented, killed by some rectangle. -/
structure BoxSmall : Prop where
  fp : Module.FinitePresentation (AinfC p) M
  bound : ∃ n r, BoxBound p M n r

end OAI.ArithmeticGeometry.Langlands

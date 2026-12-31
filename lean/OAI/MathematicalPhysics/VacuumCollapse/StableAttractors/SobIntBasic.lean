module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Integer-order Sobolev spaces, in coordinates

This is the field (as opposed to distribution) API for Sobolev spaces.
Derivatives are weak, on the interior of the indicated set; norms use
Lebesgue measure on that interior and ordered coordinate partials up to
the given order. Use `HOn` to require a particular everywhere-defined
continuous representative. For local regularity, `HAt` is ambient
and `HNear` uses local extensions.

Use with finite-dimensional target.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev volIn (s : Set (X d)) : Measure (X d) :=
  volume.restrict (interior s)

/-- `g` is an L² weak partial (used for `f` locally integrable). -/
structure IsWpd (s : Set (X d)) (i : Fin d) (f g : X d → E) : Prop where
  lp : MemLp g 2 (volIn s)
  ibp (φ : X d → ℝ) : ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior s →
    (∫ x, φ x • g x) = - ∫ x, pd i φ x • f x

open Classical in
/-- A representative of the L² weak partial if available.
Prefers the classical derivative whenever compatible. -/
def wpd (s : Set (X d)) (i : Fin d) (f : X d → E) : X d → E :=
  if IsWpd s i f (pd i f) then pd i f else epsilon (IsWpd s i f)

def wpds (s : Set (X d)) (w : List (Fin d)) (f : X d → E) : X d → E :=
  w.foldr (wpd s) f

/-- L² with all coordinate weak partial derivatives through order `n` in L². -/
structure MemH (n : ℕ) (f : X d → E) (s : Set (X d)) : Prop where
  lp : MemLp f 2 (volIn s)
  deriv (w : List (Fin d)) : w.length < n → ∀ i,
    IsWpd s i (wpds s w f) (wpds s (i :: w) f)

def hWords (d : ℕ) : ℕ → Finset (List (Fin d))
  | 0 => {[]}
  | n+1 => insert [] (Finset.univ.biUnion fun i => (hWords d n).image (List.cons i))

def hNorm (n : ℕ) (f : X d → E) (s : Set (X d)) : ℝ :=
  Real.sqrt (∑ w ∈ hWords d n, lpNorm (wpds s w f) 2 (volIn s) ^ 2)

/-- Sobolev membership on the interior; continuous on all of `s`. -/
structure HOn (n : ℕ) (f : X d → E) (s : Set (X d)) : Prop where
  mem : MemH n f s
  continuousOn : ContinuousOn f s

def HAt (n : ℕ) (f : X d → E) (x : X d) : Prop :=
  ∃ t ∈ 𝓝 x, HOn n f t

def HNear (n : ℕ) (f : X d → E) (s : Set (X d)) : Prop :=
  ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∃ g, HOn n g t ∧ EqOn f g (s ∩ t)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

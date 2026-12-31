module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Common coordinate/smooth calculus conventions

Functions for ordinary calculus are total. Even when using them on
non-open sets, we use **ambient** derivatives; extensions across
boundaries should be smooth to the required order.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Distinguished axes with continuous linear coordinates.
For finite index type this gives a basis (see `Calc.Axes`).
In particular, functions on tuples of reals use the standard
coordinates; for a single real variable the index is `()`. -/
class Axes (E : Type) (ι : outParam Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  vec : ι → E
  coord : ι → E →L[ℝ] ℝ
  ext {x y : E} : (∀ i, coord i x = coord i y) → x = y
  self (i) : coord i (vec i) = 1
  ne {i j} : i ≠ j → coord i (vec j) = 0

variable {E F ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (E) in
/-- The coordinate vectors. -/
def axis [Axes E ι] : ι → E := Axes.vec

instance [Fintype ι] [DecidableEq ι] : Axes (ι → ℝ) ι where
  vec i := Pi.single i 1
  coord := ContinuousLinearMap.proj
  ext h := funext h
  self i := Pi.single_eq_same i _
  ne h := Pi.single_eq_of_ne h _

instance : Axes ℝ Unit where
  vec _ := 1
  coord _ := .id ℝ ℝ
  ext h := h ()
  self _ := rfl
  ne h := (h (Subsingleton.elim _ _)).elim

instance [Axes E ι] [Axes F κ] : Axes (E × F) (ι ⊕ κ) where
  vec := Sum.elim (fun i => (axis E i, 0)) (fun j => (0, axis F j))
  coord := Sum.elim (fun i => (Axes.coord i).comp (.fst ℝ E F))
    (fun j => (Axes.coord j).comp (.snd ℝ E F))
  ext h := Prod.ext (Axes.ext fun i => h (.inl i)) (Axes.ext fun j => h (.inr j))
  self := by
    rintro (i | j)
    · exact Axes.self (E := E) _
    · exact Axes.self (E := F) _
  ne := by
    rintro (i | i) (j | j) h
    · exact Axes.ne (E := E) (fun e => h (congrArg _ e))
    · exact (Axes.coord (E := E) i).map_zero
    · exact (Axes.coord (E := F) i).map_zero
    · exact Axes.ne (E := F) (fun e => h (congrArg _ e))

/-- Partial derivative in coordinate `i`, taken via the total Fréchet derivative
(so zero at points of non-differentiability). -/
def pd [Axes E ι] (i : ι) (f : E → F) (x : E) : F :=
  fderiv ℝ f x (axis E i)

/-- Iterated partial derivative, outermost index first. -/
def pds [Axes E ι] (w : List ι) (f : E → F) : E → F := w.foldr pd f

/-- `C^k` near `x`, in the mathlib sense. At `k = ⊤`, this is a per-order
condition: for every finite `n`, the function is `C^n` in some neighborhood
of `x` (which may depend on `n`). -/
abbrev CAt (k : ℕ∞) (f : E → F) (x : E) : Prop := ContDiffAt ℝ k f x

/-- Ambient smoothness along `s` (at points of `s`, not just within). -/
def COn (k : ℕ∞) (f : E → F) (s : Set E) : Prop := ∀ x ∈ s, CAt k f x

example (f : (Fin 4 → ℝ) → ℝ) : pd 0 f = pds [0] f := rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

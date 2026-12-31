module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Selector
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.PosReal.Additive
import Mathlib.Analysis.Real.Sqrt

/-!
# The metric on consistent families

It suffices to inspect the representative at a single
time, both for injectivity and convergence.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid

open EN Filter Topology

variable {K L : LabelKit} {R : Grid K L} {G : Geo L} {A : Lab K}
  {x y : ∀ t, State G (R.part t A)}

theorem Consistent.add (hx : R.Consistent x) (s t : Time) :
    push (R.combine (.plus s t (s+t) rfl) A) (x s ⊗ₑ x t) = x (s+t) :=
  Slice.tests_plus hx s t _ _

theorem Consistent.dist_sq (hx : R.Consistent x) (hy : R.Consistent y) (t : Time) :
    dist (x t) (y t) ^ 2 = t.val * dist (x 1) (y 1) ^ 2 := by
  apply PosReal.linear_of_additive (fun t => dist (x t) (y t) ^ 2) (fun _ => sq_nonneg _)
  intro a b
  rw [← hx.add, ← hy.add, dist_push, dist_tens_sq]

theorem Consistent.eq (hx : R.Consistent x) (hy : R.Consistent y) {t}
    (h : x t = y t) : x = y := by
  have hz := (hx.dist_sq hy t).symm
  simp [h, t.property.ne'] at hz
  funext s
  simpa [hz] using hx.dist_sq hy s

variable {z : ℕ → ∀ t, State G (R.part t A)}

theorem consistent_limit (hz : ∀ n, R.Consistent (z n))
    (ht : ∀ t, Tendsto (fun n => z n t) atTop (𝓝 (x t))) : R.Consistent x := by
  unfold Consistent at *
  filter_upwards [eventually_countable_forall.mpr hz] with d hd
  refine tendsto_nhds_unique ?_ (ht d.total)
  rw [tendsto_iff_dist_tendsto_zero]
  have l (t) := (tendsto_iff_dist_tendsto_zero.mp (ht t)).pow 2
  have h := ((l d.lhs).add (l d.rhs)).sqrt
  rw [zero_pow (by decide), add_zero, Real.sqrt_zero] at h
  simpa only [← hd, dist_push, ← dist_tens_sq, Real.sqrt_sq dist_nonneg] using h

theorem consistent_complete (hz : ∀ n, R.Consistent (z n))
    (hc : CauchySeq (fun n => z n 1)) :
    ∃ x, R.Consistent x ∧ ∀ t, Tendsto (fun n => z n t) atTop (𝓝 (x t)) := by
  have h (t : Time) : CauchySeq (fun n => z n t) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hc ⊢
    have h := ((hc.pow 2).const_mul t.val).sqrt
    rw [zero_pow (by decide), mul_zero, Real.sqrt_zero] at h
    apply h.congr
    intro n
    rw [← (hz _).dist_sq (hz _), Real.sqrt_sq dist_nonneg]
  choose x hx using fun t => cauchySeq_tendsto_of_complete (h t)
  exact ⟨x, consistent_limit hz hx, hx⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid

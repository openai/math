module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Line
public import OAI.NumberTheory.Langlands.Tensor.SoftBasic
import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Paying for a signal; partition into subarrays
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

def sites (J : ℝ) : Finset ℂ := {↑J, 0, Complex.I}

lemma sites_nonempty (J) : (sites J).Nonempty := by simp [sites]

@[simp]
lemma mem_sites {J : ℝ} {x : ℂ} :
    x ∈ sites J ↔ x = J ∨ x = 0 ∨ x = Complex.I := by simp [sites]

namespace Fare

variable {K α ι : Type} [Field K] (p : Fare K)
variable [Finite α] [Nonempty α]

lemma width_sites {J : ℝ} (hJ : 0 ≤ J) :
    p.price.width .trivial (sites J) ≤ J+1 := by
  refine (p.law.toLaw.width_insert_le _ 0 _).trans ?_
  rw [Finset.insert_idem]
  have h := p.law.gap_eq 0 Complex.I
  unfold Price.gap at h
  rw [h, p.law.gap_eq]
  simp [abs_of_nonneg hJ, add_comm]

/-- If T reads signal f at x, we can use this at y to read U,
at the cost of sending f. -/
lemma send [Finite ι] [Nonempty ι]
    (T U : Tape ℂ α) (x y : ℂ) (f : α → ι)
    (hr : ∀ i j, T.fmt.eqAt x i j → f i = f j)
    (hu : ∀ z i j, T.fmt.eqAt z i j → (z=y → f i=f j) → U.fmt.eqAt z i j)
    (hs : ∀ i, U.score i ≤ T.score i) :
    p.cost U ≤ p.cost T + dist x y * Real.log (Nat.card ι) := by
  rw [← p.cost_thread, ← p.cost_prod]

  refine p.cost_face _ _ (fun i => (i, f i)) (fun j => if f j.1 = j.2 then 0 else 1)
    (.site x ?_) (fun _ => by split <;> norm_num) ?_ ?_ ?_
  · intro i j h
    rw [hr _ _ h.1, (Tape.line_eqAt ..).mp h.2 (.inl rfl)]
  · rintro ⟨i,j⟩
    simp [Set.mem_range]
  · exact fun z i j h => hu z i j h.1 (fun e => (Tape.line_eqAt ..).mp h.2 (.inr e))
  · simpa [Tape.thread]

def piece (T : Tape ℂ α) (s : Set α) : WithBot ℝ :=
  p.price.score T.fmt (s.indicator fun _ => 1) T.score

lemma part [Fintype ι] (T : Tape ℂ α) (f : α → ι)
    {J : ℝ} (hJ : 0 ≤ J) (hs : T.fmt.On (sites J)) :
    (p.cost T : WithBot ℝ) ≤ soft (J+1) (fun i => p.piece T {a | f a = i}) := by
  have h := p.sc.sum_le _ (sites_nonempty _) hs
    (fun i => {a | f a=i}.indicator fun _ => 1) T.valid
  have e (a) : ∑ᶠ i, {a | f a=i}.indicator (fun _ => (1:K)) a = 1 := by
    simp [Set.indicator, finsum_eq_sum_of_fintype]
  simp only [e, Tariff.side_trivial, mul_zero, add_zero] at h
  rw [p.coe_cost]
  exact h.trans (soft_parameter (p.width_sites hJ) _)

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

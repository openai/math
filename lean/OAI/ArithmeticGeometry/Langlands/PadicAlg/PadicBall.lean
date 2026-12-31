module

public import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial
public import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# p-adic completeness of the unit ball
-/

public section
namespace OAI.ArithmeticGeometry.Langlands.PadicAlg

open NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]
variable (A : Type*) [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A]

lemma not_isUnit_p_ball : ¬IsUnit (p : unitBall A) := by
  intro h
  have h1 := (p_dvd (p := p) (1 : unitBall A)).mp h.dvd
  rw [norm_one] at h1
  exact (pinv_lt_one p).not_ge h1

lemma isAdic_ball : IsAdic (Ideal.span {(p : unitBall A)}) := by
  let I := Ideal.span {(p : unitBall A)}
  have eq (n : ℕ) :
      (↑(I^n) : Set (unitBall A)) = Metric.closedBall 0 ((p : ℝ)⁻¹ ^ n) := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, show I^n = _ from Ideal.span_singleton_pow _ _,
      SetLike.mem_coe, Ideal.mem_span_singleton, pow_dvd]
  refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [eq n]
    exact IsUltrametricDist.isOpen_closedBall _ (pow_pos (inv_pos_real p) _).ne'
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (pinv_lt_one p)
    exact ⟨n, by rw [eq n]; exact (Metric.closedBall_subset_ball hn).trans h⟩

lemma isAdicComplete_ball [CompleteSpace A] :
    IsAdicComplete (Ideal.span {(p : unitBall A)}) (unitBall A) :=
  (isAdic_ball p A).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

end OAI.ArithmeticGeometry.Langlands.PadicAlg

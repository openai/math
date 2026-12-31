module

public import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
public import Mathlib.Probability.Distributions.Gaussian.Real

public section
noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands Probability.Langlands
open MeasureTheory ProbabilityTheory

/-- The universal positive conversion constant from Gaussian displacement
distance to directed gap. -/
def normalK : ℝ := callPayoff (gaussianReal 0 1) 0

lemma normalK_pos : 0 < normalK := by
  have hi : Integrable (fun x => max x 0) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).sup (integrable_const 0)
  simp only [normalK, callPayoff, sub_zero]
  apply (integral_pos_iff_support_of_nonneg (fun _ => le_max_right ..) hi).mpr
  refine pos_iff_ne_zero.mpr fun h => ?_
  have p : 0 < volume (Set.Ioi (0 : ℝ)) := by simp
  refine p.ne' (measure_mono_null ?_ (gaussianReal_absolutelyContinuous' 0 one_ne_zero h))
  intro x (hx : 0 < x)
  exact (hx.trans_le (le_max_left ..)).ne'

lemma normalPay {d : ℝ} (hd : 0 ≤ d) :
    callPayoff (gaussianReal 0 ((d^2).toNNReal)) 0 = d * normalK := by
  have h : gaussianReal 0 ((d^2).toNNReal) = (gaussianReal 0 1).map (d * ·) := by
    rw [gaussianReal_map_const_mul, mul_one, mul_zero]
    congr 1
    ext
    simp [sq_nonneg]
  simp only [normalK, callPayoff, h, sub_zero]
  rw [integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  congr
  funext x
  rw [mul_max_of_nonneg _ _ hd, mul_zero]

lemma normal_gap {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (x y : Score2 L) (h : x.diffLaw y = gaussianReal 0 ((dist x y)^2).toNNReal) :
    gap x y = normalK * dist x y := by
  rw [gap_eq, Score2.rk_eq, Score2.rk_eq, mul_comm, ← normalPay dist_nonneg,
    ← h, Score.callPayoff_diffLaw x.l2.l1 y.l2.l1]
  simp

end OAI.Combinatorics.Langlands

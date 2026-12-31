module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.CategoryTheory.Langlands.SingularAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongSlope
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.Probability.Langlands.Call

/-! # Generic HN singular laws transport along strong maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S)

namespace Strong

open CategoryTheory.Langlands Probability.Langlands

variable [Coherent R] [Coherent S] {m} (s : m.Strong)

include s in
theorem scale_hn_ge (X : R.Bundle) (a t : ℝ) :
    ((m.bundle X).hn.scale a).ge t = m.g.sub ((X.hn.scale a).ge t) := by
  rcases lt_or_ge 0 a with ha|ha
  · rw [Score.ge_scale _ ha, Score.ge_scale _ ha, s.hn_ge]
  · rw [Score.scale_neg_or_zero _ ha, Score.scale_neg_or_zero _ ha]
    by_cases ht : t ≤ 0 <;> simp [Score.zero_def, ht]

private theorem l1 (X : R.Bundle) (a : ℝ) : (X.hn.scale a).L1 :=
  X.degree.hn_l1.scale a


variable [SingAPI R.G] [SingAPI S.G]
include s

theorem hn_singLaw (X Y : R.Bundle) (a b : ℝ) (f : Mor X.gen Y.gen) :
    singLaw (X.hn.scale a) (Y.hn.scale b) f =
    singLaw ((m.bundle X).hn.scale a) ((m.bundle Y).hn.scale b) (m.g.map f) := by
  have scales : m.g.Scales 1 := AF.scales_one_iff.mpr ⟨m.exactG, m.rank_eq⟩
  refine measure_ext_of_callPayoff (singLaw_integrable (l1 ..) (l1 ..) _)
    (singLaw_integrable (l1 ..) (l1 ..) _) (fun t => ?_)
  refine (singCall_integral (l1 ..) (l1 ..) f t).trans (Eq.trans ?_ (singCall_integral (l1 ..) (l1 ..) _ t).symm)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [s.scale_hn_ge, s.scale_hn_ge, ← m.exactG.sub_push]
  simp only [gap, ← m.exactG.sub_inf, Sb.rk_eq, scales.sb_eq]

end Strong
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

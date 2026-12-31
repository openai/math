module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.EN.Print.Thermometer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-! # The thermometer of a Gaussian lift -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R]
  {N : Sky K R} (G : GLift N) [G.Sound] (t : PosReal)

theorem clear_flag {A : Lab K} {x : State N.gen A} (h : N.height x = 0) (s : ℝ) :
    (G.row t A).bdl.Clear ((G.flag t x).ge s) := by
  by_cases hx : x = 0
  · rw [hx, G.flag_zero]
    change (G.row t A).bdl.d ((Score.constant 0).ge s) = 0
    rw [Score.ge_constant]
    split
    · simp [(G.neutral t A).deg]
    · simp
  have eq := Sound.level (G := G) t x hx s
  rw [h, mul_zero, mul_zero] at eq
  exact neg_injective (by rw [neg_zero]; exact eq)

theorem thermal : (G.gen t).Thermal (G.regs t) := by
  have : N.Blue := Sound.blue (G := G)
  intro A e _ s
  let W := N.world Empty.elim
  have h : N.height (anchor N.gen A e) = 0 :=
    (WorldLaw.height_warm (W := W) 0 e).trans (WorldLaw.height_zero (W := W) A)
  exact G.clear_flag t h s

variable [NeutralTensor R]

def thermometer : Thermometer (G.regs t).onNeutral := (G.thermal t).thermometer

theorem matches_thermometer :
    (G.gen t).Matches (G.regs t) (G.thermometer t) :=
  (G.thermal t).matches_thermometer

theorem thermometer_pos (A : Lab K) :
    (R.scales_nGen.rankHom ((G.regs t).onNeutral A)).mapScore
      ((G.thermometer t).m A).score = (G.flag t (anchor N.gen A 1)).toScore := by
  rw [← Meter.score_push, G.matches_thermometer t A]
  exact (G.gen t).anchorMeter_pos A

theorem thermometer_neg (A : Lab K) :
    (R.scales_nGen.rankHom ((G.regs t).onNeutral A)).mapScore
      ((G.thermometer t).m A).negScore = (G.flag t (anchor N.gen A (-1))).toScore := by
  rw [← Meter.negScore_push, G.matches_thermometer t A]
  exact (G.gen t).anchorMeter_neg A

theorem thermometer_measure (A : Lab K) :
    ((G.thermometer t).m A).measure =
      ProbabilityTheory.gaussianReal 0 (t.val * N.gen.rate A).toNNReal := by
  have e := congrArg Score.law (G.thermometer_pos t A)
  rw [← Meter.score_push, Meter.law_score, Meter.measure_push,
    AF.Scales.scale_rankHom, ENNReal.ofReal_one, one_smul] at e
  rw [e, G.law_flag, dist_anchor_zero_sq, one_pow, one_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

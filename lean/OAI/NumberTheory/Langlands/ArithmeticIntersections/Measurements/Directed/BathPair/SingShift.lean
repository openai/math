module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Formula
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.Probability.Langlands.CappedBasic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Shifting the pair test flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open CategoryTheory.Langlands Probability.Langlands

open Arith _root_.MeasureTheory Filter
open scoped Ac NNReal _root_.Topology


variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [SingAPI C]
    {X Y : C} {F : Score (Sb X)} {G : Score (Sb Y)}

lemma cap_sing (hf : F.Bounded) (hg : G.Bounded) (f : Mor X Y) :
    Capped (singLaw F G f) := by
  rcases hf with ⟨_, b, h⟩
  rcases hg with ⟨a, _, k⟩
  refine ⟨inferInstance, b-a, (singLaw_ceiling_iff ..).mpr ?_⟩
  intro x
  rcases lt_or_ge b x with hx | hx
  · rw [h.ge_eq_bot hx, Mor.push_bot]
    exact bot_le
  · rw [k.ge_eq_top (show x-(b-a) ≤ a by linarith)]
    exact le_top

lemma call_shift (hf : F.Bounded) (hg : G.Bounded) (f : Mor X Y) (a b z : ℝ) :
    singCall (F.addConst a) (G.addConst b) f z = singCall F G f (z-(a-b)) := by
  rw [singCall_integral (hf.addConst _).l2.l1 (hg.addConst _).l2.l1,
    singCall_integral hf.l2.l1 hg.l2.l1, ← integral_add_right_eq_self _ a]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [Score.ge_addConst, Score.ge_addConst, add_sub_cancel_right,
    show x+a-z-b = x-(z-(a-b)) by ring]

lemma law_shift (hf : F.Bounded) (hg : G.Bounded) (f : Mor X Y) (a b : ℝ) :
    singLaw (F.addConst a) (G.addConst b) f =
      singLaw F G f ∗ Measure.dirac (a-b) := by
  have k : Capped (Measure.dirac (a-b)) := ⟨inferInstance, a-b, by simp⟩
  apply (cap_sing (hf.addConst _) (hg.addConst _) f).ext ((cap_sing hf hg _).conv k)
  intro z
  rw [Measure.conv_dirac, callPayoff_map_add_const]
  exact call_shift hf hg ..

lemma price_shift (hf : F.Bounded) (hg : G.Bounded) (f : Mor X Y) (a b z : ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    ↑z < thermal (singLaw (F.addConst a) (G.addConst b) f) d ↔
      ↑(z-(a-b)) < thermal (singLaw F G f) d := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [(cap_sing (hf.addConst _) (hg.addConst _) _).lt_thermal_zero,
      (cap_sing hf hg _).lt_thermal_zero]
    exact iff_of_eq (congrArg (0 < ·) (call_shift hf hg f a b z))
  rw [lt_thermal_pos hd, lt_thermal_pos hd, law_shift hf hg,
    thermalZ_conv, thermalZ_dirac, sub_div z, Real.exp_sub, div_lt_iff₀ (Real.exp_pos _)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

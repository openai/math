module

public import OAI.NumberTheory.Langlands.Mix
import OAI.ArithmeticGeometry.Langlands.MixProof.MixRank
import OAI.ArithmeticGeometry.Langlands.MixProof.MixTensor
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.TailTensorBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Score.Score
import OAI.NumberTheory.Langlands.RankedLimit

/-! Closing the score-mixture calculus. -/

namespace OAI.ArithmeticGeometry.Langlands.MixProof

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open Filter MeasureTheory

universe u

variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C] [TauDepth C]
variable {X : FB C}
variable (A : Score (Sb (gen C X))) (H : ℝ)

private theorem high : (⨆ t, genRed H (A.ge t)) = ⊤ := by
  by_contra h
  apply (rk_strictMono (lt_top_iff_ne_top.mpr h)).not_ge
  conv_lhs => rw [← genRed_top H (B := X), rk_genRed]
  refine le_of_tendsto (((continuous_rk.tendsto _).comp A.tendsto_ge_atBot).const_mul _) ?_
  filter_upwards with t
  rw [Function.comp_apply, ← rk_genRed]
  exact rk_strictMono.monotone (le_iSup (fun t => genRed H (A.ge t)) t)

variable [LocalCore C] [SemTensor C] [TailTensor C] {Y : C}

omit [LocalCore C] [TailTensor C] in
private theorem mono : Monotone (A.sliceMix H (Y := Y)) :=
  fun _ _ h => iSup_mono fun t => Sb.tensor_mono le_rfl (h t)

private theorem join (W V : ℝ → Sb Y) :
    A.sliceMix H (W ⊔ V) = A.sliceMix H W ⊔ A.sliceMix H V := by
  simp only [Score.sliceMix, Pi.sup_apply, Sb.tensor_sup, iSup_sup_eq]

variable [Subsingleton (Eval C)]

private theorem good : A.MixGood H where
  mono h := mono A H h
  sup := join A H
  bot := by simp [Score.sliceMix, Sb.tensor_bot]
  const S := by
    unfold Score.sliceMix
    rw [← tensorSup (killed_win _ _), high]
  rk := rank A
  inf {_} k {W V} hw hv := by
    by_contra h
    have lt := rk_strictMono (lt_of_le_of_ne
      (le_inf (mono A H inf_le_left) (mono A H inf_le_right)) h)
    have eq := rk_sup_add_rk_inf (A.sliceMix H W) (A.sliceMix H V)
    apply lt.ne
    apply add_left_cancel (a := rk (A.sliceMix H W ⊔ A.sliceMix H V))
    have hs : Monotone (W ⊔ V) := hw.sup hv
    have hi : Monotone (W ⊓ V) := hw.inf hv
    rw [eq, ← join, rank A k hs, rank A k hi, rank A k hw, rank A k hv,
      ← integral_add (integrable_rank hs) (integrable_rank hi),
      ← integral_add (integrable_rank hw) (integrable_rank hv)]
    simp only [Pi.sup_apply, Pi.inf_apply, rk_sup_add_rk_inf]
  push f W := by
    unfold Score.sliceMix
    rw [(win H X ◁ₐ f).gc.l_iSup]
    simp only [Sb.push_tensor, Mor.aid_push]
  tensor {Y Z} W S := by
    unfold Score.sliceMix
    rw [tensorSup ((killed_win _ _).tensor_right _), (tAssoc (win H X) Y Z).hom.gc.l_iSup]
    simp only [Sb.assoc_push_tensor]

public theorem api : MixAPI.{u} where
  good A H := good A H

end OAI.ArithmeticGeometry.Langlands.MixProof

module

public import OAI.CategoryTheory.Langlands.TailTensor
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.CategoryTheory.Langlands.LocalProfileTensor
import OAI.NumberTheory.Langlands.Length.Integral
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Continuity lemma used in score mixing

Tensoring against a fixed cut preserves all joins on cuts of a
bounded-depth object. In fact it is Lipschitz.
-/

namespace OAI.ArithmeticGeometry.Langlands

namespace MixProof

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open MeasureTheory Depths

variable {C : Ac} [Abel C] [Measured C] {X Y Z : C}

private theorem aux (f : Mor X Y) (g : Mor Y Z) :
    gap f.range g.ker = (len C).rk (f ≫ₐ g) := by
  rw [gap, Sb.rk_eq, Sb.rk_eq, sub_eq_iff_eq_add, Length.rk, Mor.range_seq]
  exact ((len C).sb_push_add _ _).symm

variable [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] {d : ℝ}

private theorem bound (k : Killed d X) (Y : C) :
    len C (X ⊗ₒ Y) ≤ len C X * (len C).profile Y 0 := by
  have k' := k.tensor_right Y
  rw [← (len C).integral_profile_total k', ← (len C).integral_profile_total k,
    ← integral_mul_const]
  apply integral_mono ((len C).integrableOn_profile k')
    (((len C).integrableOn_profile k).mul_const _)
  intro t
  rw [ProfileTensor.profile_tensor]
  exact mul_le_mul_of_nonneg_left ((len C).profile_le_initial Y t)
    ((len C).profile_nonneg _ _)

private theorem gap_bound (k : Killed d X) (Y : C) (S T : Sb X) :
    gap ((tRight Y).sub S) ((tRight Y).sub T) ≤
      (len C).profile Y 0 * gap S T := by
  rw [(tRight_rightExact Y).sub_eq_ker_proj T]
  unfold AF.sub
  rw [aux, ← AF.map_seq, Sb.gap_eq_rk, mul_comm]
  let f := S.incl ≫ₐ T.proj
  have k' := (k.epic T.proj_epic).monic f.range.incl_monic
  refine le_trans ?_ (bound k' Y)
  change (len C).rk ((tRight Y).map f) ≤ _
  conv_lhs => rw [← f.factor_incl, AF.map_seq]
  exact ((len C).rk_seq_le_left _ _).trans ((len C).rk_le_tgt _)

attribute [local instance] RankMetric.supConvergenceClass RankMetric.orderClosedTopology

public theorem tensorSup [LengthComplete C] (k : Killed d X)
    (V : Sb Y) {ι : Sort*} (U : ι → Sb X) :
    (⨆ i, U i).tensor V = ⨆ i, (U i).tensor V := by
  simp_rw [Sb.tensor_eq_push_right]
  have h : LipschitzWith ⟨_, (len C).profile_nonneg V.obj 0⟩
      ((tRight V.obj).sub (X := X)) := by
    apply LipschitzWith.of_dist_le_mul
    intro S T
    change gap _ _ + gap _ _ ≤ _ * (gap S T + gap T S)
    rw [mul_add]
    exact add_le_add (gap_bound k _ _ _) (gap_bound k _ _ _)
  rw [map_iSup_of_continuous h.continuous _ (tRight_rightExact _).sub_sup, (X ◁ₐ V.incl).gc.l_iSup]
  exact AF.sub_bot _

end MixProof
end OAI.ArithmeticGeometry.Langlands

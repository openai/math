module

public import OAI.NumberTheory.Langlands.Witness
public import OAI.NumberTheory.Langlands.ThinSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval

import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Wire compatibility
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem Contact.pull : Contact.Pull where
  kernel := by
    intro B _ T _ _ L M h r t l hl w _ A
    exact (hl.label.kernel_post hl.tape _ (Tower.Level.projOfLE_surjective h) w A).symm

namespace Tower.Level.IsTape

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
  {r} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K}
  [LevelSourceAPI] (h : L.IsTape l)

include h

private theorem ranked : l.RankedPackets := by
  have g := h.source_good.toRankLaws
  refine ⟨h.tape.mult_pos, ?_, ?_, fun _ => g.ker_antitone, fun _ => g.continuous_ker⟩
  · intro w hw A
    rw [show (t.T w).rank = rk (⊤ : (t.T w).Cut) from (Sb.rk_top (t.T w).gen).symm]
    change rk (⊤ : (l.source.T w).Cut) - rk (l.source.ker w A) = l.source.mult * _
    rw [g.rk_top hw, g.rk_ker hw, ← mul_sub]
    rcases le_total w A.mass with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_sub_cancel]
  · intro A E hd w hw
    have hr := (A.mass_sup_le_add E).trans hw
    have hi : A ⊓ E = 0 := by
      ext x
      change min (A x) (E x) = 0
      by_cases ha : A x = 0
      · simp [ha]
      · have : E x = 0 := by_contra fun he => Set.disjoint_left.mp hd ha he
        simp [this]
    exact (g.ker_inf hr).symm.trans (by rw [hi, g.ker_zero ((A ⊔ E).mass_nonneg.trans hr)])

variable [HaveSpectrum]

theorem contact_partial : L.PartialPacket l := by
  have g := L.structured.toWspLaws
  refine ⟨h.ranked, ?_, ?_, ?_, ?_, ?_⟩
  · intro x w hw A
    rw [tanKernel_eq_wsp (h := h.tape.neutral hw)]
    exact g.wsp_clear x (h.mem_kernel hw A)
  · intro x w hw A
    rw [tanKernel_eq_wsp (h := h.tape.neutral hw)]
    exact g.wsp_rank x (h.mem_kernel hw A)
  · intro x w hw A E hle
    rw [tanKernel_eq_wsp (h := h.tape.neutral hw), tanKernel_eq_wsp (h := h.tape.neutral hw)]
    exact g.wsp_mono x (h.mem_kernel hw _) (h.mem_kernel hw _) (h.ranked.anti w hw hle)
  · intro x w hw
    have hh : LipschitzWith ⟨_,h.tape.mult_pos.le⟩ (L.tanKernel x l w) := by
      refine LipschitzWith.of_dist_le_mul (fun A E => ?_)
      rw [tanKernel_eq_wsp (h := h.tape.neutral hw), tanKernel_eq_wsp (h := h.tape.neutral hw)]
      exact (g.wsp_dist_le x (h.mem_kernel hw A) (h.mem_kernel hw E)).trans
        (h.source_good.toRankLaws.dist_ker_le hw A E)
    exact hh.continuous
  · intro x z w hw A
    rw [tanKernel_eq_wsp (h := h.tape.neutral hw), tanKernel_eq_wsp (h := h.tape.neutral hw)]
    exact (g.wsp_smul x z (h.mem_kernel hw A)).trans
      (congrArg _ (h.eval_kernel hw A z))

variable [EvalGapKit] [L.CompactLaws]

theorem contact_bridge (spec : ∀ v : B.R.Place, v.canSpec.Good) :
    L.Bridge l := by
  have g := L.structured.toWspLaws
  have r (v) (e : (B.compact v).Eval) : L.D.restrictSpec e.point =
      (L.compactPt v e).pt.toPoint := (L.point_compactPt v e).symm
  refine ⟨fun _ => h.tape.neutral, fun _ => h.mem_kernel, fun _ => h.eval_kernel,
    ?_, ?_, ?_, ?_⟩
  · intro x w hw A
    exact g.clear_mem (h.contact_partial.clear_tanKernel x hw A)
  · intro x w hw A z
    erw [L.eval_eq_act]
    exact L.sample_action.act_clear (h.tape.neutral hw)
      (h.contact_partial.clear_tanKernel x hw A) z
  · intro v e w hw A
    have := spec (B.compact v)
    have hc := h.contact_partial.clear_tanKernel (L.compactPt v e).pt hw A
    have he := g.wsp_tanDist (B.compact v).canSpec (r v e) (h.mem_kernel hw A) (g.clear_mem hc)
    rw [g.wsp_fixed _ (X := (h.tape.neutral hw).inN) (p := L.tanKernel (L.compactPt v e).pt l w A) hc, tanKernel_eq_wsp (h := h.tape.neutral hw), dist_self] at he
    rw [tanKernel_eq_wsp (h := h.tape.neutral hw)]
    exact he.symm
  · intro v e w hw A E
    have := spec (B.compact v)
    rw [tanKernel_eq_wsp (h := h.tape.neutral hw), tanKernel_eq_wsp (h := h.tape.neutral hw)]
    exact (g.wsp_tanGap _ (r v e) (h.mem_kernel hw A) (h.mem_kernel hw E)).symm

end Tower.Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve

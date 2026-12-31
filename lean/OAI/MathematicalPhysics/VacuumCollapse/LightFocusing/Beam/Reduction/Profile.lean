module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs

/-!
# High-frequency rescaling

A fixed smooth periodic amplitude compactly supported away from the
zero section gives a rapid symbol by rescaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Ultra SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf Filter Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Profile (f : ℝ → PS 3 → E) : Prop where
  cd : ContDiff ℝ ∞ (Function.uncurry f)
  per (t ξ) : TPer (fun x => f t (x, ξ))
  tail : ∃ T : ℝ, ∀ t u, T < |t| → T < |u| → f t = f u
  band : ∃ b B : ℝ, 0 < b ∧ ∀ t z, f t z ≠ 0 → ‖z.2‖ ∈ Icc b B

namespace Profile
open SmoothBranching

variable {f : ℝ → PS 3 → E}

lemma macroParam (h : Profile f) : MacroParam (fun t x ξ => f t (x, ξ)) := by
  obtain ⟨T, ht⟩ := h.tail
  obtain ⟨_, B, _, hs⟩ := h.band
  have van (t x ξ) (hl : B < ‖ξ‖) : f t (x, ξ) = 0 :=
    by_contradiction fun hn => hl.not_ge (hs _ _ hn).2
  refine RF.macroParam_of_fixed
    (h.cd.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)))
    (fun t x k => funext fun _ => h.per t _ x k) T
    (fun _ _ p q _ _ => congrFun (ht _ _ p q) _) B
    (fun _ _ p q _ _ => (van _ _ _ p).trans (van _ _ _ q).symm)

private lemma ceu : Continuous (eucl (n := 3)) := by unfold eucl; fun_prop

lemma band_eucl (h : Profile f) :
    ∃ b B : ℝ, 0 < b ∧ ∀ t z, f t z ≠ 0 → eucl z.2 ∈ Icc b B := by
  obtain ⟨b, R, hb, hs⟩ := h.band
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V 3) R).bddAbove_image ceu.continuousOn
  refine ⟨b, B, hb, fun t z hn => ⟨(hs _ _ hn).1.trans (norm_le_eucl _), ?_⟩⟩
  exact hB ⟨_, mem_closedBall_zero_iff.mpr (hs _ _ hn).2, rfl⟩

variable [Freq]
local notation "N" => Freq.N

private lemma compare {b B : ℝ} (hb : 0 < b) {ξ : Hy (V 3)}
    (h : Ev (eucl (N⁻¹ • ξ) ∈ Icc b B)) (d : ℝ) :
    N⁻¹ * brk ξ ≲[sharp] 1 ∧ 1 ≲[sharp] (brk ξ / N) ^ d := by
  have h' : Ev (N⁻¹ * brk ξ ∈ Icc b (1+B)) := by
    filter_upwards [Freq.huge.one_lt, h] with _ hN h
    have hpos := inv_pos.mpr (zero_lt_one.trans hN)
    rw [eucl_smul, abs_of_pos hpos] at h
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_left (eucl_le_brk _) hpos.le),
      (mul_le_mul_of_nonneg_left (brk_le_one_add_eucl _) hpos.le).trans ?_⟩
    rw [mul_add, mul_one]
    exact add_le_add (inv_le_one_of_one_le₀ hN.le) h.2
  constructor
  · refine Budget.of_at _ (Budget.const _ (1+B)) ?_
    filter_upwards [h'] with _ hh
    rw [abs_one, mul_one, abs_of_pos (hb.trans_le hh.1)]
    exact hh.2
  · have hc : ContinuousOn (fun x : ℝ => 1 / x ^ d) (Icc b (1+B)) :=
      continuousOn_const.div
        (continuousOn_id.rpow_const (fun _ hx => .inl (hb.trans_le hx.1).ne'))
        (fun _ hx => (Real.rpow_pos_of_pos (hb.trans_le hx.1) d).ne')
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
    refine Budget.of_at _ (Budget.const _ M) ?_
    filter_upwards [h'] with _ hh
    have hpos := Real.rpow_pos_of_pos (hb.trans_le hh.1) d
    rw [abs_one, div_eq_inv_mul, abs_of_pos hpos, ← div_le_iff₀ hpos]
    exact hM ⟨_, hh, rfl⟩

lemma rapid (h : Profile f) : TRapidSym 0 (fun t z => f t (z.1, N⁻¹ • z.2)) where
  per := .of_forall (fun t ξ => h.per t (N⁻¹ • ξ))
  jet t z d := by
    obtain ⟨b, B, hb, hs⟩ := h.band_eucl
    simp only [symZoom, Micro.zoom, neg_zero, Real.rpow_zero, Real.rpow_one, one_mul, one_smul,
      smul_add, smul_smul]
    let g : Hy ((ℝ × PS 3) → (ℝ × V 3) × V 3) :=
      fun y => ((y.1, z.1 + y.2.1), N⁻¹ • z.2 + (N⁻¹ * brk z.2) • y.2.2)
    by_cases hmem : Ev (eucl (N⁻¹ • z.2) ∈ Icc b B)
    · have hcmp := compare hb hmem d
      have cg : ShiftJet sharp g (t, 0) :=
        .prodMk (.prodMk (.fst .id) (.add .const (.fst (.snd .id))))
          (.add .const (.csmul (.snd (.snd .id)) hcmp.1))
      have v := cg.post (h.macroParam.jet _)
      exact v.mono hcmp.2
    · refine AllJetAt.zero.congr ?_
      filter_upwards [ev_not.mpr hmem] with _ hmem'
      have cg : Continuous (fun y => eucl (g y).2) :=
        ceu.comp (continuous_const.add (continuous_snd.snd.const_smul (N⁻¹ * brk z.2)))
      have hx : eucl (g (t, 0)).2 ∈ (Icc b B)ᶜ := by simpa [g] using hmem'
      filter_upwards [cg.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem hx)]
        with y hy
      exact by_contradiction fun hn => hy (hs y.1 ((g y).1.2, (g y).2) hn)

end Profile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

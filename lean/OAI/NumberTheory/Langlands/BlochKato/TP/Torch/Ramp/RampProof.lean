module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Raft.Shock
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Tell
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Ramp theorem via literal transfer
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Filter _root_.MeasureTheory

variable {μ : Type} [Finite μ] {d : Pin} {a : μ → ℝ} {r δ : ℝ}

namespace Raft

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] [SceneAPI]
variable {u : Ultrafilter ℕ} {F : GField} {c w : ℝ} {C : Cartridge μ L}

variable {R : Raft a d r δ}
variable (hu : (u : Filter ℕ) ≤ atTop) (H : C.TellsFor u F w a c)
  (hr : R.ramp.Over F) (hd : d.Through F)
include hu H hr

theorem eval_low {ε} (he : δ ≤ ε) : Score.constant (-ε) ≤ C.eval R.ramp := by
  intro t
  apply H.ge_le hu (sky_through _ _) (sky_width w) (d:=.const _) trivial hr
  rw [Dial.lit_const]
  split
  · exact R.literal_low (by linarith)
  exact bot_le

include hd

theorem eval_le : C.eval R.ramp ≤ C.pin d := by
  intro t
  apply H.ge_le hu (sky_through _ _) (sky_width w) hr (e:=.pin d) hd
  rw [Dial.lit_pin R.dpos]
  exact R.literal_le hu

variable (hy : ∀ j, R.y j ∈ F.subfield) (hc : 0 ≤ c)
include hy hc

private theorem eval_rate {t : ℝ} (ht : -δ ≤ t) (ht' : t ≤ r-δ) :
    c * (breadth 0 a * max (w - (t+δ+δ)*Pin.width d - δ) 0)
      ≤ rk ((C.eval R.ramp).ge t) := by
  rw [H.ge_rate hu (sky_through _ _) (sky_width w) hr]
  have h := rate_mono F (Dial.legal_lit hu).fits
    (R.literal_cover (p:=sky w) hu hy ht ht')
  rw [rate_deck hu, map_sub,map_sub,sky_width,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Pin.width_H,mul_one] at h
  · exact mul_le_mul_of_nonneg_left h hc
  · exact ((sky_through ..).sub (hd.smul _)).sub ((Pin.through_base ..).smul _)

open Set

private theorem eval_dist (hw : w ≤ (r-δ)*Pin.width d) (t : ℝ) :
    rdist ((C.eval R.ramp).ge t) ((C.pin d).ge t) ≤
      (Icc (-δ) (r-δ)).indicator (fun _ => c * (breadth 0 a * (δ*(2*Pin.width d + 1)))) t := by
  have le := eval_le hu H hr hd t
  by_cases lo : t < -δ
  · have ht := eval_low hu H hr le_rfl t
    rw [Score.ge_constant, ite_eq_left lo.le] at ht
    rw [(le.antisymm (le_top.trans ht)),rdist_self,indicator_of_notMem (fun h => lo.not_ge h.1)]
  rw [rdist_of_le le, show C.pin d = C.eval (.pin d) by rfl, H (d:=.pin d) hd,
    Dial.pile_pin hu R.dpos]
  have dp := (Pin.width_pos R.dpos).le
  rcases le_or_gt t (r-δ) with ht|ht
  · rw [indicator_of_mem (show t ∈ Icc (-δ) (r-δ) from ⟨not_lt.mp lo,ht⟩)]
    refine (sub_le_sub_left (eval_rate hu H hr hd hy hc (not_lt.mp lo) ht) _).trans ?_
    rw [← mul_sub,← mul_sub]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (breadth_nonneg ..)) hc
    rw [sub_le_iff_le_add,max_le_iff]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (le_max_left t 0) dp,
        le_max_left (w - (t+δ+δ)*Pin.width d - δ) 0]
    · have pos := R.pos
      exact add_nonneg (by positivity) (le_max_right ..)
  · have high := hw.trans (mul_le_mul_of_nonneg_right (ht.le.trans (le_max_left t 0)) dp)
    rw [indicator_of_notMem (fun h => ht.not_ge h.2),max_eq_right (sub_nonpos.mpr high),
      mul_zero,mul_zero]
    exact sub_nonpos.mpr (rk_nonneg _)

theorem eval_d1 (hw : w ≤ (r-δ)*Pin.width d) :
    (C.eval R.ramp).d1 (C.pin d) ≤ r * (c * (breadth 0 a * (δ*(2*Pin.width d + 1)))) := by
  rw [Score.d1_eq_integral]
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => rdist_nonneg ..)
    ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top))
    (Eventually.of_forall (eval_dist hu H hr hd hy hc hw))).trans ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith [R.pos,R.lt]), sub_neg_eq_add, sub_add_cancel]

end Raft

/-- Close pin recovery, assuming literal rate transfer ingredients. -/
public theorem RampAPI.of_scene [SceneAPI] : RampAPI where
  exists_ramp a ha har d hd W ε he := by
    have dp := Pin.width_pos hd
    obtain ⟨r,hr⟩ := exists_gt (max 1 (W / Pin.width d + 1))
    obtain ⟨hr1,hr2⟩ := max_lt_iff.mp hr
    have rp := zero_lt_one.trans hr1
    have bn := breadth_nonneg 0 a
    let mult := r * breadth 0 a * (2*Pin.width d + 1)
    have mp : 0 < mult + 1 := by unfold mult; positivity
    obtain ⟨δ,hδ,small⟩ := exists_between
      (lt_min zero_lt_one (lt_min he (div_pos he mp)))
    obtain ⟨s1,s2,s3⟩ : δ < 1 ∧ δ < ε ∧ δ < ε/(mult+1) := by simpa using small
    obtain ⟨R⟩ := raft ha har hd hδ (s1.trans hr1)
    refine ⟨R.ramp,R.bare,?_⟩
    filter_upwards [d.eventually_galois,R.ramp.eventually_over,
      eventually_all.mpr (fun j => over_eventually (R.y j))] with F hd hr hy
    refine ⟨hd, hr, ?_⟩
    intro L _ _ _ u hu w c hc C H
    refine ⟨Raft.eval_low hu H hr s2.le,Raft.eval_le hu H hr hd,fun hw => ?_⟩
    refine (Raft.eval_d1 hu H hr hd hy hc
      (hw.trans ((div_le_iff₀ dp).mp (by linarith)))).trans ?_
    have h : δ * mult ≤ ε := by linarith [(lt_div_iff₀ mp).mp s3]
    exact le_trans (le_of_eq (by unfold mult; ring)) (mul_le_mul_of_nonneg_right h hc)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

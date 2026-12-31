module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPower
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionEvalGauges
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra

/-!
# Profile and symbol estimates for the power spectrum
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro Reduction SmoothBranching.Stat SmoothBranching.Stat.Rf SmoothBranching.Ultra Set

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y) (σ : Bool)

lemma price_ne_freq {t} {z : PS 3} (hp : a.price σ t z ≠ 0) : z.2 ≠ 0 := by
  obtain ⟨_, _, hb, hs⟩ := a.band_price
  exact norm_pos_iff.mp (hb.trans_le (hs _ _ _ hp).1)

lemma price_nonneg {t} (ht : t ∈ Icc (0 : ℝ) 1) (z : PS 3) :
    0 ≤ a.price σ t z := by
  by_cases hp : a.price σ t z = 0
  · exact hp.ge
  have hz := a.price_ne_freq σ hp
  have hf := a.nonneg (z := tx t z.1) ht
  cases σ
  · refine div_nonneg (mul_nonneg ?_ (hf _)) ?_
    · simp only [phaseSign, Bool.false_eq_true, ↓reduceIte, neg_neg]
      positivity
    · exact mul_nonneg (a.e_pos _).le (Stat.Rf.F.raised_false_pos (a.adapt _).toTimeFrame hz).le
  · refine div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (hf _)) ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (by simp [phaseSign]) (by positivity)
    · exact mul_nonpos_of_nonneg_of_nonpos (a.e_pos _).le
        (Stat.Rf.F.raised_true_neg (a.adapt _).toTimeFrame hz).le

private lemma of_price {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → PS 3 → E)
    (hsupp : ∀ t z, g t z ≠ 0 → a.price σ t z ≠ 0)
    (cd : ∀ t (z : PS 3), z.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry g) (t,z))
    (per : ∀ t ξ, TPer (fun x => g t (x,ξ)))
    (tail : ∀ t, 2 < |t| → ∀ z, g t z = g 3 z) :
    Profile g := by
  obtain ⟨b, B, hb, h⟩ := a.band_price
  have hs t z (hz : g t z ≠ 0) := h _ _ _ (hsupp _ _ hz)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, per, ⟨2, fun _ _ ht hu =>
    funext fun z => (tail _ ht z).trans (tail _ hu z).symm⟩, b, B, hb, hs⟩
  rintro ⟨t,z⟩
  by_cases hz : z.2 = 0
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    have hlt : ‖z.2‖ < b := by simpa [hz]
    exact (continuousAt_snd.snd.norm.eventually (gt_mem_nhds hlt)).mono fun y hy =>
      by_contradiction fun hn => (hs _ _ hn).1.not_gt hy
  exact cd _ _ hz

lemma price_tail {t} (ht : 2 < |t|) (z) : a.price σ t z = a.price σ 3 z := by
  simp only [price, flux, a.f_tail ht, a.e_tail ht]

lemma price_profile : Profile (a.price σ) := by
  refine of_price a σ _ (fun _ _ => id) ?_ ?_ (fun _ => a.price_tail σ)
  · intro t z hz
    have e : a.price σ = a.ticket 1 σ := by funext; simp [price, ticket]
    rw [e]
    exact a.ticket_cd σ t 1 hz
  · intro t ξ x k
    simp only [price, flux, a.f_per t x k, a.e_per t x k]

section

variable {J : Type} (T : Bool → ℝ → MSym 3 (Idx Pol) J)

lemma price_ne {t z} (h : a.shade T σ t z ≠ 0) : a.price σ t z ≠ 0 :=
  fun hn => h (by rw [shade, hn, zero_smul])

lemma shade_profile [Fintype J]
    (cd : ∀ t (z : PS 3), z.2 ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry (T σ)) (t,z))
    (per : ∀ t ξ, TPer fun x => T σ t (x, ξ))
    (tail : ∀ t, 2 < |t| → ∀ z, T σ t z = T σ 3 z) :
    Profile (a.shade T σ) := by
  refine of_price a σ _ (fun _ _ => a.price_ne σ T) ?_ ?_ ?_
  · intro t z hz
    have hl := cd t z hz
    refine (a.price_profile σ).cd.contDiffAt.smul ?_
    simp only [← mmB_apply, ← adjL_apply]
    exact (hl.continuousLinearMap_comp mmB).clm_apply (hl.continuousLinearMap_comp adjL)
  · intro t ξ x k
    simp only [shade, (a.price_profile σ).per t ξ x k, per t ξ x k]
  · intro t ht z
    simp only [shade, a.price_tail σ ht, tail t ht]

variable [Freq]
local notation "N" => Freq.N

lemma price_ann :
    ∃ b B : ℝ, 0 < b ∧ Ev (∀ σ t (z : PS 3), a.price σ t (z.1, N⁻¹ • z.2) ≠ 0 →
      eucl z.2 ∈ Icc (b*N) (B*N)) := by
  obtain ⟨b, B, hb, hs⟩ := (a.price_profile true).band_eucl
  have h σ t z (hn : a.price σ t z ≠ 0) : eucl z.2 ∈ Icc b B := by
    cases σ
    · rw [← a.price_reverse] at hn
      simpa only [eucl_neg] using hs _ _ hn
    · exact hs _ _ hn
  refine ⟨b, B, hb, ?_⟩
  filter_upwards [Freq.huge.pos] with _ hN σ t z hn
  rw [mul_comm b, mul_comm B]
  have w := h _ _ _ hn
  simp only [eucl_smul, abs_of_pos (inv_pos.mpr hN)] at w
  exact ⟨(le_inv_mul_iff₀ hN).mp w.1, (inv_mul_le_iff₀ hN).mp w.2⟩

lemma scaledPower_band :
    ∃ b B : ℝ, 0 < b ∧ Ev (∀ σ t z, a.scaledPower T N σ t z ≠ 0 →
      eucl z.2 ∈ Icc (b*N) (B*N)) :=
  let ⟨_, _, hb, h⟩ := a.price_ann
  ⟨_, _, hb, h.mono fun g σ t z hn => g σ t z (a.price_ne σ T hn)⟩

end

lemma state_profile [PrimitivesAPI] : Profile (a.shade a.lift σ) :=
  a.shade_profile σ _ (fun t _ => a.lift_cd σ t) (a.eval_per _) (fun _ => a.eval_tail _)

lemma lift_listen [PrimitivesAPI] (t) {z : PS 3} (hz : z.2 ≠ 0) :
    (a.lift σ t z * a.listen σ t z) * a.lift σ t z = a.lift σ t z := by
  refine enc_ext fun v => ?_
  unfold lift listen eval
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sing_enc,
    (a.gauge t hz).listen_song, sing_enc, (a.gauge t hz).song_tt]

lemma q_project [PrimitivesAPI] {N : ℝ} (hN : 0 < N) (t) {z : PS 3} (hz : z.2 ≠ 0) :
    (a.lift σ t z * a.listen σ t z) * a.q N σ t z *
      (a.lift σ t z * a.listen σ t z)ᴴ = a.q N σ t z := by
  rw [a.q_ticket σ t hN hz, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc
    (_ * a.listen σ t z) _ (_ᴴ), a.lift_listen σ t hz, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul, a.lift_listen σ t hz]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

module

public import OAI.Analysis.AsymptoticField.ConormalBounds.Extras
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Shade
public import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix

/-!
# Inverse square roots on analytic discs and in filters

If the inverse square root passes the test at baseline, this
propagates to any uniformly-close unit input that passes the test.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField

variable [Scale]

/-- Analytic along nonnegative discs of constant norm. -/
lemma invcsqrt_bdisc_of_norm {r : ℝ} (hr : 0 < r) {p : 𝓡 → 𝓡} (hp : Disc p)
    (hn : ∀ z, ‖z‖ < 1 → 0 ≤ p z ∧ ‖p z‖ = r) :
    BDisc (fun z => (csqrt (p z))⁻¹) (Real.sqrt r)⁻¹ := by
  have hz : ‖(0 : 𝓡)‖ < 1 := by simp
  have h z (hz : ‖z‖ < 1) : ‖csqrt (p z)‖ = Real.sqrt r := by
    rw [norm_csqrt (hn z hz).1, (hn z hz).2]
  have pos : 0 < p 0 :=
    (hn _ hz).1.lt_of_ne (Ne.symm (norm_pos_iff.mp (by rw [(hn _ hz).2]; exact hr)))
  have d := Disc.csqrt hp pos (fun z hz' => by rw [(hn z hz').2, (hn _ hz).2])
  exact (d.inv_of_norm_le (fun z hz' => by rw [h z hz', h _ hz])).bdisc
    (fun z hz' => by rw [norm_inv, h z hz'])

lemma invcsqrt_bdisc {p : 𝓡 → 𝓡} (hp : Disc p)
    (hn : ∀ z, ‖z‖ < 1 → 0 ≤ p z ∧ ‖p z‖ = 1) :
    BDisc (fun z => (csqrt (p z))⁻¹) 1 := by
  simpa only [Real.sqrt_one, inv_one] using invcsqrt_bdisc_of_norm zero_lt_one hp hn

private lemma near_unit {a b : 𝓡} (ha : 0 ≤ a ∧ ‖a‖ = 1) (h : ‖a - b‖ < 1) :
    0 < b ∧ ‖b‖ = 1 := by
  refine ⟨?_, um_eq ha.2 (um_symm_lt h)⟩
  rw [← ha.2] at h
  exact lt_of_not_ge fun hb => h.not_ge (norm_mono ha.1 (by simpa using sub_le_sub_left hb a))

lemma invcsqrt_near_disc : BDisc (fun z => (csqrt (1 + z))⁻¹) 1 :=
  invcsqrt_bdisc ((Disc.const 1).add Disc.id) (fun z hz => by
    have hb := near_unit (b := 1 + z) ⟨zero_le_one, norm_one⟩ (by simpa)
    exact ⟨hb.1.le, hb.2⟩)

lemma invcsqrt_change {a b : 𝓡} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b = 0 → a = 0) :
    (csqrt a)⁻¹ = (csqrt b)⁻¹ * (csqrt (1 + (a / b - 1)))⁻¹ := by
  rcases eq_or_ne b 0 with rfl | ne
  · simp [h rfl]
  rw [← mul_inv, add_sub_cancel]
  congr 1
  rw [← sq_eq_sq₀ (csqrt_nonneg _) (mul_nonneg (csqrt_nonneg _) (csqrt_nonneg _)),
    mul_pow, sq_csqrt (div_nonneg ha hb), sq_csqrt hb, sq_csqrt ha, mul_div_cancel₀ _ ne]

namespace Shade

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable (S : Shade I)

/-- Gain the filter test via relative closeness to `b`.

Use the analytic germ at `1`
on the small shaded offset `a/b - 1`. -/
lemma relative_invcsqrt {a b : I → 𝓡} (ha : S.fit a 0)
    (hb : S.fit (fun i => (csqrt (b i))⁻¹) 0)
    (an : ∀ i, 0 ≤ a i) (bp : ∀ i, 0 < b i)
    {r : ℝ} (hr : r < 1) (near : ∀ i, ‖a i - b i‖ ≤ r * ‖b i‖) :
    S.fit (fun i => (csqrt (a i))⁻¹) 0 := by
  let z i := a i / b i - 1
  have hz : S.fit z 0 := S.sub
    (S.congr (S.mul0 ha (S.pow0 hb 2)) (fun i => by
      rw [inv_pow, sq_csqrt (bp i).le, div_eq_mul_inv])) (S.const 1)
  have small i : ‖z i‖ ≤ r := by
    rw [show z i = _ from div_sub_one (bp i).ne', norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (bp i).ne')).mpr (near i)
  exact S.congr (S.mul0 hb (S.compose invcsqrt_near_disc hz hr small)) fun i =>
    (invcsqrt_change (an i) (bp i).le (by simp [(bp i).ne'])).symm

lemma invcsqrt {a b : I → 𝓡} (ha : S.fit a 0)
    (hb : S.fit (fun i => (csqrt (b i))⁻¹) 0)
    (unit : ∀ i, 0 ≤ a i ∧ ‖a i‖ = 1)
    {r : ℝ} (hr : r < 1) (near : ∀ i, ‖a i - b i‖ ≤ r) :
    S.fit (fun i => (csqrt (a i))⁻¹) 0 := by
  have u i := near_unit (unit i) ((near i).trans_lt hr)
  exact S.relative_invcsqrt ha hb (fun i => (unit i).1) (fun i => (u i).1)
    hr (fun i => by rw [(u i).2, mul_one]; exact near i)

end Shade

open scoped Matrix

/-- Specialize to softened radial kernels. -/
theorem rad_bdisc {d : 𝓡 → 𝓡} {f : 𝓡 → AsymptoticVector3} {r : ℝ} (hr : 0 < r) (disc : Disc f)
    (hd : Disc d) (norm : ∀ z, ‖z‖ < 1 → max ‖f z‖ ‖d z‖ = r) :
    BDisc (fun z => MovingDomain.Plummer.rad (d z) (f z)) r⁻¹ := by
  rw [← Real.sqrt_sq hr.le]
  refine invcsqrt_bdisc_of_norm (sq_pos_of_pos hr)
    ((disc.dot disc).add (hd.pow _)) fun z hz => ?_
  exact ⟨add_nonneg (asymptoticVector_dot_self_nonneg _) (sq_nonneg _),
    by rw [MovingDomain.Plummer.quad_norm, norm z hz]⟩

theorem rad_disc {d : 𝓡} {f : 𝓡 → AsymptoticVector3} {r : ℝ} (hr : 0 < r) (disc : Disc f)
    (norm : ∀ z, ‖z‖ < 1 → max ‖f z‖ ‖d‖ = r) :
    BDisc (fun z => MovingDomain.Plummer.rad d (f z)) r⁻¹ :=
  rad_bdisc hr disc (.const _) norm

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Unit directions

Calculus for the stress direction `dir`, normalization by Euclidean length.
This is always bounded by one and regular away from zero. On analytic
discs a length criterion suffices to normalize analytically. See also
`NearlyInternalOn.inv_smul_masked` below for near-internality *through* the potential
singularity when normalization is only used on vectors of definite length.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace Stress

open scoped FastCol

variable [Scale]

namespace Raw

theorem norm_dir_le_one (v : AsymptoticVector3) : ‖dir v‖ ≤ 1 := by
  change ‖(clen v)⁻¹ • v‖ ≤ 1
  rw [norm_smul, norm_inv, norm_clen]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

theorem reg_dir {v : AsymptoticVector3} (hv : v ≠ 0) : RegularAt dir v :=
  ((regularAt_clen hv).inv (clen_pos.mpr hv).ne').smul .id

theorem dir_smul {k : 𝓡} (hk : 0 < k) (v : AsymptoticVector3) : dir (k • v) = dir v := by
  change (clen (k • v))⁻¹ • (k • v) = _
  rw [clen_smul, abs_of_pos hk, mul_inv_rev, mul_smul, inv_smul_smul₀ hk.ne']
  rfl

theorem dir_sign_act (g : O2) (v : AsymptoticVector3) :
    dir (g.sign • g.act v) = g.sign • g.act (dir v) := by
  rw [dir, dir, smul_dotProduct, dotProduct_smul, O2.sign_smul_sign,
    O2.dotProduct_act, map_smul, smul_comm]

/-- Normalize through an analytic disc. If the norm stays no larger than
at the center, power series bounds keep the entire disc in the ball of
regularity (with quantitative jet bounds) around that center value. -/
theorem dir_disc {u : 𝓡 → AsymptoticVector3} (hu : Disc u) (hne : u 0 ≠ 0)
    (hn : ∀ z, ‖z‖ < 1 → ‖u z‖ ≤ ‖u 0‖) :
    Disc (fun z => dir (u z)) := by
  have he : ∀ x ∈ Metric.ball (u 0) ‖u 0‖, ‖x‖ = ‖u 0‖ :=
    fun _ hx => um_eq_of_near (mem_ball_iff_norm.mp hx)
  have hp := norm_pos_iff.mpr hne
  have s : ∀ x ∈ Metric.ball (u 0) ‖u 0‖, x ≠ 0 :=
    fun _ hx => norm_pos_iff.mp (hp.trans_eq (he _ hx).symm)
  have h : Disc (fun z => clen (u z)) := by
    refine hu.compose_cjet (A := ‖u 0‖) hp (fun z hz => um_sub (hn z hz) le_rfl)
      (regularOn_clen.mono fun _ hx => s _ hx) ?_
    exact fun x hx => (he x hx) ▸ cjet_clen (s x hx)
  exact (h.inv_of_norm_le (fun z hz => by simpa using hn z hz)).smul hu

end Raw

/-- Near-internal division by a scalar that stays positive and bounded
below (in sharp norm, strictly) on the support of the numerator. -/
theorem NearlyInternalOn.inv_smul_masked {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {S : Set X} {f : X → Y} {b : X → 𝓡} (hf : NearlyInternalOn f S) (hb : NearlyInternalOn b S)
    {c : 𝓡} (hc : 0 < c)
    (h : ∀ x ∈ S, f x ≠ 0 → 0 ≤ b x ∧ ‖c‖ < ‖b x‖) :
    NearlyInternalOn (fun x => (b x)⁻¹ • f x) S := by
  refine (((hb.max (NearlyInternalOn.const c)).inv (fun x _ =>
    (hc.trans_le (le_max_right (b x) c)).ne')).smul hf).congr fun x hx => ?_
  by_cases he : f x = 0
  · simp [he]
  · obtain ⟨h₁, h₂⟩ := h x hx he
    have u : c < b x := lt_of_not_ge fun hle => h₂.not_ge (norm_mono h₁ hle)
    simp only [max_eq_left u.le]

end Stress

end

end OAI.Analysis.AsymptoticField

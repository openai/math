module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FarStability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Vacuum locality in the far strip

`vac_iff` expresses the interior DN vacuum condition in local coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Vac

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

variable {b : Bool} {x z : V 4}
variable {k k' : ℕ} {h h' : V 4 → Mat 4 4}

theorem vac_mono (hv : StripVac k h x) (hk : k' ≤ k) : StripVac k' h x :=
  ⟨hv.cd.of_le (by exact_mod_cast hk), hv.dn, hv.vacuum⟩

theorem vac_congr (hv : StripVac k h x) (he : h' =ᶠ[𝓝 x] h) : StripVac k h' x where
  cd := hv.cd.congr_of_eventuallyEq he
  dn := by
    filter_upwards [he, hv.dn] with z e h
    exact e.symm ▸ h
  vacuum := by
    have ep : phys h' =ᶠ[𝓝 x] phys h := he.mono fun z e => by rw [phys, phys, e]
    filter_upwards [eventually_eventually_nhds.mpr ep, hv.vacuum] with z e h
    exact (Coord.ricci_congr e).trans h

theorem local_mono (hv : LocalVac k h z) (hk : k' ≤ k) : LocalVac k' h z :=
  ⟨hv.cd.of_le (by exact_mod_cast hk), hv.shape, hv.vacuum⟩

theorem local_phys (b : Bool) (h : V 4 → Mat 4 4) :
    physLoc (localMetric b h) = localMetric b (phys h) := by
  funext z
  simp only [physLoc, localMetric, Coord.pullback, phys, y_stereo, yLoc]
  simp [pull]

theorem vac_iff [CurvatureAPI] (hk : 2 ≤ k) (hz : 0 < z 0) :
    StripVac k h (stereo b z) ↔ LocalVac k (localMetric b h) z := by
  have hs : (∀ᶠ x in 𝓝 (stereo b z), DN (h x) x) ↔
      ∀ᶠ z' in 𝓝 z, Shape (localMetric b h z') (z' 0) := by
    simp_rw [← dn_iff_shape]
    rw [← map_stereo_nhds, eventually_map]
  have he (hc : ContDiffAt ℝ k h (stereo b z)) (hd : ∀ᶠ x in 𝓝 (stereo b z), DN (h x) x) :
      (∀ᶠ x in 𝓝 (stereo b z), Coord.ricci (phys h) x = 0) ↔
        ∀ᶠ z' in 𝓝 z, Coord.ricci (physLoc (localMetric b h)) z' = 0 := by
    have hy : 0 < y (stereo b z) := y_pos.mpr hz
    have hm : Coord.IsMetricAt 2 (phys h) (stereo b z) :=
      ⟨(((contDiffAt_y (sp_stereo_ne_zero b z)).inv hy.ne').pow 2).smul
          (hc.of_le (by exact_mod_cast hk)),
        hd.mono fun x hx => hx.isSymm.smul _,
        (hd.self_of_nhds.toLorentz.smul (pow_pos (inv_pos.mpr hy) 2)).det_ne⟩
    have ht := hm.eventually (by decide)
    rw [← map_stereo_nhds, eventually_map] at ht ⊢
    refine eventually_congr (ht.mono fun w hw => ?_)
    rw [local_phys, localMetric, hw.ricci_pullback
      (contDiff_stereo b).contDiffAt (det_stereo_ne b w)]
    have h0 : localMetric b 0 w = 0 := by simp [localMetric, Coord.pullback, pull]
    conv_rhs => rw [← h0]
    exact (localMetric_eq_iff (h' := 0)).symm
  constructor
  · exact fun v => ⟨cd_localMetric v.cd, hs.mp v.dn, (he v.cd v.dn).mp v.vacuum⟩
  · intro v
    have hc := cd_localMetric_iff.mp v.cd
    have hd := hs.mpr v.shape
    exact ⟨hc, hd, (he hc hd).mpr v.vacuum⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Vac

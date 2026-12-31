module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase

/-!
# Two charts on the cylinder

Change between geodesic polar (Cartesian components, spatial norm χ)
and stereographic (spatial disk) coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff
local notation "π" => Real.pi

namespace ESU

lemma cos_chi (p : ESU) : Real.cos (chi p) = z p := S3.cos_chi _

lemma z_exp (p : V 4) : z (exp p) = Real.cos (rad (sp p)) := rfl

lemma mem_stereo_chi {p : ESU} : p ∈ stereo.source ↔ chi p < π := by
  have : -1 ≤ z p := by rw [← cos_chi]; exact Real.neg_one_le_cos _
  rw [mem_stereo]
  change _ ↔ Real.arccos (z p) < π
  rw [Real.arccos_lt_pi, lt_iff_le_and_ne, and_iff_right this, Ne, Ne,
    add_eq_zero_iff_neg_eq]

lemma z_stereo_symm (p : V 4) : z (stereo.symm p) = defZ p := by
  rw [stereo_symm]
  have h := sph.denom_param true (sp p)
  rw [defZ, ← h]
  change _ = 1 + 1 * _ - 1
  rw [one_mul, add_sub_cancel_left]
  rfl

lemma defZ_stereo {p : ESU} (hp : p ∈ stereo.source) :
    defZ (stereo p) = z p := by
  rw [← z_stereo_symm, stereo.left_inv hp]

end ESU

def polarToDisk : OpenPartialHomeomorph (V 4) (V 4) :=
  ESU.logChart.symm.trans ESU.stereo

lemma polarToDisk_apply (p : V 4) : polarToDisk p = ESU.stereo (ESU.exp p) := rfl

lemma polarToDisk_symm_apply (p : V 4) : polarToDisk.symm p = ESU.log (ESU.stereo.symm p) := rfl

lemma mem_polarToDisk {p : V 4} : p ∈ polarToDisk.source ↔ rad (sp p) < π :=
  ⟨fun h => h.1, fun h => ⟨h,
    ESU.mem_stereo_chi.mpr (ESU.logChart.map_target (x := p) h)⟩⟩

lemma mem_polarToDisk_target (p : V 4) : p ∈ polarToDisk.target := by
  have h : p ∈ ESU.stereo.target := by rw [ESU.stereo_target]; trivial
  exact ⟨h, ESU.mem_stereo_chi.mp (ESU.stereo.map_target h)⟩

lemma polarToDisk_target : polarToDisk.target = univ :=
  eq_univ_of_forall mem_polarToDisk_target

lemma polarToDisk_time (p : V 4) : polarToDisk p 0 = p 0 := by
  rw [polarToDisk_apply, ESU.stereo_apply]
  rfl

lemma polarToDisk_symm_time (p : V 4) : polarToDisk.symm p 0 = p 0 := by
  rw [polarToDisk_symm_apply, ESU.stereo_symm]
  rfl

variable {p : V 4} {k : ℕ∞ω}

lemma contDiffAt_polarToDisk (hp : p ∈ polarToDisk.source) :
    ContDiffAt ℝ k polarToDisk p :=
  have h : ESU.exp p ∈ ESU.stereo.source := hp.2
  cdAt_flat_iff.mp ((ESU.isChart_stereo.cdAt h).comp (M := flat 4) p (ESU.cd_exp _))

lemma contDiff_polarToDisk_symm : ContDiff ℝ k polarToDisk.symm :=
  contDiff_iff_contDiffAt.mpr fun p => by
    have h : ESU.chi (ESU.stereo.symm p) < π := (mem_polarToDisk_target p).2
    exact cdAt_flat_iff.mp ((ESU.cdAt_log h).comp p (ESU.cd_stereo_symm _))

lemma defZ_polarToDisk (hp : p ∈ polarToDisk.source) :
    defZ (polarToDisk p) = Real.cos (rad (sp p)) := by
  have h : ESU.exp p ∈ ESU.stereo.source := hp.2
  rw [polarToDisk_apply, ESU.defZ_stereo h, ESU.z_exp]

lemma rad_polarToDisk_symm (p : V 4) :
    rad (sp (polarToDisk.symm p)) = Real.arccos (defZ p) := by
  rw [polarToDisk_symm_apply, ← ESU.z_stereo_symm]
  exact ESU.rad_log (p := ESU.stereo.symm p) (mem_polarToDisk_target p).2

lemma polarToDisk_symm_tube (p : V 4) :
    rad (sp (polarToDisk.symm p)) ≤ π / 2 ↔ p ∈ tube := by
  have h : 0 < 1 + sp p ⬝ᵥ sp p := by rw [← rad_sq]; positivity
  rw [rad_polarToDisk_symm, Real.arccos_le_pi_div_two, defZ, sub_nonneg,
    sph.factor, le_div_iff₀ h, one_mul, ← one_add_one_eq_two, add_le_add_iff_left]
  rfl

lemma polarToDisk_tube (hp : p ∈ polarToDisk.source) :
    polarToDisk p ∈ tube ↔ rad (sp p) ≤ π / 2 := by
  rw [← polarToDisk_symm_tube, polarToDisk.left_inv hp]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

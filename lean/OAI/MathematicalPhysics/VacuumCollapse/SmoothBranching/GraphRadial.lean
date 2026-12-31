module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Spherical radial fronts

Elementary polar bookkeeping used for the null graph in the expanding
chamber, including during gate-based repairs. In Cartesian coordinates
`(t, x)`, a spherical front is given by its positive radius
`h.r (t, θ)`, extended near the unit sphere for taking derivatives.
Its `gap` is the radial excess above the front (post side is positive).
`angle` normalizes direction with an arbitrary choice at zero; thus
the gap has the correct sign at the origin but need not be continuous
there. In outflow barriers we only need smoothness at gap zeros.

This interface file includes the elementary radial geometry, but no
path results; see also the barrier file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

variable {x : V 3} {k : ℕ∞ω}

/-- Direction, sending zero to an arbitrary direction. -/
def angle (x : V 3) : V 3 := if rad x = 0 then Pi.single 0 1 else dir x

lemma angle_eq_dir (hx : x ≠ 0) : angle x = dir x :=
  ite_eq_right (rad_eq_zero.not.mpr hx)

lemma angle_eq (hx : rad x = 1) : angle x = x :=
  (angle_eq_dir (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))).trans (dir_eq hx)

@[simp] lemma rad_angle (x : V 3) : rad (angle x) = 1 := by
  by_cases hx : x = 0
  · rw [angle, ite_eq_left (rad_eq_zero.mpr hx), rad_eq_one]
    simp
  rw [angle_eq_dir hx, rad_dir hx]

@[simp] lemma angle_angle (x : V 3) : angle (angle x) = angle x :=
  angle_eq (rad_angle x)

@[simp] lemma rad_smul_angle (x : V 3) : rad x • angle x = x := by
  by_cases hx : x = 0
  · simp only [hx, rad_zero, zero_smul]
  rw [angle_eq_dir hx, rad_smul_dir]

lemma angle_smul {r : ℝ} (hr : 0 < r) (x : V 3) : angle (r • x) = angle x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  rw [angle_eq_dir (smul_ne_zero hr.ne' hx), angle_eq_dir hx, dir_smul hr]

lemma angle_eq_dir_eventually (hx : x ≠ 0) : angle =ᶠ[𝓝 x] dir :=
  (eventually_ne_nhds hx).mono fun _ hy => angle_eq_dir hy

lemma contDiffAt_angle (hx : x ≠ 0) : ContDiffAt ℝ k angle x :=
  (contDiffAt_dir hx).congr_of_eventuallyEq (angle_eq_dir_eventually hx)

lemma fderiv_angle (hx : x ≠ 0) (v : V 3) :
    fderiv ℝ angle x v = (rad x)⁻¹ • (v - (angle x ⬝ᵥ v) • angle x) := by
  rw [(angle_eq_dir_eventually hx).fderiv_eq, angle_eq_dir hx, fderiv_dir hx]

/-- Raw radial function, extended near sphere. -/
structure RadGraph where
  r : ℝ × V 3 → ℝ

namespace RadGraph

variable (h : RadGraph)

/-- Point of graph at given time and unit direction. -/
def pt (y : ℝ × V 3) : V 4 := tx y.1 (h.r y • y.2)

/-- Time and direction. -/
def base (p : V 4) : ℝ × V 3 := (p 0, angle (sp p))

/-- Project radially to the graph. -/
def proj (p : V 4) : V 4 := h.pt (base p)

/-- Signed distance along radii (negative inside). -/
def gap (p : V 4) : ℝ := rad (sp p) - h.r (base p)

/-- Regularity of a positive graph. -/
structure Reg (k : ℕ∞ω) (I : Set ℝ) : Prop where
  pos {t : ℝ} {x : V 3} : t ∈ I → rad x = 1 → 0 < h.r (t, x)
  cd {t : ℝ} {x : V 3} : t ∈ I → rad x = 1 → ContDiffAt ℝ k h.r (t, x)

/-- No causal direction points strictly into the graph's interior. -/
def Outflow (g : V 4 → Mat 4 4) (I : Set ℝ) : Prop :=
  ∀ ⦃p : V 4⦄, p 0 ∈ I → h.gap p = 0 → ∀ ⦃v : V 4⦄,
    (Cone.ofSlice (g p)).causal v → 0 ≤ fderiv ℝ h.gap p v

@[simp] lemma pt_zero (y : ℝ × V 3) : h.pt y 0 = y.1 := rfl

lemma sp_pt (y : ℝ × V 3) : sp (h.pt y) = h.r y • y.2 := sp_tx ..

@[simp] lemma proj_zero (p : V 4) : h.proj p 0 = p 0 := rfl

lemma gap_tx (t : ℝ) (x : V 3) :
    h.gap (tx t x) = rad x - h.r (t, angle x) := by
  simp only [gap, base, tx_zero, sp_tx]

lemma sp_sub_proj (p : V 4) :
    sp p - sp (h.proj p) = h.gap p • angle (sp p) := by
  rw [proj, sp_pt, gap, sub_smul, rad_smul_angle]
  rfl

lemma sub_proj (p : V 4) :
    p - h.proj p = h.gap p • tx 0 (angle (sp p)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Pi.sub_apply, proj_zero, sub_self, Pi.smul_apply, tx_zero, smul_zero]
  simp only [Pi.sub_apply, Pi.smul_apply, tx_succ]
  exact congrFun (h.sp_sub_proj p) j

lemma dist_proj_le (p : V 4) : dist p (h.proj p) ≤ |h.gap p| := by
  have hsp' : ‖sp p - sp (h.proj p)‖ ≤ |h.gap p| := by
    rw [sp_sub_proj]
    apply (norm_le_rad _).trans
    rw [rad_smul, rad_angle, mul_one]
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Pi.sub_apply, proj_zero, sub_self, norm_zero]
    exact abs_nonneg _
  exact (norm_le_pi_norm (sp p - sp (h.proj p)) j).trans hsp'

variable {h} {I J : Set ℝ} {t : ℝ} {p : V 4} {g : V 4 → Mat 4 4}

lemma proj_eq (hp : h.gap p = 0) : h.proj p = p :=
  (dist_le_zero.mp ((h.dist_proj_le p).trans_eq (by rw [hp, abs_zero]))).symm

lemma Outflow.mono (hout : h.Outflow g I) (hs : J ⊆ I) : h.Outflow g J :=
  fun _ hp => hout (hs hp)

lemma Outflow.transfer (hout : h.Outflow g I) {g' : V 4 → Mat 4 4}
    (hs : ∀ p : V 4, p 0 ∈ I → h.gap p = 0 → g' p = g p) :
    h.Outflow g' I := by
  intro p ht hp v hv
  rw [hs p ht hp] at hv
  exact hout ht hp hv

lemma cd_base (hp : sp p ≠ 0) : ContDiffAt ℝ k base p := by
  let u := (txCLE 3).symm
  exact u.contDiff.contDiffAt.fst.prodMk
    ((contDiffAt_angle hp).comp p u.contDiff.contDiffAt.snd)

namespace Reg

variable (hr : h.Reg k I)
include hr

lemma mono (hs : J ⊆ I) : h.Reg k J := ⟨fun ht => hr.pos (hs ht), fun ht => hr.cd (hs ht)⟩

lemma of_le {j : ℕ∞ω} (hle : j ≤ k) : h.Reg j I :=
  ⟨hr.pos, fun ht hx => (hr.cd ht hx).of_le hle⟩

lemma sp_ne (ht : p 0 ∈ I) (hp : h.gap p = 0) : sp p ≠ 0 :=
  rad_pos_iff.mp ((sub_eq_zero.mp hp).symm ▸ hr.pos ht (rad_angle _))

lemma rad_pt (ht : t ∈ I) (hx : rad x = 1) :
    rad (sp (h.pt (t, x))) = h.r (t, x) := by
  rw [sp_pt, rad_smul, abs_of_pos (hr.pos ht hx), hx, mul_one]

lemma angle_pt (ht : t ∈ I) (hx : rad x = 1) : angle (sp (h.pt (t, x))) = x := by
  rw [sp_pt, angle_smul (hr.pos ht hx), angle_eq hx]

lemma base_pt (ht : t ∈ I) (hx : rad x = 1) : base (h.pt (t, x)) = (t, x) :=
  Prod.ext rfl (hr.angle_pt ht hx)

lemma gap_pt (ht : t ∈ I) (hx : rad x = 1) : h.gap (h.pt (t, x)) = 0 := by
  rw [gap, hr.rad_pt ht hx, hr.base_pt ht hx, sub_self]

lemma gap_proj (ht : p 0 ∈ I) : h.gap (h.proj p) = 0 :=
  hr.gap_pt ht (rad_angle _)

lemma cd_pt (ht : t ∈ I) (hx : rad x = 1) : ContDiffAt ℝ k h.pt (t, x) :=
  (txCLE 3).contDiff.contDiffAt.comp _ <|
    contDiffAt_fst.prodMk ((hr.cd ht hx).smul contDiffAt_snd)

lemma cd_proj (ht : p 0 ∈ I) (hp : sp p ≠ 0) : ContDiffAt ℝ k h.proj p :=
  (hr.cd_pt ht (rad_angle _)).comp p (cd_base hp)

lemma cd_gap (ht : p 0 ∈ I) (hp : sp p ≠ 0) : ContDiffAt ℝ k h.gap p := by
  have hs : ContDiffAt ℝ k sp p := (txCLE 3).symm.contDiff.contDiffAt.snd
  exact ((contDiffAt_rad hp).comp p hs).sub
    ((hr.cd ht (rad_angle _)).comp p (cd_base hp))

lemma cd_gap_zero (ht : p 0 ∈ I) (hp : h.gap p = 0) : ContDiffAt ℝ k h.gap p :=
  hr.cd_gap ht (hr.sp_ne ht hp)

lemma compact_zero (hI : IsCompact I) :
    IsCompact {p : V 4 | p 0 ∈ I ∧ h.gap p = 0} := by
  have him : h.pt '' (I ×ˢ {x | rad x = 1}) = {p : V 4 | p 0 ∈ I ∧ h.gap p = 0} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨_, _⟩, ⟨ht, hx⟩, rfl⟩
      exact ⟨ht, hr.gap_pt ht hx⟩
    · rintro p ⟨ht, hp⟩
      exact ⟨base p, ⟨ht, rad_angle _⟩, proj_eq hp⟩
  rw [← him]
  exact (hI.prod (isCompact_rad_eq 1)).image_of_continuousOn
    (fun _ ha => (hr.cd_pt ha.1 ha.2).continuousAt.continuousWithinAt)

lemma eventually_neg_axis (ht : p 0 ∈ I) (hp : sp p = 0) :
    ∀ᶠ q in 𝓝 p, h.gap q < 0 := by
  have hall : ∀ᶠ q in 𝓝 p, ∀ x ∈ {x | rad x = 1}, rad (sp q) < h.r (q 0, x) := by
    apply (isCompact_rad_eq 1).eventually_forall_of_forall_eventually
    intro x hx
    have hf := (txCLE 3).symm.continuous.continuousAt.comp
      (continuousAt_fst (p := (p, x)))
    have hL : ContinuousAt (fun z => rad (sp z.1)) (p, x) :=
      continuous_rad.continuousAt.comp hf.snd
    have hR : ContinuousAt (fun z => h.r (z.1 0, z.2)) (p, x) :=
      (hr.cd ht hx).continuousAt.tendsto.comp (hf.fst.prodMk_nhds continuousAt_snd)
    refine hL.eventually_lt hR ?_
    change rad (sp p) < h.r _
    rw [hp, rad_zero]
    exact hr.pos ht hx
  exact hall.mono fun _ H => sub_neg.mpr (H _ (rad_angle _))

lemma eventually_neg (ht : p 0 ∈ I) (hp : h.gap p < 0) :
    ∀ᶠ q in 𝓝 p, h.gap q < 0 := by
  by_cases hs : sp p = 0
  · exact hr.eventually_neg_axis ht hs
  exact (hr.cd_gap ht hs).continuousAt.eventually (eventually_lt_nhds hp)

lemma eventually_pos (ht : p 0 ∈ I) (hp : 0 < h.gap p) :
    ∀ᶠ q in 𝓝 p, 0 < h.gap q :=
  have hs : sp p ≠ 0 := fun h0 => hp.asymm (hr.eventually_neg_axis ht h0).self_of_nhds
  (hr.cd_gap ht hs).continuousAt.eventually (eventually_gt_nhds hp)

end Reg

/-! Spatial transversality of the radial gap. Compute along the ray to
avoid a coordinate formula involving angular derivatives. -/

lemma fderiv_gap_ray (hp : sp p ≠ 0) (hd : DifferentiableAt ℝ h.gap p) :
    fderiv ℝ h.gap p (tx 0 (angle (sp p))) = 1 := by
  let t := p 0
  let θ := angle (sp p)
  let r := rad (sp p)
  let path (s : ℝ) := tx t (s • θ)
  have hr : 0 < r := rad_pos_iff.mpr hp
  have hθ : rad θ = 1 := rad_angle _
  have hpath : HasDerivAt path (tx 0 θ) r := by
    have hv : HasDerivAt (fun s : ℝ => s • θ) θ r := by
      simpa only [one_smul] using (hasDerivAt_id' r).smul_const θ
    have huv := (hasDerivAt_const r t).prodMk hv
    exact (txCLE 3).hasFDerivAt.comp_hasDerivAt r huv
  have hrp : path r = p := by
    change tx (p 0) (rad (sp p) • angle (sp p)) = _
    rw [rad_smul_angle, tx_sp]
  have he : HasDerivAt (h.gap ∘ path) 1 r := by
    refine HasDerivAt.congr_of_eventuallyEq ((hasDerivAt_id' r).sub_const (h.r (t, θ))) ?_
    filter_upwards [eventually_gt_nhds hr] with s hs
    change h.gap (tx t (s • θ)) = s - _
    rw [gap_tx, rad_smul, abs_of_pos hs, hθ, mul_one, angle_smul hs, angle_eq hθ]
  have hd' : HasFDerivAt h.gap (fderiv ℝ h.gap p) (path r) :=
    by rw [hrp]; exact hd.hasFDerivAt
  exact (hd'.comp_hasDerivAt r hpath).unique he

/-! At a graph point, the graph parametrization lifts projected
velocities back if the velocities are tangent. -/

lemma fderiv_pt_base (hp : sp p ≠ 0) (hz : h.gap p = 0)
    (hg : DifferentiableAt ℝ h.gap p)
    (hd : DifferentiableAt ℝ h.pt (base p))
    {v} (hv : fderiv ℝ h.gap p v = 0) :
    fderiv ℝ h.pt (base p) (fderiv ℝ base p v) = v := by
  have hb : DifferentiableAt ℝ base p := (cd_base hp).differentiableAt one_ne_zero
  let r : V 4 → V 4 := fun q => tx 0 (angle (sp q))
  have hr : DifferentiableAt ℝ r p :=
    (txCLE 3).differentiableAt.comp p ((differentiableAt_const _).prodMk hb.snd)
  have hfun : h.pt ∘ base = fun q => q - h.gap q • r q :=
    funext fun q => by
      change h.proj q = q - h.gap q • tx _ _
      rw [← sub_proj, sub_sub_cancel]
  have hL := hd.hasFDerivAt.comp p hb.hasFDerivAt
  rw [hfun] at hL
  have hR := (hasFDerivAt_id _).sub (hg.hasFDerivAt.smul hr.hasFDerivAt)
  have happ := DFunLike.congr_fun (hL.unique hR) v
  simpa [hv, hz] using happ

end RadGraph

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

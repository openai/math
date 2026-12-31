module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismCutAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision

/-!
# Disk gauge to ray gauge

Interop between disk compact representatives (including conformal
factors) and gauges on the double, for use with
`Ray.GaugeTheory.flow_gauge`. A disk coordinate change respecting
the wall has a canonical mirror extension `castDiffeo`. With third
order regularity on the double we get second order regularity of
pulled metrics, as needed on the ray side. In particular we allow
conformal factors obtained by dividing wall defining functions:
a removable singularity. Compare e.g. ADS for
wall cut alignment.

See also `YardPrism`, recording this regularity for the gauge used
in the long reversal.

Separately we give the boundary-term identity for an infinitesimal
gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter Matrix Ultra Ray DiskChart
open scoped Real _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

def castDiffeo (ψ : V 4 → V 4) (p : ESU) : ESU :=
  let q := ESU.stereo.symm (ψ (foldDisk p))
  if 0 ≤ ESU.z p then q else ESU.mirror q

def castFactor (a : V 4 → ℝ) : ESU → ℝ :=
  a ∘ foldDisk

/-- `a` is the whole factor, e.g. the **square** of the ratio. -/
def diskPull (ψ : V 4 → V 4) (a : V 4 → ℝ) (g : Rep) : Rep :=
  fun x => a x • pull (g (ψ x)) (jacmat ψ x)

structure SideMap (ψ : V 4 → V 4) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  wall (x : V 4) : defZ x = 0 → defZ (ψ x) = 0
  interior (x : V 4) : 0 < defZ x → 0 < defZ (ψ x)

structure EvenMap (ψ : V 4 → V 4) : Prop extends SideMap ψ where
  cd : Cd ESU ESU 3 (castDiffeo ψ)

structure EvenFactor (a : V 4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  pos (x : V 4) : 0 < a x
  cm : Cm ESU 2 (castFactor a)

class YardPrism [Request] [Design] [Scene] [Yard] : Prop where
  cd : Ev (Cd ESU ESU 3 (castDiffeo Yard.psi))

namespace Ray

/-- Velocity field of a family through identity. -/
def dx (ψ : ℝ → ESU → ESU) (p : ESU) : V 4 :=
  boxCo p (deriv (fun r => incl (ψ r p)) 0)

/-- First variation of the pullback. -/
def ds (g : Metric) (ψ : ℝ → ESU → ESU) (p : ESU) : Mat 4 4 :=
  deriv (fun r => pull (g (ψ r p)) (frameJac (ψ r) p)) 0

end Ray

class GaugeBridge : Prop where
  /-- Differentiating the metric by an infinitesimal gauge gives a
  pure boundary term in the optical test. -/
  infinitesimal {g : Ray.Metric} (hg : Good g)
    {ψ : ℝ → ESU → ESU} (t b : ℝ) {q : Ray.Point} (hq : q.2 ≠ 0) :
    let p := fun u => flow g .pos t u q
    let x := fun u => ((u,(p u).1) : ESU)
    CdAt (line ×ᵐ ESU) ESU 2 (Function.uncurry ψ) (0,x b) →
    ψ 0 =ᶠ[𝓝 (x b)] id →
    HasDerivAt (fun u => rootCov (g (x u)) .pos (p u).2 ⬝ᵥ dx ψ (x u))
      (readReal (g (x b)) .pos (p b).2 (ds g ψ (x b))) b
  rate_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ {ψ}, EvenMap ψ →
    (∀ x ∈ tube, jnorm 1 (ψ - id) x ≤ δ) →
    ∀ (g : Ray.Metric), Mild g δ → ∀ t {p : Ray.Point}, p.2 ≠ 0 →
      |gaugeRate g .pos (castDiffeo ψ) t p - 1| ≤ 0.01

variable {p : ESU} {x : V 4} {ψ φ : V 4 → V 4} {a : V 4 → ℝ} {g : Rep}

lemma defZ_foldDisk (p : ESU) :
    defZ (foldDisk p) = |ESU.z p| := by
  rw [foldDisk]
  split_ifs with h
  · rw [z_stereo (source h), abs_of_nonneg h]
  · have hn := not_le.mp h
    rw [z_stereo (source (by rw [ESU.z_mirror]; exact neg_nonneg.mpr hn.le)),
      ESU.z_mirror, abs_of_neg hn]

lemma cast_north (hp : 0 ≤ ESU.z p) :
    castDiffeo ψ p = ESU.stereo.symm (ψ (ESU.stereo p)) := by
  simp only [castDiffeo, foldDisk, ite_eq_left hp]

lemma cast_unstereo (hx : x ∈ tube) :
    castDiffeo ψ (ESU.stereo.symm x) = ESU.stereo.symm (ψ x) := by
  rw [cast_north (by rwa [z_unstereo, ← tube_iff]), ESU.stereo.right_inv (target x)]

lemma cast_id_apply (p : ESU) : castDiffeo id p = p := by
  unfold castDiffeo
  simp only [id_eq, foldDisk]
  split_ifs with h
  · rw [ESU.stereo.left_inv (source h)]
  · have hn : 0 ≤ ESU.z (ESU.mirror p) := by
      rw [ESU.z_mirror]; exact neg_nonneg.mpr (le_of_not_ge h)
    rw [ESU.stereo.left_inv (source hn), ESU.mirror_mirror]

lemma cast_id : castDiffeo id = id := funext cast_id_apply

lemma cast_congr (he : ψ (foldDisk p) = φ (foldDisk p)) :
    castDiffeo ψ p = castDiffeo φ p := by simp only [castDiffeo, he]

namespace SideMap

lemma id_map : SideMap id := ⟨contDiff_id, fun _ => id, fun _ => id⟩

lemma of_ratio (hc : ContDiff ℝ ∞ ψ) (ha : ∀ x ∈ tube, 0 < a x)
    (he : ∀ x ∈ tube, defZ x = a x * defZ (ψ x)) : SideMap ψ where
  smooth := hc
  wall x hx := by
    have hm := tube_iff.mpr hx.ge
    exact (mul_eq_zero.mp ((he x hm).symm.trans hx)).resolve_left (ha x hm).ne'
  interior x hx := by
    have hm := tube_iff.mpr hx.le
    exact pos_of_mul_pos_right (hx.trans_eq (he x hm)) (ha x hm).le

variable (hp : SideMap ψ)
include hp

lemma comp (hq : SideMap φ) : SideMap (ψ ∘ φ) where
  smooth := hp.smooth.comp hq.smooth
  wall _ hx := hp.wall _ (hq.wall _ hx)
  interior _ hx := hp.interior _ (hq.interior _ hx)

lemma mem (hx : x ∈ tube) : ψ x ∈ tube := by
  apply tube_iff.mpr
  rcases (tube_iff.mp hx).eq_or_lt with h|h
  · exact (hp.wall _ h.symm).ge
  · exact (hp.interior _ h).le

lemma fold (p : ESU) : foldDisk (castDiffeo ψ p) = ψ (foldDisk p) := by
  simp only [castDiffeo]
  split_ifs
  · rw [foldDisk_unstereo (hp.mem (foldDisk_mem p))]
  · rw [foldDisk_mirror, foldDisk_unstereo (hp.mem (foldDisk_mem p))]

lemma cast_wall (hz : ESU.z p = 0) : ESU.z (castDiffeo ψ p) = 0 := by
  simp only [castDiffeo, ite_eq_left hz.ge]
  rw [z_unstereo]
  exact hp.wall _ (by rw [defZ_foldDisk, hz, abs_zero])

lemma cast_mirror (p : ESU) :
    castDiffeo ψ (ESU.mirror p) = ESU.mirror (castDiffeo ψ p) := by
  rcases eq_or_ne (ESU.z p) 0 with h|h
  · rw [ESU.mirror_eq_self_iff.mpr h, ESU.mirror_eq_self_iff.mpr (hp.cast_wall h)]
  · simp only [castDiffeo, foldDisk_mirror, ESU.z_mirror]
    rcases lt_or_gt_of_ne h with h|h
    · rw [ite_eq_left (neg_nonneg.mpr h.le), ite_eq_right h.not_ge, ESU.mirror_mirror]
    · rw [ite_eq_right (neg_neg_of_pos h).not_ge, ite_eq_left h.le]

lemma cast_side : 0 ≤ ESU.z (castDiffeo ψ p) ↔ 0 ≤ ESU.z p := by
  by_cases h : 0 ≤ ESU.z p
  · rw [cast_north h, z_unstereo, ← tube_iff]
    exact iff_of_true (hp.mem (stereo_mem h)) h
  simp only [castDiffeo, ite_eq_right h, ESU.z_mirror]
  rw [z_unstereo]
  exact iff_of_false (neg_neg_of_pos (hp.interior _ (by
    rw [defZ_foldDisk]; exact abs_pos.mpr (not_le.mp h).ne))).not_ge h

lemma cast_comp (φ : V 4 → V 4) :
    castDiffeo (φ ∘ ψ) = castDiffeo φ ∘ castDiffeo ψ := by
  ext1 p
  rw [Function.comp_apply, castDiffeo, castDiffeo]
  simp only [hp.cast_side, hp.fold, Function.comp_apply]

lemma cast_leftInverse (h : Function.LeftInverse φ ψ) :
    Function.LeftInverse (castDiffeo φ) (castDiffeo ψ) := by
  intro p
  exact congrFun ((hp.cast_comp φ).symm.trans
    ((congrArg castDiffeo h.id).trans cast_id)) p

lemma cast_smooth (hz : ESU.z p ≠ 0) :
    CdAt ESU ESU ∞ (castDiffeo ψ) p := by
  have north (q) (hq : 0 < ESU.z q) : CdAt ESU ESU ∞ (castDiffeo ψ) q :=
    ((ESU.cd_stereo_symm _).comp q ((cdAt_flat_iff.mpr hp.smooth.contDiffAt).comp q
      (ESU.isChart_stereo.cdAt (source hq.le)))).congr_of_eventuallyEq <|
    ((ESU.cm_z (k := ∞) q).continuousAt.eventually (lt_mem_nhds hq)).mono
      fun _ (he : 0 < _) => cast_north he.le
  rcases hz.lt_or_gt with hz|hz
  · have hm : 0 < ESU.z (ESU.mirror p) := by rw [ESU.z_mirror]; exact neg_pos.mpr hz
    exact ((ESU.cd_mirror _).comp p ((north _ hm).comp p (ESU.cd_mirror _))
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ => by
        dsimp only [Function.comp_apply]; rw [hp.cast_mirror, ESU.mirror_mirror])
  · exact north p hz

lemma cast_continuous : Continuous (castDiffeo ψ) := by
  have hn : Continuous (fun p => ESU.stereo.symm (ψ (foldDisk p))) :=
    (ESU.cd_stereo_symm (k := ∞)).continuous.comp
      (hp.smooth.continuous.comp continuous_foldDisk)
  apply continuous_iff_continuousAt.mpr
  intro p
  exact continuousAt_ite (fun _ => hn.continuousAt)
    (fun _ => ((ESU.cd_mirror (k := ∞)).continuous.comp hn).continuousAt)
    (fun hz => (ESU.mirror_eq_self_iff.mpr (by
      rw [z_unstereo]; exact hp.wall _ (by rw [defZ_foldDisk, hz, abs_zero]))).symm)

lemma even_of_wall (h : ∀ p, ESU.z p = 0 → CdAt ESU ESU 3 (castDiffeo ψ) p) :
    EvenMap ψ :=
  ⟨hp, fun p => (eq_or_ne (ESU.z p) 0).elim (h _) (fun he => (hp.cast_smooth he).of_le
    (by decide))⟩

lemma even_of_collar (h : ∀ x : V 4, defZ x = 0 → ψ =ᶠ[𝓝 x] id) : EvenMap ψ := by
  apply hp.even_of_wall
  intro p hz
  apply (ESU.reg.id _).congr_of_eventuallyEq
  have he := h (foldDisk p) (by rw [defZ_foldDisk, hz, abs_zero])
  exact (continuous_foldDisk.continuousAt.eventually he).mono fun _ hq =>
    (cast_congr hq).trans (cast_id_apply _)

end SideMap

namespace DiskChart
open scoped RealArith

lemma tube_rad : x ∈ tube ↔ rad (sp x) ≤ 1 := by
  change _ ≤ (1 : ℝ) ↔ _
  rw [rad, Real.sqrt_le_iff, one_pow, and_iff_right zero_le_one]

lemma convex_tube : Convex ℝ tube := by
  intro x hx y hy a b ha hb he
  rw [tube_rad, sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  rarith [tube_rad.mp hx * ha, tube_rad.mp hy * hb, he]

lemma uniqueDiff_tube : UniqueDiffOn ℝ tube := by
  apply uniqueDiffOn_convex convex_tube
  have hc : Continuous (fun x : V 4 => rad (sp x)) :=
    continuous_rad.comp (continuous_pi (fun _ => continuous_apply _))
  refine ⟨0, mem_interior_iff_mem_nhds.mpr ((hc.continuousAt.eventually (gt_mem_nhds ?_)).mono
    fun _ (h : _ < 1) => tube_rad.mpr h.le)⟩
  change rad (0 : V 3) < 1
  rw [rad_zero]
  exact zero_lt_one

/-- Reparameterization fixing the tube. -/
lemma fix_tube {F : V 4 → V 4} (hx : x ∈ tube)
    (hc : ContDiffAt ℝ 3 F x) (he : EqOn F id tube) :
    ∃ G : V 4 → V 4, G x = x ∧ ContDiffAt ℝ 3 G x ∧
      ∀ᶠ y in 𝓝 x, F (G y) = y := by
  have hd : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ (V 4)) : V 4 →L[ℝ] V 4) x := by
    have h := (hc.differentiableAt (by decide)).hasFDerivAt
    rw [uniqueDiff_tube x hx |>.eq h.hasFDerivWithinAt
      ((hasFDerivAt_id x).hasFDerivWithinAt.congr he (he hx))] at h
    exact h
  have hn : (3 : ℕ∞ω) ≠ 0 := by decide
  let e : OpenPartialHomeomorph (V 4) (V 4) := hc.toOpenPartialHomeomorph F hd hn
  have hx' : F x ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target hd hn
  have hc' : ContDiffAt ℝ 3 (e.symm) (F x) := hc.to_localInverse hd hn
  have he' : e.symm (F x) = x := hc.localInverse_apply_image hd hn
  rw [show F x = x from he hx] at hx' hc' he'
  exact ⟨_, he', hc', (e.open_target.eventually_mem hx').mono fun _ => e.right_inv⟩

end DiskChart

lemma DiskChart.fix_half {U : V 4 → ESU}
    (he : EqOn U ESU.stereo.symm tube) (hp : 0 ≤ ESU.z p)
    (hc : CdAt (flat 4) ESU 3 U (ESU.stereo p)) :
    ∃ K : ESU → V 4, CdAt ESU (flat 4) 3 K p ∧
      ∀ᶠ q in 𝓝 p, U (K q) = q := by
  let x := ESU.stereo p
  have hx : x ∈ tube := stereo_mem hp
  have hu : U x ∈ ESU.stereo.source :=
    (he hx).symm ▸ ESU.stereo.map_target (target x)
  have hc1 := (ESU.isChart_stereo.cdAt hu).comp _ hc
  obtain ⟨G, hG, cdG, hright⟩ :=
    fix_tube (F := ESU.stereo ∘ U) hx (cdAt_flat_iff.mp hc1)
      (fun y hy =>
        (congrArg ESU.stereo (he hy)).trans (ESU.stereo.right_inv (target y)))
  have mem : ∀ᶠ y in 𝓝 x, U (G y) ∈ ESU.stereo.source :=
    cdG.continuousAt.eventually (by
      rw [hG]
      exact hc.continuousAt.eventually (ESU.stereo.open_source.eventually_mem hu))
  have hs := source hp
  refine ⟨_, (cdAt_flat_iff.mpr cdG).comp p (ESU.isChart_stereo.cdAt hs), ?_⟩
  have hcont := ESU.stereo.continuousAt hs
  filter_upwards [hcont.eventually hright, hcont.eventually mem,
      ESU.stereo.open_source.eventually_mem hs] with q h1 h2 h3
  exact ESU.stereo.injOn h2 h3 h1

/-- If the forward map `φ` doubles to a C³ map, so
will its inverse `ψ`. Indeed, near the wall, produce a C³ inverse
from the right by perturbing a candidate that's exact on the tube. -/
lemma SideMap.even_of_inverse (hp : SideMap ψ) (hq : EvenMap φ)
    (h1 : Function.LeftInverse φ ψ) (h2 : Function.LeftInverse ψ φ) : EvenMap ψ := by
  apply hp.even_of_wall
  intro p hz
  let V : V 4 → ESU := ESU.stereo.symm ∘ ψ
  have hV : Cd (flat 4) ESU 3 V := fun x =>
    (ESU.cd_stereo_symm _).comp x (cdAt_flat_iff.mpr
      ((hp.smooth.of_le (by decide)).contDiffAt))
  have he : EqOn (castDiffeo φ ∘ V) ESU.stereo.symm tube := by
    intro x hx
    rw [Function.comp_apply]
    dsimp only [V, Function.comp_apply]
    rw [cast_unstereo (hp.mem hx), h1]
  obtain ⟨K,hc,hK⟩ := DiskChart.fix_half he hz.ge ((hq.cd _).comp _ (hV _))
  refine ((hV _).comp p hc).congr_of_eventuallyEq ?_
  have h := hq.toSideMap.cast_leftInverse h2
  exact hK.mono fun q hq' =>
    (congrArg (castDiffeo ψ) hq'.symm).trans (h (V (K q)))

lemma EvenMap.id_map : EvenMap id :=
  ⟨SideMap.id_map, cast_id.symm ▸ ESU.reg.id⟩

lemma EvenMap.comp (hp : EvenMap ψ) (hq : EvenMap φ) : EvenMap (ψ ∘ φ) :=
  ⟨hp.toSideMap.comp hq.toSideMap,
    by rw [hq.toSideMap.cast_comp]; exact hp.cd.comp hq.cd⟩

/-! ## Frame conversion -/

namespace DiskChart

lemma jac_flat4 (ψ : V 4 → V 4) (x : V 4) :
    jac (flat 4) (flat 4) ψ x = jacmat ψ x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec]
  exact jac_flat_mulVec _

lemma foldFrame_unstereo (hx : x ∈ tube) : foldFrame (ESU.stereo.symm x) = diskFrame x := by
  rw [foldFrame, ite_eq_left (by rwa [z_unstereo, ← tube_iff]), ESU.stereo.right_inv (target x)]

lemma foldFrame_neg (hp : ESU.z p < 0) :
    foldFrame p = foldFrame (ESU.mirror p) * ESU.mirrorRot p := by
  rw [foldFrame, ite_eq_right hp.not_ge, foldFrame, ite_eq_left
    (by rw [ESU.z_mirror]; exact neg_nonneg.mpr hp.le)]

end DiskChart

namespace Ray

variable [GaugeTheory] {F G : ESU → ESU}

lemma frameJac_fr (hf : CdAt ESU ESU 1 F p) :
    frameJac F p = frJac ESU ESU ESU.frame ESU.coframe F p := frameJac_eq hf

lemma frameJac_comp (hf : CdAt ESU ESU 1 F (G p)) (hg : CdAt ESU ESU 1 G p) :
    frameJac (F ∘ G) p = frameJac F (G p) * frameJac G p := by
  rw [frameJac_fr (hf.comp _ hg), frameJac_fr hf, frameJac_fr hg]
  exact ESU.isDFrame.frJac_comp _ hf hg

lemma cm_frameJac {k : ℕ∞ω} (hf : Cd ESU ESU (k+1) F) :
    Cm ESU k (frameJac F) := by
  rw [show frameJac F = _ from funext fun p =>
    frameJac_fr ((hf p).of_le (le_add_of_nonneg_left bot_le))]
  exact hf.frJac ESU.isDFrame ESU.isDFrame le_rfl

end Ray

namespace EvenMap

variable (hp : EvenMap ψ)
include hp

lemma one (p : ESU) : CdAt ESU ESU 1 (castDiffeo ψ) p :=
  (hp.cd p).of_le (by decide)

lemma jac_cast (hx : x ∈ tube) :
    jac ESU ESU (castDiffeo ψ) (ESU.stereo.symm x) * jac (flat 4) ESU ESU.stereo.symm x =
    jac (flat 4) ESU ESU.stereo.symm (ψ x) * jacmat ψ x := by
  have back (y) := (ESU.cd_stereo_symm y).hasJacAt le_rfl
  have h1 := ((hp.one (ESU.stereo.symm x)).hasJacAt le_rfl).comp (M := flat 4)
    (N := ESU) (f := ESU.stereo.symm) x (back x)
  have hψ := (cdAt_flat_iff.mpr (hp.smooth.contDiffAt (x := x))).hasJacAt (by decide)
  have h2 := (back (ψ x)).comp (M := flat 4) (N := flat 4) (f := ψ) x hψ
  rw [← jac_flat4]
  exact h1.hasJacWithinAt.unique
    (uniqueJacWithinAt_flat_iff.mpr (uniqueDiff_tube x hx))
    (h2.hasJacWithinAt.congr_of_eventuallyEq_of_mem
      (eventually_mem_nhdsWithin.mono fun _ => cast_unstereo) hx)

variable [GaugeTheory]

lemma frame_cast_aux (hx : x ∈ tube) :
    frameJac (castDiffeo ψ) (ESU.stereo.symm x) * diskCo x = diskCo (ψ x) * jacmat ψ x := by
  rw [frameJac_eq (hp.one _), diskCo, diskCo]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ESU.frame _), ESU.isDFrame.fr_co, one_mul]
  rw [Matrix.mul_assoc, hp.jac_cast hx, ← Matrix.mul_assoc, cast_unstereo hx]

lemma frame_mirror (p : ESU) :
    ESU.mirrorRot (castDiffeo ψ p) * frameJac (castDiffeo ψ) p =
    frameJac (castDiffeo ψ) (ESU.mirror p) * ESU.mirrorRot p := by
  rw [← mirrorSym.jac, ← mirrorSym.jac]
  rw [← frameJac_comp (ESU.cd_mirror _) (hp.one p),
    ← frameJac_comp (hp.one _) (ESU.cd_mirror p),
    show castDiffeo ψ ∘ ESU.mirror = ESU.mirror ∘ castDiffeo ψ
      from funext hp.toSideMap.cast_mirror]

/-- Frame-to-disk compatibility, including at the wall. -/
lemma frame_cast (p : ESU) :
    foldFrame (castDiffeo ψ p) * frameJac (castDiffeo ψ) p =
    jacmat ψ (foldDisk p) * foldFrame p := by
  have north (q : ESU) (h : 0 ≤ ESU.z q) :
      foldFrame (castDiffeo ψ q) * frameJac (castDiffeo ψ) q =
      jacmat ψ (foldDisk q) * foldFrame q := by
    rw [← ESU.stereo.left_inv (source h)]
    have hx := stereo_mem h
    rw [cast_unstereo hx, foldFrame_unstereo (hp.toSideMap.mem hx),
      foldFrame_unstereo hx, foldDisk_unstereo hx]
    conv_lhs =>
      rw [← mul_one (_ * _), ← diskCo_diskFrame (ESU.stereo q)]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (diskFrame _) _ (diskCo _),
      hp.frame_cast_aux hx, ← Matrix.mul_assoc (diskFrame _) (diskCo _),
      diskFrame_diskCo, one_mul]
  rcases le_or_gt 0 (ESU.z p) with h|h
  · exact north p h
  have hz : ESU.z (castDiffeo ψ p) < 0 := by
    rwa [← not_le, hp.toSideMap.cast_side, not_le]
  have h' : 0 ≤ ESU.z (ESU.mirror p) := by rw [ESU.z_mirror]; exact neg_nonneg.mpr h.le
  rw [foldFrame_neg hz, Matrix.mul_assoc, hp.frame_mirror, ← Matrix.mul_assoc,
    ← hp.toSideMap.cast_mirror, north _ h', foldDisk_mirror, Matrix.mul_assoc,
    ← foldFrame_neg h]

/-- The mirror extension intertwines disk pullback and frame pullback.
No regularity on the tensor (or factor) is required. -/
lemma pull_eq (a : V 4 → ℝ) (g : Rep) (p : ESU) :
    doubled (diskPull ψ a g) p =
      castFactor a p • pull (doubled g (castDiffeo ψ p)) (frameJac (castDiffeo ψ) p) := by
  have hs (A B : Mat 4 4) (c : ℝ) : pull (c • A) B = c • pull A B := by
    rw [pull, Matrix.mul_smul, Matrix.smul_mul, pull]
  rw [doubled_fold, diskPull, doubled_fold, hp.toSideMap.fold, hs, pull_pull, pull_pull,
    hp.frame_cast]
  rfl

lemma gauge (ha : ∀ x ∈ tube, 0 < a x) (g : Rep) (p : ESU) :
    GaugeAt (doubled (diskPull ψ a g)) (doubled g) (castDiffeo ψ) p where
  cd := cd_liftMap ((hp.cd _).of_le (by decide))
  pull := Eventually.of_forall fun y =>
    ⟨_, ha _ (foldDisk_mem y), hp.pull_eq a g y⟩

end EvenMap

lemma HalfDisk.pull (hg : HalfDisk g) (hp : SideMap ψ) (ha : ContDiff ℝ ∞ a) :
    HalfDisk (diskPull ψ a g) where
  smooth x hx := by
    apply Cal.niceM_real.mpr
    have h := Cal.niceM_real.mp (hg.smooth _ (hp.mem hx))
    refine (hp.smooth.continuous.continuousAt.eventually h).mono fun y hy => ?_
    have h1 := hy.comp y hp.smooth.contDiffAt
    have h2 := (hp.smooth.contDiffAt (x := y)).jacmat (r := ∞) (by simp)
    exact ha.contDiffAt.smul ((h2.matrix_transpose.matrix_mul h1).matrix_mul h2)
  symm x hx := (pull_symm _ _ (hg.symm _ (hp.mem hx))).smul _

lemma EvenDisk.pull [GaugeTheory] (hg : EvenDisk g) (hp : EvenMap ψ) (ha : EvenFactor a) :
    EvenDisk (diskPull ψ a g) := by
  apply EvenDisk.of_cm (hg.toHalfDisk.pull hp.toSideMap ha.smooth)
  rw [funext (hp.pull_eq a g)]
  have h1 := hg.cm.comp (hp.cd.of_le (by decide))
  have h2 := Ray.cm_frameJac (k := 2) hp.cd
  exact ha.cm.smul ((h2.matrix_transpose.matrix_mul h1).matrix_mul h2)

/-! ## The scale at the wall -/

/-- Removable singularity, dividing by the wall coordinate. -/
lemma DiskChart.remove_wall {w : ESU → ℝ} {k : ℕ∞ω} (hk : k ≤ ∞)
    (hw : Continuous w) (hc : Cm ESU (k+1) (fun p => ESU.z p * w p)) :
    Cm ESU k w := by
  let T : ℝ × V 4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let g := Ray.lift (fun p => ESU.z p * w p)
  have hq : Cm ESU k (Division.quot T g ∘ Ray.incl) := by
    intro p
    apply (Ray.cm_incl p).postcomp
    apply Division.contDiffAt_quot hk T.contDiff.contDiffAt (Ray.cd_lift_incl (hc p))
    · rw [T.fderiv]
      intro h
      have ht : T (0,fun _ => 1) = 1 := rfl
      rw [h] at ht
      exact zero_ne_one ht
    · filter_upwards [continuous_snd.continuousAt.eventually_ne (incl_ne p)] with y hy
      intro h
      have hz : ESU.z (y.1,unit y.2) = 0 := by
        change (unit y.2).1 3 = _
        rw [unit_val hy]
        exact (show (rad y.2)⁻¹ * T y = 0 from by rw [h, mul_zero])
      exact mul_eq_zero_of_left hz _
  have eq : EqOn (Division.quot T g ∘ Ray.incl) w {p | ESU.z p ≠ 0} := by
    intro p (hp : T (incl p) ≠ 0)
    apply mul_left_cancel₀ hp
    exact (Division.smul_quot (fun e => (hp e).elim)).trans (lift_incl _ _)
  have he := funext fun p => eq.closure hq.continuous hw (closure_off_wall p)
  exact Eq.mp (congrArg (Cm ESU k) he) hq

lemma cast_ratio (he : ∀ x ∈ tube, defZ (ψ x) = defZ x * a x) (p : ESU) :
    ESU.z (castDiffeo ψ p) = ESU.z p * castFactor a p := by
  rw [castDiffeo, castFactor, Function.comp_apply]
  dsimp only
  split_ifs with h
  · rw [z_unstereo, he _ (foldDisk_mem _), defZ_foldDisk, abs_of_nonneg h]
  · rw [ESU.z_mirror, z_unstereo, he _ (foldDisk_mem _), defZ_foldDisk,
      abs_of_neg (not_le.mp h), neg_mul, neg_neg]

namespace EvenFactor

lemma cast_pos (ha : EvenFactor a) (p : ESU) : 0 < castFactor a p := ha.pos _

lemma one : EvenFactor 1 := ⟨contDiff_const, fun _ => zero_lt_one, cm_const⟩

lemma mul {b : V 4 → ℝ} (ha : EvenFactor a) (hb : EvenFactor b) : EvenFactor (a * b) :=
  ⟨ha.smooth.mul hb.smooth, fun _ => mul_pos (ha.pos _) (hb.pos _), ha.cm.mul hb.cm⟩

lemma sq (ha : EvenFactor a) : EvenFactor (fun x => a x ^ 2) := by
  simp only [pow_two]
  exact ha.mul ha

lemma inv (ha : EvenFactor a) : EvenFactor a⁻¹ :=
  ⟨ha.smooth.inv (fun _ => (ha.pos _).ne'), fun _ => inv_pos.mpr (ha.pos _),
    ha.cm.inv (fun _ => (ha.cast_pos _).ne')⟩

lemma of_gain (hp : EvenMap ψ) (hc : ContDiff ℝ ∞ a) (ha : ∀ x, 0 < a x)
    (he : ∀ x ∈ tube, defZ (ψ x) = defZ x * a x) :
    EvenFactor a := by
  refine ⟨hc,ha, remove_wall (by decide) ?_ ?_⟩
  · exact hc.continuous.comp continuous_foldDisk
  · simp only [← cast_ratio he]
    exact ESU.cm_z.comp hp.cd

lemma of_scale (hp : EvenMap ψ) (hc : ContDiff ℝ ∞ a) (ha : ∀ x, 0 < a x)
    (he : ∀ x ∈ tube, defZ x = a x * defZ (ψ x)) :
    EvenFactor a := by
  have h : EvenFactor a⁻¹ :=
    of_gain hp (hc.inv (fun _ => (ha _).ne')) (fun _ => inv_pos.mpr (ha _))
      (fun x hx => by rw [he x hx, Pi.inv_apply, mul_comm, inv_mul_cancel_left₀ (ha x).ne'])
  simpa only [inv_inv] using h.inv

end EvenFactor

section
variable [Request] [Design] [Scene] [Yard]

lemma Yard.Gauge.side [UIdx] (h : Yard.Gauge) : SideMap Yard.psi :=
  SideMap.of_ratio h.smooth (fun x _ => h.scale_pos x) (fun x _ => h.ratio x)

variable [YardOK] [YardPrism]

lemma YardPrism.even : Ev (EvenMap Yard.psi) := by
  filter_upwards [YardOK.gauge, YardPrism.cd] with i hg hc
  exact ⟨hg.side,hc⟩

lemma YardPrism.factor : Ev (EvenFactor Yard.scale) := by
  filter_upwards [YardOK.gauge, YardPrism.even] with i hg he
  exact .of_scale he hg.smooth_scale hg.scale_pos fun x _ => hg.ratio x

end

/-! ## Rate bound and reversal -/

lemma EvenMap.oriented_radius [GaugeTheory] [GaugeBridge] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {φ}, EvenMap φ →
    (∀ x ∈ tube, jnorm 1 (φ - id) x ≤ δ) →
    ∀ {a}, (∀ x ∈ tube, 0 < a x) → ∀ {g : Rep}, Mild (doubled (diskPull φ a g)) δ →
      Oriented (doubled (diskPull φ a g)) (doubled g) (castDiffeo φ) .pos := by
  obtain ⟨δ,hδ,h⟩ := GaugeBridge.rate_bound
  exact ⟨δ,hδ, fun hp hs _ ha _ hg => ⟨hp.gauge ha _, h hp hs _ hg⟩⟩

namespace Ray

def reverse (p : ESU) : ESU := (-p.1,p.2)

lemma cd_reverse {k : ℕ∞ω} : Cd ESU ESU k reverse := by
  have h : Cd line line k Neg.neg :=
    (cd_iff_contDiff line line).mpr contDiff_id.neg
  exact fun p => CdAt.prodMap p (h _) ((sph.reg _ _).id _)

lemma tan_project [GaugeTheory] (p : ESU) (v : V 4) :
    HasTan (incl p) (boxFrame p v) (lift incl) (boxFrame p v) := by
  have hc := (cd_lift_incl (cm_incl (k := 1) p)).differentiableAt one_ne_zero
  exact ⟨hc,(mderiv_lift hc v).trans (incl_frame ..)⟩

lemma reverse_frame [GaugeTheory] (p : ESU) : frameJac reverse p = eta 4 := by
  have hm (v : V 4) : frameJac reverse p *ᵥ v = Canvas.timeFlip v := by
    have h := tan_project p v
    have e : HasTan (incl p) (boxFrame p v) (liftMap reverse)
        (boxFrame (reverse p) (Canvas.timeFlip v)) := by
      have hs : space (Canvas.timeFlip v) = space v := Canvas.sp_timeFlip _
      simp only [boxFrame, hs, Canvas.timeFlip_coord]
      exact h.fst.neg.prod h.snd
    rw [frameJac_mulVec, e.eq, boxCo_boxFrame]
  exact Matrix.ext_of_mulVec_single (fun _ => hm _)

end Ray

namespace DiskChart

lemma flip_stereo (p : ESU) :
    Canvas.timeFlip (ESU.stereo p) = ESU.stereo (reverse p) := by
  rw [ESU.stereo_apply, ESU.stereo_apply, vecT_tx, vecT_tx, Canvas.timeFlip_tx]; rfl

lemma side_timeFlip : SideMap Canvas.timeFlip where
  smooth := (matCL 4 4 (eta 4)).contDiff
  wall x hx := by simpa only [defZ, Canvas.sp_timeFlip] using hx
  interior x hx := by simpa only [defZ, Canvas.sp_timeFlip] using hx

lemma jacmat_timeFlip (x : V 4) : jacmat Canvas.timeFlip x = eta 4 := by
  rw [← jac_flat4]
  exact (hasJacAt_flat_iff.mpr (matCL 4 4 (eta 4)).hasFDerivAt).jac

end DiskChart

lemma cast_timeFlip : castDiffeo Canvas.timeFlip = Ray.reverse := by
  have h (p : ESU) (hp : 0 ≤ ESU.z p) : castDiffeo Canvas.timeFlip p = Ray.reverse p := by
    rw [cast_north hp, flip_stereo, ESU.stereo.left_inv (source (show
      0 ≤ ESU.z (Ray.reverse p) from hp))]
  funext p
  rcases le_total 0 (ESU.z p) with hp|hp
  · exact h _ hp
  · have hm : 0 ≤ ESU.z (ESU.mirror p) := by rw [ESU.z_mirror]; exact neg_nonneg.mpr hp
    rw [← ESU.mirror_mirror p, side_timeFlip.cast_mirror, h _ hm]
    rfl

lemma even_timeFlip : EvenMap Canvas.timeFlip :=
  ⟨side_timeFlip, by rw [cast_timeFlip]; exact Ray.cd_reverse⟩

lemma rev_eq (g : Rep) :
    Canvas.rev g = diskPull Canvas.timeFlip 1 g := by
  funext x
  rw [Canvas.rev, diskPull, jacmat_timeFlip, Pi.one_apply, one_smul]

lemma EvenDisk.rev [GaugeTheory] (hg : EvenDisk g) : EvenDisk (Canvas.rev g) := by
  rw [rev_eq]
  exact hg.pull even_timeFlip .one

lemma doubled_rev [GaugeTheory] (g : Rep) (p : ESU) :
    doubled (Canvas.rev g) p = pull (doubled g (Ray.reverse p)) (eta 4) := by
  rw [rev_eq, even_timeFlip.pull_eq, cast_timeFlip, Ray.reverse_frame, castFactor,
    Function.comp_apply, Pi.one_apply, one_smul]

namespace Ray

def turn (p : Point) : Point := (p.1,-p.2)

lemma turn_turn (p : Point) : turn (turn p) = p := Prod.ext rfl (neg_neg _)

lemma time_eta : eta 4 = ESU.eta := by
  unfold eta ESU.eta
  exact congrArg diagonal (funext fun i => by fin_cases i <;> rfl)

lemma cot_reverse (G : Mat 4 4) (s : Sense) (ξ : V 3) : cot G (eta 4) s ξ = ξ := by
  have hi : (eta 4)⁻¹ = eta 4 := by rw [time_eta, eta_inv]
  have ht : (eta 4)ᵀ = eta 4 := by simp [eta]
  rw [cot, cotCov, hi, ht]
  exact (Canvas.sp_timeFlip _).trans (space_rootCov ..)

lemma rate_reverse {G : Mat 4 4} (hg : RootReg G) (s : Sense) {ξ : V 3} (hx : ξ ≠ 0) :
    rate G (eta 4) s ξ = -1 :=
  (Canvas.timeFlip_coord _).trans (congrArg Neg.neg (hg.base.time_rootRay s hx))

lemma read_reverse {G H : Mat 4 4} (hg : RootReg G) (hh : RootReg H)
    (he : G = SmoothBranching.pull H (eta 4)) {ξ : V 3} (hx : ξ ≠ 0) (J : Mat 4 4) :
    readReal G .pos ξ (SmoothBranching.pull J (eta 4)) = readReal H .pos (-ξ) J := by
  have hc : Change G H (eta 4) 1 := ⟨hg,hh,zero_lt_one,by rw [one_smul]; exact he⟩
  have hs : 0 < Sense.pos.val * Sense.neg.val * rate G (eta 4) .pos ξ := by
    rw [rate_reverse hg .pos hx]; norm_num [Sense.val]
  conv_rhs => rw [show Sense.pos = -Sense.neg from rfl, readReal_neg]
  rw [pull, ← one_smul ℝ (_ * _), hc.read hx hs, rate_reverse hg .pos hx,
    cot_reverse, neg_one_mul]

variable [GaugeTheory] {g h : Metric} (hg : Good g)
    (he : ∀ p, g p = pull (h (reverse p)) (eta 4))
include hg he

lemma oriented_reverse : Oriented g h reverse .neg where
  gauge p := ⟨cd_liftMap (cd_reverse p), Eventually.of_forall fun _ =>
    ⟨1, zero_lt_one, by rw [one_smul, reverse_frame]; exact he _⟩⟩
  rate t p hp := by
    rw [gaugeRate, reverse_frame, rate_reverse (hg.reg _) _ hp]
    norm_num [Sense.val]

lemma Good.flow_reverse [FlowTheory] (hh : Good h) (a b : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    flow h .pos (-a) (-b) (turn p) = turn (flow g .pos a b p) := by
  let r := flow g .pos a b p
  have hj : Join g a p.1 r.1 b p.2 r.2 := ⟨hp,rfl⟩
  have e := (hj.map hg hh (oriented_reverse hg he)).flow
  simp only [gaugePt, reverse_frame, cot_reverse, Sense.val, neg_one_smul] at e
  exact e

omit hg in
lemma CutRadius.reverse_eq [FlowTheory] {ρ C : ℝ} (hρ : CutRadius ρ C)
    (hg : Mild g ρ) (hh : Mild h ρ) (s : Sense) (t : ℝ)
    {q y : S3} (ha : arc q y ≤ 2.3) :
    arrival h (-s) (-t) q y = -arrival g s t q y :=
  hρ.gauge (s' := -s) (t := t) hg hh (oriented_reverse hg.good he)
    (by rw [Sense.val_neg, show Sense.neg.val = -1 from rfl, neg_one_mul]) ha ha

end Ray

/-! ## Inverse metric interpolation

For a cutoff preserving null conormals we mix the inverse matrices
rather than the covariant forms. This operation preserves the
reflection regularity.
-/

lemma doubled_det_ne (h : (g (foldDisk p)).det ≠ 0) : (doubled g p).det ≠ 0 := by
  rw [doubled_fold, pull, det_mul, det_mul, det_transpose]
  have hF := det_foldFrame p
  exact mul_ne_zero (mul_ne_zero hF h) hF

variable {h k : Rep}

lemma doubled_mix (a : V 4 → ℝ)
    (he : let x := foldDisk p; (k x)⁻¹ = a x • (g x)⁻¹ + (1 - a x) • (h x)⁻¹) :
    (doubled k p)⁻¹ = castFactor a p • (doubled g p)⁻¹ +
      (1 - castFactor a p) • (doubled h p)⁻¹ := by
  simp only [doubled_fold, pull, Matrix.mul_inv_rev, castFactor, Function.comp_apply]
  rw [he, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul]

lemma cmAt_doubled_inv (hc : CmAt ESU 2 (doubled g) p) (hd : (g (foldDisk p)).det ≠ 0) :
    CmAt ESU 2 (fun q => (doubled g q)⁻¹) p :=
  hc.postcomp (contDiffAt_id.matrix_inv (doubled_det_ne hd))

lemma cmAt_doubled_mix
    (hg : CmAt ESU 2 (doubled g) p)
    (hh : CmAt ESU 2 (doubled h) p)
    (ha : CmAt ESU 2 (castFactor a) p)
    (hdg : (g (foldDisk p)).det ≠ 0)
    (hdh : (h (foldDisk p)).det ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, let x := foldDisk q
          (k x).det ≠ 0 ∧ (k x)⁻¹ = a x • (g x)⁻¹ + (1 - a x) • (h x)⁻¹) :
    CmAt ESU 2 (doubled k) p := by
  have hc : CmAt ESU 2 (fun q => (doubled k q)⁻¹) p := by
    have ha' := (cmAt_const (y := (1:ℝ))).sub ha
    exact ((ha.smul (cmAt_doubled_inv hg hdg)).add (ha'.smul (cmAt_doubled_inv hh hdh))
      ).congr_of_eventuallyEq (he.mono fun _ hq => doubled_mix a hq.2)
  have hd : (doubled k p)⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (doubled_det_ne he.self_of_nhds.1)
  refine (hc.postcomp (contDiffAt_id.matrix_inv hd)).congr_of_eventuallyEq ?_
  exact he.mono fun _ hq =>
    (nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (doubled_det_ne hq.1))).symm

lemma EvenDisk.mix (hg : EvenDisk g) (hh : EvenDisk h)
    (ha : Cm ESU 2 (castFactor a)) (hk : HalfDisk k)
    (hdg : ∀ x ∈ tube, (g x).det ≠ 0)
    (hdh : ∀ x ∈ tube, (h x).det ≠ 0)
    (hdk : ∀ x ∈ tube, (k x).det ≠ 0)
    (he : ∀ x ∈ tube, (k x)⁻¹ = a x • (g x)⁻¹ + (1 - a x) • (h x)⁻¹) :
    EvenDisk k :=
  EvenDisk.of_cm hk fun _ =>
    cmAt_doubled_mix (hg.cm _) (hh.cm _) (ha _)
      (hdg _ (foldDisk_mem _)) (hdh _ (foldDisk_mem _)) <|
      Eventually.of_forall fun _ =>
        ⟨hdk _ (foldDisk_mem _), he _ (foldDisk_mem _)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A radial diffeomorphism

To change the spatial labeling of a center slice while preserving isotropic coordinates near
the core we need a fixed radial stretch/compression of intermediate annuli. We do not require
smooth dependence on parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

/-- Admissible parameters for `stretch a b c`. -/
public structure CanStretch (a b c : ℝ) : Prop where
  pos : 0 < a
  src : a < b
  dst : a < c

variable {a b c : ℝ}

namespace CanStretch

variable (h : CanStretch a b c)
include h

public lemma symm : CanStretch a c b := ⟨h.pos, h.dst, h.src⟩
public lemma src_pos : 0 < b := h.pos.trans h.src
public lemma dst_pos : 0 < c := h.symm.src_pos
public lemma scale_pos : 0 < c / b := div_pos h.dst_pos h.src_pos

end CanStretch

/-! ## Increase b to b+c -/

def bump (a b r : ℝ) : ℝ :=
  Real.smoothTransition ((r - a) / (b - a)) * r

lemma bump_small (hab : a < b) {r : ℝ} (hr : r ≤ a) : bump a b r = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hab.le)

lemma bump_large (hab : a < b) {r : ℝ} (hr : b ≤ r) : bump a b r = r := by
  rw [bump, Real.smoothTransition.one_of_one_le, one_mul]
  exact (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right hr a)

lemma bump_smooth : ContDiff ℝ ∞ (bump a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    contDiff_id

lemma bump_nonneg (ha : 0 < a) (hab : a < b) (r : ℝ) : 0 ≤ bump a b r := by
  rcases le_total r a with hr | hr
  · exact (bump_small hab hr).ge
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (ha.le.trans hr)

lemma bump_mono (ha : 0 < a) (hab : a < b) : Monotone (bump a b) := by
  intro r s hrs
  rcases le_total r a with hr | hr
  · rw [bump_small hab hr]
    exact bump_nonneg ha hab _
  · refine mul_le_mul (Real.smoothTransition.monotone ?_) hrs (ha.le.trans hr)
      (Real.smoothTransition.nonneg _)
    exact div_le_div_of_nonneg_right (sub_le_sub_right hrs _) (sub_nonneg.mpr hab.le)

def grow (a b c r : ℝ) := r + (c / b) * bump a b r

lemma grow_smooth : ContDiff ℝ ∞ (grow a b c) :=
  contDiff_id.add (contDiff_const.mul bump_smooth)

namespace CanStretch

variable (h : CanStretch a b c)
include h

lemma grow_small {r : ℝ} (hr : r ≤ a) : grow a b c r = r := by
  rw [grow, bump_small h.src hr, mul_zero, add_zero]

lemma grow_mono : StrictMono (grow a b c) := fun _ _ hrs =>
  add_lt_add_of_lt_of_le hrs <|
    mul_le_mul_of_nonneg_left (bump_mono h.pos h.src hrs.le) h.scale_pos.le

lemma grow_surj : Surjective (grow a b c) := by
  intro s
  have hi : s ∈ Icc (grow a b c (min a s)) (grow a b c s) :=
    ⟨by rw [h.grow_small (min_le_left a s)]; exact min_le_right a s,
      le_add_of_nonneg_right (mul_nonneg h.scale_pos.le (bump_nonneg h.pos h.src _))⟩
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (min_le_right a s)
    grow_smooth.continuous.continuousOn hi
  exact ⟨r, hr⟩

def growIso : ℝ ≃o ℝ :=
  h.grow_mono.orderIsoOfSurjective _ h.grow_surj

lemma growIso_smooth : ContDiff ℝ ∞ (h.growIso : ℝ → ℝ) := grow_smooth

lemma growIso_symm_smooth : ContDiff ℝ ∞ (h.growIso.symm : ℝ → ℝ) := by
  let d (r : ℝ) := 1 + c / b * deriv (bump a b) r
  have hpos (r : ℝ) : 0 < d r := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg h.scale_pos.le (bump_mono h.pos h.src).deriv_nonneg)
  refine h.growIso.toHomeomorph.contDiff_symm_deriv (fun r => (hpos r).ne') ?_ h.growIso_smooth
  intro r
  have db : DifferentiableAt ℝ (bump a b) r := bump_smooth.differentiable (by simp) r
  exact (hasDerivAt_id r).add (db.hasDerivAt.const_mul (c / b))

end CanStretch

open Classical in
/-- The scalar radial diffeomorphism. -/
public def stretchRad (a b c : ℝ) : ℝ ≃o ℝ :=
  if h : CanStretch a b c then h.growIso.trans h.symm.growIso.symm else OrderIso.refl ℝ

namespace CanStretch

variable (h : CanStretch a b c)
include h

lemma stretchRad_def : stretchRad a b c = h.growIso.trans h.symm.growIso.symm :=
  dite_eq_left h

public lemma stretchRad_smooth : ContDiff ℝ ∞ (stretchRad a b c : ℝ → ℝ) := by
  rw [h.stretchRad_def]
  exact h.symm.growIso_symm_smooth.comp h.growIso_smooth

public lemma stretchRad_symm : (stretchRad a b c).symm = stretchRad a c b := by
  rw [h.stretchRad_def, h.symm.stretchRad_def]
  rfl

public lemma stretchRad_small {r : ℝ} (hr : r ≤ a) : stretchRad a b c r = r := by
  rw [h.stretchRad_def, OrderIso.trans_apply, OrderIso.symm_apply_eq]
  exact (h.grow_small hr).trans (h.symm.grow_small hr).symm

public lemma stretchRad_zero : stretchRad a b c 0 = 0 := h.stretchRad_small h.pos.le

public lemma stretchRad_large {r : ℝ} (hr : b ≤ r) : stretchRad a b c r = c / b * r := by
  have hc : c ≤ c / b * r := calc
    c = c / b * b := (div_mul_cancel₀ _ h.src_pos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hr h.scale_pos.le
  rw [h.stretchRad_def, OrderIso.trans_apply, OrderIso.symm_apply_eq]
  change grow _ _ _ _ = grow _ _ _ _
  rw [grow, grow, bump_large h.src hr, bump_large h.dst hc, ← mul_assoc]
  rw [show b / c = (c / b)⁻¹ from (inv_div ..).symm, inv_mul_cancel₀ h.scale_pos.ne',
    one_mul, add_comm]

public lemma stretchRad_src : stretchRad a b c b = c :=
  (h.stretchRad_large le_rfl).trans (div_mul_cancel₀ _ h.src_pos.ne')

public lemma stretchRad_pos {r : ℝ} (hr : 0 < r) : 0 < stretchRad a b c r :=
  h.stretchRad_zero.ge.trans_lt ((stretchRad ..).strictMono hr)

end CanStretch

/-! ## The radial diffeomorphism -/

public section

variable {n : ℕ}

/-- A radial diffeomorphism sending radius b to c; see `CanStretch` lemmas for properties. -/
@[expose] def stretch (a b c : ℝ) (x : V n) : V n :=
  stretchRad a b c (rad x) • dir x

namespace CanStretch

variable (h : CanStretch a b c)
include h

lemma small {x : V n} (hx : rad x ≤ a) : stretch a b c x = x := by
  rw [stretch, h.stretchRad_small hx, rad_smul_dir]

lemma large {x : V n} (hx : b ≤ rad x) : stretch a b c x = (c / b) • x := by
  rw [stretch, h.stretchRad_large hx, ← smul_smul, rad_smul_dir]

lemma rad_stretch (x : V n) : rad (stretch a b c x) = stretchRad a b c (rad x) := by
  by_cases hx : x = 0
  · rw [hx, stretch, dir_zero, smul_zero, rad_zero, h.stretchRad_zero]
  rw [stretch, rad_smul, abs_of_pos (h.stretchRad_pos (rad_pos_iff.mpr hx)), rad_dir hx, mul_one]

lemma dir_stretch (x : V n) : dir (stretch a b c x) = dir x := by
  by_cases hx : x = 0
  · rw [hx, stretch, dir_zero, smul_zero, dir_zero]
  rw [stretch, dir_smul (h.stretchRad_pos (rad_pos_iff.mpr hx)), dir_dir]

lemma rad_le (x : V n) : rad (stretch a b c x) ≤ c ↔ rad x ≤ b := by
  rw [h.rad_stretch]
  nth_rw 2 [← h.stretchRad_src]
  exact (stretchRad ..).le_iff_le

lemma rad_lt (x : V n) : rad (stretch a b c x) < c ↔ rad x < b := by
  rw [h.rad_stretch]
  nth_rw 2 [← h.stretchRad_src]
  exact (stretchRad ..).lt_iff_lt

lemma rad_eq (x : V n) : rad (stretch a b c x) = c ↔ rad x = b := by
  rw [h.rad_stretch]
  nth_rw 2 [← h.stretchRad_src]
  exact (stretchRad ..).injective.eq_iff

lemma left_inv (x : V n) : stretch a c b (stretch a b c x) = x := by
  rw [stretch, h.rad_stretch, h.dir_stretch, ← h.stretchRad_symm,
    OrderIso.symm_apply_apply, rad_smul_dir]

lemma right_inv (x : V n) : stretch a b c (stretch a c b x) = x := h.symm.left_inv x

lemma injective : Injective (stretch a b c : V n → V n) :=
  LeftInverse.injective h.left_inv

lemma surjective : Surjective (stretch a b c : V n → V n) :=
  LeftInverse.surjective h.right_inv

lemma smooth : ContDiff ℝ ∞ (stretch a b c : V n → V n) := by
  refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
  by_cases hx : x = 0
  · subst x
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hz : rad (0 : V n) < a := rad_zero.trans_lt h.pos
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hz)).mono (fun _ hy => h.small hy.le)
  exact (h.stretchRad_smooth.contDiffAt.comp x (contDiffAt_rad hx)).smul (contDiffAt_dir hx)

lemma cd : Cd (flat n) (flat n) ∞ (stretch a b c) := cd_flat_iff.mpr h.smooth

lemma det_ne (x : V n) : (jac (flat n) (flat n) (stretch a b c) x).det ≠ 0 := by
  have hf := cd_flat_iff.mpr (h.smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)) x
  have hg := cd_flat_iff.mpr
    (h.symm.smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)) (stretch a b c x)
  exact Matrix.det_ne_zero_of_left_inverse
    (jac_left_inv hf hg (Eventually.of_forall h.left_inv))

end CanStretch

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

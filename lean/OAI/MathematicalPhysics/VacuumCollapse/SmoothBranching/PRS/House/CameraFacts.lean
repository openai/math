module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Camera regularity and choice of damping

Exact dilation (dyadic recentering), cutoff, and convergence lemmas used to
build and compare the linearized chamber equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open Cyl EAlg EAlg.Reduced WJ _root_.Matrix
open Render _root_.Filter
open scoped Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

variable {b : Bool} {g w : Fabric} {a c d : VField} {y x : X4}

theorem decode_outU (h : Sliced (gout b g y)) :
    decode (outU b g y) = gout b g y := decode_encode_sliced h

theorem good_outU (h : Sliced (gout b g y)) :
    Reduced.Good (outU b g y) := good_encode h

theorem mat_phys_outU (h : Sliced (gout b g y)) :
    mat (phys (sigma y) (outU b g y)) = Coord.pullback (putAt b) (met g) y := by
  rw [mat_phys, decode_outU h, sigma, pull_putAt]

theorem outX_det (b y) : (lensX (putAt b) y).det ≠ 0 :=
  lensX_det (putAt_ne b y) (jac_putAt_det b y)

theorem outL_det (h : Sliced (gout b g y)) : (outL b g y).det ≠ 0 :=
  coatMat_det h

theorem outM_det (h : Sliced (gout b g y)) : (outM b g y).det ≠ 0 :=
  feedMat_det (outX_det b y) (good_outU h)

theorem contDiff_sigma : ContDiff ℝ ∞ sigma :=
  contDiff_const.mul (contDiff_apply ℝ ℝ 0)

theorem grad_sigma (y) : grad sigma y = tx 2 0 := by
  funext i
  change pd i ((2 : ℝ) • fun x : X4 => x 0) y = _
  rw [pd_const_smul, pd_proj]
  induction i using Fin.cases with
  | zero => rw [tx_zero, ite_eq_left rfl, smul_eq_mul, mul_one]
  | succ j => rw [tx_succ, ite_eq_right (Ne.symm j.succ_ne_zero), smul_zero, Pi.zero_apply]

/-! ## Translations -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : X4 → E} {a : X4}

private theorem pd_translate (h : ∀ z, f (z + a) = f' z) (i) (z) :
    pd i f (z + a) = pd i f' z := by
  rw [pd, pd, ← fderiv_comp_add_right, funext h]

theorem j1_translate (h : ∀ z, f (z + a) = f' z) (z) :
    j1 f (z + a) = j1 f' z :=
  Prod.ext (h z) (funext fun i => pd_translate h i z)

theorem j2_translate (h : ∀ z, f (z + a) = f' z) (z) :
    j2 f (z + a) = j2 f' z :=
  Prod.ext (j1_translate h z)
    (funext fun i => funext fun j => pd_translate (pd_translate h j) i z)

private theorem hess_smul (c : ℝ) (f : X4 → E) (z) :
    hess (c • f) z = c • hess f z := by
  funext i j
  have hp : pd j (c • f) = c • pd j f := funext fun _ => pd_const_smul _
  change pd i (pd j (c • f)) z = c • pd i (pd j f) z
  rw [hp, pd_const_smul]

end

theorem outX_shift (b y a) :
    lensX (putAt b) (y + tx a 0) = lensX (putAt b) y := by
  rw [lensX, lensX, jac_putAt_shift, putAt_shift, rad_smul, abs_of_pos (Real.exp_pos _),
    smul_smul, _root_.mul_inv_rev, _root_.mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

theorem outH_shift (b y a) :
    lensH (putAt b) (y + tx a 0) = lensH (putAt b) y := by
  have ht : (j2 (putAt b) (y + tx a 0)).2 = Real.exp a • (j2 (putAt b) y).2 := by
    rw [j2_translate (f' := Real.exp a • putAt b) (fun z => putAt_shift b z a)]
    exact hess_smul ..
  rw [lensH, lensH, ht, putAt_shift, rad_smul, abs_of_pos (Real.exp_pos _), smul_smul,
    _root_.mul_inv_rev, _root_.mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

theorem outParam_eq (b d a w y) :
    outParam b d a w y =
      (j1 (outS b d a) y, (tx 2 0, 0), lensStress (putAt b) w y, 0) := by
  have hs : j1 (grad sigma) y = (tx 2 0, 0) := by
    rw [funext grad_sigma]
    exact Prod.ext rfl (funext fun i => pd_const _)
  rw [outParam, params, hs, zero_mul]

theorem gout_dy (b y) (p : ℤ) (g) :
    gout b g (y + tx (shift p) 0) = gout b (recenter p g) y := by
  rw [gout, gout, putJac_shift, putAt_dy]
  rfl

theorem outU_dy (b y) (p : ℤ) (g) :
    outU b g (y + tx (shift p) 0) = outU b (recenter p g) y := by
  rw [outU, outU, gout_dy]

theorem outS_dy (b y) (p : ℤ) (d a) :
    outS b d a (y + tx (shift p) 0) = outS b (recenter p d) (recenter p a) y := by
  rw [outS, outS, lensS, lensS, outX_shift, outH_shift, putAt_dy]
  rfl

theorem outStress_dy (b y) (p : ℤ) (w) :
    lensStress (putAt b) w (y + tx (shift p) 0) = lensStress (putAt b) (recenter p w) y := by
  rw [lensStress, lensStress, outX_shift, putAt_dy]
  rfl

theorem outCov_dy (b y) (p : ℤ) (c) :
    lensCov (putAt b) c (y + tx (shift p) 0) = lensCov (putAt b) (recenter p c) y := by
  rw [lensCov, lensCov, outX_shift, putAt_dy]
  rfl

theorem outL_dy (b y) (p : ℤ) (g) :
    outL b g (y + tx (shift p) 0) = outL b (recenter p g) y := by
  rw [outL, outL, putJac_shift, putAt_dy]
  rfl

theorem outM_dy (b y) (p : ℤ) (g) :
    outM b g (y + tx (shift p) 0) = outM b (recenter p g) y := by
  rw [outM, outM, outX_shift, outU_dy]

theorem outParam_dy (b y) (p : ℤ) (d a w) :
    outParam b d a w (y + tx (shift p) 0) =
      outParam b (recenter p d) (recenter p a) (recenter p w) y := by
  rw [outParam_eq, outParam_eq, j1_translate (fun z => outS_dy b z p d a), outStress_dy]

theorem outP_dy (b y) (p : ℤ) (g d) :
    outP b g d (y + tx (shift p) 0) = outP b (recenter p g) (recenter p d) y := by
  have hp : 0 < (2 : ℝ)^p := zpow_pos (by norm_num) _
  have hg : grav (recenter p g) = recenter p (grav g) := grav_dilate hp g
  have hc : gau (recenter p d) (recenter p g) = recenter p (gau d g) := gau_dilate hp d g
  rw [outP, outP, outParam_dy, map_neg, hc, hg, j2_translate (fun z => outU_dy b z p g)]

theorem outA_dy (b y) (p : ℤ) (g) :
    outA b g (y + tx (shift p) 0) = outA b (recenter p g) y := by
  rw [outA, outA, outU_dy]

section

variable {p : ℕ}

private theorem echo_fix {E : Type} [AddCommMonoid E] [Module ℝ E] {f : X4 → E}
    (h : Echo p f) : recenter p f = f := (echo_iff_recenter ..).mp h

theorem gout_echo (b) (hg : Echo p g) (y) :
    gout b g (y + tx (shift p) 0) = gout b g y := by
  rw [gout_dy, echo_fix hg]

theorem outU_echo (b) (hg : Echo p g) (y) :
    outU b g (y + tx (shift p) 0) = outU b g y := by
  rw [outU_dy, echo_fix hg]

theorem outS_echo (b) (hd : Echo p d) (ha : Echo p a) (y) :
    outS b d a (y + tx (shift p) 0) = outS b d a y := by
  rw [outS_dy, echo_fix hd, echo_fix ha]

theorem outStress_echo (b) (hw : Echo p w) (y) :
    lensStress (putAt b) w (y + tx (shift p) 0) = lensStress (putAt b) w y := by
  rw [outStress_dy, echo_fix hw]

theorem outCov_echo (b) (hc : Echo p c) (y) :
    lensCov (putAt b) c (y + tx (shift p) 0) = lensCov (putAt b) c y := by
  rw [outCov_dy, echo_fix hc]

theorem outL_echo (b) (hg : Echo p g) (y) :
    outL b g (y + tx (shift p) 0) = outL b g y := by
  rw [outL_dy, echo_fix hg]

theorem outM_echo (b) (hg : Echo p g) (y) :
    outM b g (y + tx (shift p) 0) = outM b g y := by
  rw [outM_dy, echo_fix hg]

theorem outParam_echo (b) (hd : Echo p d) (ha : Echo p a) (hw : Echo p w) (y) :
    outParam b d a w (y + tx (shift p) 0) = outParam b d a w y := by
  rw [outParam_dy, echo_fix hd, echo_fix ha, echo_fix hw]

theorem outP_echo (b) (hg : Echo p g) (hd : Echo p d) (y) :
    outP b g d (y + tx (shift p) 0) = outP b g d y := by
  rw [outP_dy, echo_fix hg, echo_fix hd]

theorem outA_echo (b) (hg : Echo p g) (y) :
    outA b g (y + tx (shift p) 0) = outA b g y := by
  rw [outA_dy, echo_fix hg]

end

/-! ## Regularity -/

private theorem contDiffAt_invRad (b y) :
    ContDiffAt ℝ ∞ (fun z => (rad (putAt b z))⁻¹) y :=
  ((contDiffAt_rad (putAt_ne b y)).comp _ (contDiff_putAt b).contDiffAt).inv
    (rad_pos_iff.mpr (putAt_ne b y)).ne'

theorem contDiff_outX (b) : ContDiff ℝ ∞ (lensX (putAt b)) :=
  contDiff_iff_contDiffAt.mpr fun y => (contDiffAt_invRad b y).smul
    ((contDiff_putAt b).contDiffAt.jacmat (by simp))

theorem contDiff_outH (b) : ContDiff ℝ ∞ (lensH (putAt b)) :=
  contDiff_iff_contDiffAt.mpr fun y => (contDiffAt_invRad b y).smul
    (j2_cd (m := ∞) (contDiff_putAt b).contDiffAt le_rfl).snd

theorem met_det_of_sliced (h : Sliced (gout b g y)) :
    (met g (putAt b y)).det ≠ 0 := by
  have := h.det_ne
  rw [gout, det_pull, mul_ne_zero_iff] at this
  exact this.2

variable {k : ℕ∞ω} {ι : Type*} {l : Filter ι} {gn wn : ι → Fabric} {an cn dn : ι → VField}

private theorem fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X4 → E} (hk : k ≤ ∞) (y : X4) (hf : ContDiff ℝ ∞ f) :
    TendsCAt k l (fun _ => f) f y := (hf.of_le hk).contDiffAt.tendsCAt

theorem tendsCAt_gout (hk : k ≤ ∞)
    (hg : TendsCAt k l gn g (putAt b y)) :
    TendsCAt k l (fun n => gout b (gn n)) (gout b g) y :=
  ((fixed hk y (contDiff_putJac b)).prodMk
    ((fixed hk y (contDiff_putAt b)).andThen hg)).post
      (g := fun p : M × G => pull (mat p.2) p.1) (by unfold pull; smooth_at)

theorem tendsCAt_outU (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : TendsCAt k l gn g (putAt b y)) :
    TendsCAt k l (fun n => outU b (gn n)) (outU b g) y :=
  (tendsCAt_gout hk hg).post (encode_cd contDiffAt_id (sliced_entry h).ne')

theorem tendsCAt_outS (hk : k ≤ ∞)
    (hd : TendsCAt k l dn d (putAt b y))
    (ha : TendsCAt k l an a (putAt b y)) :
    TendsCAt k l (fun n => outS b (dn n) (an n)) (outS b d a) y :=
  (((fixed hk y (contDiff_outX b)).prodMk (fixed hk y (contDiff_outH b))).prodMk
    ((fixed hk y (contDiff_putAt b)).andThen (ha.prodMk hd))).post
      (pullS_cd contDiffAt_fst.fst contDiffAt_fst.snd
        (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.prodMk
          (contDiffAt_const (c := 0)))) (outX_det b y))

theorem tendsCAt_outStress (hk : k ≤ ∞)
    (hw : TendsCAt k l wn w (putAt b y)) :
    TendsCAt k l (fun n => lensStress (putAt b) (wn n)) (lensStress (putAt b) w) y :=
  ((fixed hk y (contDiff_outX b)).prodMk
    ((fixed hk y (contDiff_putAt b)).andThen hw)).post
      ((stressMat_cd (x := (lensX (putAt b) y, w (putAt b y)))
        contDiffAt_fst (outX_det b y)).matrix_mulVec contDiffAt_snd)

theorem tendsCAt_outCov (hk : k ≤ ∞)
    (hc : TendsCAt k l cn c (putAt b y)) :
    TendsCAt k l (fun n => lensCov (putAt b) (cn n)) (lensCov (putAt b) c) y :=
  ((fixed hk y (contDiff_outX b)).prodMk
    ((fixed hk y (contDiff_putAt b)).andThen hc)).post
      (contDiffAt_fst.matrix_transpose.matrix_mulVec contDiffAt_snd)

theorem tendsCAt_outL (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : TendsCAt k l gn g (putAt b y)) :
    TendsCAt k l (fun n => outL b (gn n)) (outL b g) y :=
  ((fixed hk y (contDiff_putJac b)).prodMk
    ((fixed hk y (contDiff_putAt b)).andThen hg)).post
      (coatMat_cd contDiffAt_fst contDiffAt_snd h)

theorem tendsCAt_outM (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : TendsCAt k l gn g (putAt b y)) :
    TendsCAt k l (fun n => outM b (gn n)) (outM b g) y :=
  ((fixed hk y (contDiff_outX b)).prodMk (tendsCAt_outU hk h hg)).post
    (feedMat_cd contDiffAt_fst contDiffAt_snd (outX_det b y) (good_outU h))

theorem tendsCAt_outParam (hk : k ≤ ∞)
    (hd : TendsCAt (k+1) l dn d (putAt b y))
    (ha : TendsCAt (k+1) l an a (putAt b y))
    (hw : TendsCAt k l wn w (putAt b y)) :
    TendsCAt k l (fun n => outParam b (dn n) (an n) (wn n)) (outParam b d a w) y := by
  have hk1 : k+1 ≤ ∞ := add_le_add_left hk 1
  simp only [show outParam b = _ from funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => outParam_eq ..]
  exact (tendsCAt_j1 (tendsCAt_outS hk1 hd ha)).prodMk
    (tendsCAt_fixed.prodMk ((tendsCAt_outStress hk hw).prodMk tendsCAt_fixed))

theorem tendsCAt_outP (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : TendsCAt (k+2) l gn g (putAt b y))
    (hd : TendsCAt (k+1) l dn d (putAt b y)) :
    TendsCAt k l (fun n => outP b (gn n) (dn n)) (outP b g d) y := by
  have he : k+1+1 = k+2 := add_assoc k 1 1
  have hk2 : k+2 ≤ ∞ := add_le_add_left hk 2
  have hx := putAt_ne b y
  have hs := met_det_of_sliced h
  have p := tendsCAt_outParam hk hd (tendsCAt_gau hx hs hd (he.symm ▸ hg)).neg
    (tendsCAt_grav hx hs hg)
  refine (p.prodMk (tendsCAt_j2 (tendsCAt_outU hk2 h hg))).post (g := form.lin) ?_
  apply ContDiffAt.of_le _ hk
  apply Form.smoothAt.lin
  apply form_smoothAt
  exact good_outU h

theorem tendsCAt_outA (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : TendsCAt k l gn g (putAt b y)) :
    TendsCAt k l (fun n => outA b (gn n)) (outA b g) y :=
  (tendsCAt_outU hk h hg).post (psym_cd contDiffAt_id (good_outU h))

theorem contDiffAt_gout (hk : k ≤ ∞)
    (hg : ContDiffAt ℝ k g (putAt b y)) :
    ContDiffAt ℝ k (gout b g) y :=
  (tendsCAt_gout (l := pure ()) hk hg.tendsCAt).contDiffAt

theorem contDiffAt_outU (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : ContDiffAt ℝ k g (putAt b y)) :
    ContDiffAt ℝ k (outU b g) y :=
  (tendsCAt_outU (l := pure ()) hk h hg.tendsCAt).contDiffAt

theorem contDiffAt_outS (hk : k ≤ ∞)
    (hd : ContDiffAt ℝ k d (putAt b y))
    (ha : ContDiffAt ℝ k a (putAt b y)) :
    ContDiffAt ℝ k (outS b d a) y :=
  (tendsCAt_outS (l := pure ()) hk hd.tendsCAt ha.tendsCAt).contDiffAt

theorem contDiffAt_outStress (hk : k ≤ ∞)
    (hw : ContDiffAt ℝ k w (putAt b y)) :
    ContDiffAt ℝ k (lensStress (putAt b) w) y :=
  (tendsCAt_outStress (l := pure ()) hk hw.tendsCAt).contDiffAt

theorem contDiffAt_outCov (hk : k ≤ ∞)
    (hc : ContDiffAt ℝ k c (putAt b y)) :
    ContDiffAt ℝ k (lensCov (putAt b) c) y :=
  (tendsCAt_outCov (l := pure ()) hk hc.tendsCAt).contDiffAt

theorem contDiffAt_outL (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : ContDiffAt ℝ k g (putAt b y)) :
    ContDiffAt ℝ k (outL b g) y :=
  (tendsCAt_outL (l := pure ()) hk h hg.tendsCAt).contDiffAt

theorem contDiffAt_outM (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : ContDiffAt ℝ k g (putAt b y)) :
    ContDiffAt ℝ k (outM b g) y :=
  (tendsCAt_outM (l := pure ()) hk h hg.tendsCAt).contDiffAt

theorem contDiffAt_outParam (hk : k ≤ ∞)
    (hd : ContDiffAt ℝ (k+1) d (putAt b y))
    (ha : ContDiffAt ℝ (k+1) a (putAt b y))
    (hw : ContDiffAt ℝ k w (putAt b y)) :
    ContDiffAt ℝ k (outParam b d a w) y :=
  (tendsCAt_outParam (l := pure ()) hk hd.tendsCAt ha.tendsCAt hw.tendsCAt).contDiffAt

theorem contDiffAt_outP (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : ContDiffAt ℝ (k+2) g (putAt b y))
    (hd : ContDiffAt ℝ (k+1) d (putAt b y)) :
    ContDiffAt ℝ k (outP b g d) y :=
  (tendsCAt_outP (l := pure ()) hk h hg.tendsCAt hd.tendsCAt).contDiffAt

theorem contDiffAt_outA (hk : k ≤ ∞) (h : Sliced (gout b g y))
    (hg : ContDiffAt ℝ k g (putAt b y)) :
    ContDiffAt ℝ k (outA b g) y :=
  (tendsCAt_outA (l := pure ()) hk h hg.tendsCAt).contDiffAt

/-! ## Collar partition -/

private theorem swatch_eq (hx : x ∈ port false) :
    swatch x = Real.smoothTransition (125 - 1000 * rad (sp (getAt false x))) :=
  Set.indicator_of_mem hx _

private theorem swatch_zero (hx : x ∉ zone false 0.127) : swatch x = 0 := by
  by_cases h : x ∈ port false
  · rw [swatch_eq h]
    have : ¬ rad (sp (getAt false x)) ≤ 0.127 := fun hr => hx (mem_zone.mpr ⟨h, hr⟩)
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [this])
  · exact Set.indicator_of_notMem h _

private theorem swatch_one (hx : x ∈ zone false 0.124) : swatch x = 1 := by
  obtain ⟨h, hr⟩ := mem_zone.mp hx
  rw [swatch_eq h]
  exact Real.smoothTransition.one_of_one_le (by linarith only [hr])

theorem tint_zero (hx : x ∉ zone b 0.127) : tint b x = 0 := by
  cases b
  · exact swatch_zero hx
  · rw [tint]
    by_cases hx' : x = 0
    · rw [hx', puncture_at_zero]
    rw [puncture_eq _ hx']
    obtain ⟨b, hb⟩ := zone_cover hx'
    cases b with
    | true => exact (hx (zone_mono _ (by norm_num) hb)).elim
    | false =>
      obtain ⟨y, -, rfl⟩ := hb
      change _ ∉ zone (!false) 0.127 at hx
      have hr := lt_of_not_ge (mt (zone_other (by constructor <;> norm_num)).mpr hx)
      rw [swatch_one, sub_self]
      exact putAt_mem_zone.mpr (hr.le.trans (by norm_num))

theorem tint_zone : Function.support (tint b) ⊆ zone b 0.127 :=
  fun _ hx => Classical.byContradiction fun h => hx (tint_zero h)

theorem tint_add (hx : x ≠ 0) : tint false x + tint true x = 1 := by
  rw [tint, tint, puncture_eq _ hx, add_sub_cancel]

theorem tint_other (hx : x ∈ zone b 0.122) : tint (!b) x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  apply tint_zero
  rw [zone_other (by constructor <;> norm_num), not_le]
  exact lt_of_le_of_lt hy (by norm_num)

theorem tint_one (hx : x ∈ zone b 0.122) : tint b x = 1 := by
  have hs : tint b x + tint (!b) x = 1 := by
    cases b
    · exact tint_add (zone_subset hx)
    · rw [add_comm]; exact tint_add (zone_subset hx)
  rwa [tint_other hx, add_zero] at hs

theorem tint_at_zero (b) : tint b 0 = 0 :=
  tint_zero fun h => zone_subset h rfl

theorem tint_nonneg (b x) : 0 ≤ tint b x := by
  have hs : 0 ≤ swatch x ∧ swatch x ≤ 1 := by
    by_cases h : x ∈ port false
    · rw [swatch_eq h]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [swatch, Set.indicator_of_notMem h]
      exact ⟨le_rfl, zero_le_one⟩
  cases b
  · exact hs.1
  · by_cases h : x = 0
    · rw [h, tint_at_zero]
    · rw [tint, puncture_eq _ h]
      exact sub_nonneg.mpr hs.2

theorem tint_dy (b x) (p : ℤ) : tint b (dy p x) = tint b x := by
  have hs : swatch (dy p x) = swatch x := by
    by_cases h : x ∈ zone false 0.127
    · rw [swatch_eq (zone_port h), swatch_eq (zone_port (dy_mem_zone.mpr h)),
        getAt_dy (zone_port h), sp_add, sp_tx, add_zero]
    · rw [swatch_zero h, swatch_zero (mt dy_mem_zone.mp h)]
  cases b
  · exact hs
  · by_cases h : x = 0
    · rw [(dy_eq_zero p).mpr h, h]
    · rw [tint, puncture_eq _ h, puncture_eq _ (mt (dy_eq_zero p).mp h), hs]

theorem tint_echo (p : ℕ) (b) : Echo p (tint b) := fun x => tint_dy b x p

private theorem contDiffAt_swatch (hx : x ≠ 0) : ContDiffAt ℝ ∞ swatch x := by
  by_cases h : x ∈ zone false 0.127
  · have hp := zone_port h
    by_cases he : sp (getAt false x) = 0
    · have hz : x ∈ zone false 0 := mem_zone.mpr ⟨hp, by rw [he, rad_zero]⟩
      apply contDiffAt_const (c := 1) |>.congr_of_eventuallyEq
      filter_upwards [zone_nhds (s := 0.124) hz (by norm_num)] using fun _ => swatch_one
    · have hr := (contDiffAt_rad (k := ∞) he).comp x
        (contDiff_sp.contDiffAt.comp x (contDiffAt_getAt hp))
      apply (Real.smoothTransition.contDiff.contDiffAt.comp x
        ((contDiffAt_const (c := 125)).sub ((contDiffAt_const (c := 1000)).mul hr))).congr_of_eventuallyEq
      filter_upwards [(isOpen_port _).mem_nhds hp] using fun _ => swatch_eq
  · apply contDiffAt_const (c := 0) |>.congr_of_eventuallyEq
    filter_upwards [(isOpen_diff_zone _ _).mem_nhds ⟨hx, h⟩] using fun _ hy => swatch_zero hy.2

theorem tint_isCd (b) : IsCd ∞ (tint b) := by
  cases b
  · exact ⟨tint_at_zero _, fun hx => contDiffAt_swatch hx⟩
  · exact isCd_puncture fun _ hx => contDiffAt_const.sub (contDiffAt_swatch hx)

/-! ## Damping -/

theorem amp_zone (hx : x ∈ zone b 0.122) (g α) :
    amp g α x = α • wick b g x := by
  have h₀ := tint_other hx
  unfold amp
  cases b <;> simp only [Bool.not_false, Bool.not_true] at h₀
  · rw [tint_one hx, h₀, one_smul, zero_smul, add_zero]
  · rw [tint_one hx, h₀, one_smul, zero_smul, zero_add]

theorem outS_amp (b g α a) (hy : rad (sp y) ≤ 0.122) :
    (outS b (amp g α) a y).2.1 = α • (-((gout b g y)⁻¹).col 0) := by
  let J := lensX (putAt b) y
  have h := outX_det b y
  have hp : 0 < Real.sqrt |J.det| := Real.sqrt_pos.2 (abs_pos.mpr h)
  change Real.sqrt |J.det| • (J⁻¹ *ᵥ amp g α (putAt b y)) = _
  rw [amp_zone (putAt_mem_zone.mpr hy), wick, getAt_putAt]
  rw [mulVec_smul, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    one_mulVec, smul_comm _ α, smul_inv_smul₀ hp.ne']

theorem amp_at_zero (g α) : amp g α 0 = 0 := by
  rw [amp, tint_at_zero, tint_at_zero, zero_smul, zero_smul, add_zero, smul_zero]

theorem amp_dy (x) (p : ℤ) (g α) :
    amp g α (dy p x) = amp (recenter p g) α x := by
  have e (b) :
      tint b (dy p x) • wick b g (dy p x) = tint b x • wick b (recenter p g) x := by
    rw [tint_dy]
    by_cases h : x ∈ zone b 0.127
    · rw [wick, wick, getAt_dy (zone_port h), outX_shift, gout_dy]
    · rw [tint_zero h, zero_smul, zero_smul]
  rw [amp, amp, e, e]

theorem amp_echo {p : ℕ} (hg : Echo p g) (α) : Echo p (amp g α) :=
  fun x => by rw [amp_dy, echo_fix hg]

private theorem wick_cd {p : M × M} (h : p.1.det ≠ 0) (hg : p.2.det ≠ 0) :
    ContDiffAt ℝ k
      (fun z => (Real.sqrt |z.1.det|)⁻¹ • (z.1 *ᵥ (-((z.2)⁻¹).col 0))) p := by
  unfold Matrix.col
  smooth_at
  · rw [show abs = fun x : ℝ => Real.sqrt (x^2) from
      funext fun _ => (Real.sqrt_sq_eq_abs _).symm]
    exact (contDiffAt_id.pow 2).sqrt (pow_ne_zero _ h)
  · exact (abs_pos.mpr h).ne'
  · exact (Real.sqrt_pos.2 (abs_pos.mpr h)).ne'
  · exact hg

theorem tendsCAt_wick (hk : k ≤ ∞) (hx : x ∈ port b)
    (h : Sliced (gout b g (getAt b x))) (hg : TendsCAt k l gn g x) :
    TendsCAt k l (fun n => wick b (gn n)) (wick b g) x := by
  let y := getAt b x
  have hg' : TendsCAt k l gn g (putAt b y) := (putAt_getAt hx).symm ▸ hg
  have hc := ((fixed hk y (contDiff_outX b)).prodMk (tendsCAt_gout hk hg')).post
    (wick_cd (p := (lensX (putAt b) y, _)) (outX_det b y) h.det_ne)
  exact ((contDiffAt_getAt hx).of_le hk).tendsCAt.andThen hc

theorem tendsCAt_amp {αn : ι → ℝ} {α : ℝ}
    (hk : k ≤ ∞) (hx : x ≠ 0) (h : outSlice g)
    (hg : TendsCAt k l gn g x) (hα : Tendsto αn l (𝓝 α)) :
    TendsCAt k l (fun n => amp (gn n) (αn n)) (amp g α) x := by
  have hw (b) : TendsCAt k l (fun n z => tint b z • wick b (gn n) z)
      (fun z => tint b z • wick b g z) x := by
    by_cases hb : x ∈ zone b 0.127
    · obtain ⟨hp, hr⟩ := mem_zone.mp hb
      exact (((tint_isCd b).contDiffAt hx).of_le hk).tendsCAt.smul
        (tendsCAt_wick hk hp (h b _ (hr.trans (by norm_num))) hg)
    · have ho : ∀ᶠ z in 𝓝 x, ∀ g', 0 = tint b z • wick b g' z := by
        filter_upwards [(isOpen_diff_zone _ _).mem_nhds ⟨hx, hb⟩] with z hz g'
        rw [tint_zero hz.2, zero_smul]
      exact tendsCAt_fixed.congr
        ((tendsto_snd.eventually ho).mono fun _ hz => hz _)
        (ho.mono fun _ hz => hz _)
  exact (tendsCAt_const hα).smul ((hw false).add (hw true))

theorem amp_isCd (hk : k ≤ ∞) (h : outSlice g) (hg : IsCd k g) (α) :
    IsCd k (amp g α) :=
  ⟨amp_at_zero .., fun hx =>
    (tendsCAt_amp (l := pure ()) hk hx h (hg.contDiffAt hx).tendsCAt
      tendsto_const_nhds).contDiffAt⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

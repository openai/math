module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Rechart of the expanding chamber

The interpolation in Xc1.1. After steering, stretch the E chamber radial coordinate
in a neck annulus, to keep the stop, margins, cap edge at fixed coordinate locations.
In particular, `Rechart.neck s` with `0 < s < 1` gives in new radius [0.15,0.204] an exact
linear zoom about 0.17 (old radius has slope s), leaving the cap and the overlap
unchanged.

`R.r`, `R.onE`, `R.onD`, `R.map` etc. map new coordinates to old. The last map is in physical
Cartesian coordinates on the punctured cylinder; thanks to the support choice it preserves
the physical time coordinate and is the identity near launch. `R.fabric g` pulls the metric
to new coordinates; `R.seed` acts on seeds for the rendering method (pulling the metric and
keeping the launch unchanged). Naturality and transfer theorems are developed in subsequent
modules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cyl
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise
sb_fix_matrix

/-- Radial rechart supported near the neck. -/
@[ext]
structure Rechart where
  r : ℝ → ℝ
  cd_r : ContDiff ℝ ∞ r
  deriv_r_pos : ∀ x, 0 < deriv r x
  r_left {x : ℝ} : x ≤ 0.145 → r x = x
  r_right {x : ℝ} : 0.205 ≤ x → r x = x

namespace Rechart
open SmoothBranching.Extensions
open scoped RealArith

variable (R : Rechart)

/-! ## Radial calculus -/

theorem strictMono_r : StrictMono R.r := strictMono_of_deriv_pos R.deriv_r_pos

theorem hasDerivAt_r (x : ℝ) : HasDerivAt R.r (deriv R.r x) x :=
  (R.cd_r.differentiable (by simp) x).hasDerivAt

@[simp] theorem r_zero : R.r 0 = 0 := R.r_left (by norm_num)

@[simp] theorem r_pos {x : ℝ} : 0 < R.r x ↔ 0 < x := by
  simpa using (R.strictMono_r.lt_iff_lt (a := 0) (b := x))

@[simp] theorem r_nonneg {x : ℝ} : 0 ≤ R.r x ↔ 0 ≤ x := by
  simpa using (R.strictMono_r.le_iff_le (a := 0) (b := x))

private theorem surjective_r : Function.Surjective R.r := fun x =>
  intermediate_value_univ (min 0.145 x) (max 0.205 x) R.cd_r.continuous
    (by
      rw [R.r_left (min_le_left ..), R.r_right (le_max_left ..)]
      exact ⟨min_le_right .., le_max_right ..⟩)

private def iso : ℝ ≃ₜ ℝ :=
  (R.strictMono_r.orderIsoOfSurjective _ R.surjective_r).toHomeomorph

private theorem cd_symm : ContDiff ℝ ∞ R.iso.symm :=
  R.iso.contDiff_symm_deriv (fun x => (R.deriv_r_pos x).ne') R.hasDerivAt_r R.cd_r

/-- Inverse rechart. -/
def symm : Rechart where
  r := R.iso.symm
  cd_r := R.cd_symm
  deriv_r_pos x := by
    have h := (R.hasDerivAt_r _).comp x
      (R.cd_symm.differentiable (by simp) x).hasDerivAt
    rw [show R.r ∘ R.iso.symm = id from funext R.iso.apply_symm_apply] at h
    exact pos_of_mul_pos_right
      ((h.unique (hasDerivAt_id x)).symm ▸ zero_lt_one) (R.deriv_r_pos _).le
  r_left hx := R.iso.injective ((R.iso.apply_symm_apply _).trans (R.r_left hx).symm)
  r_right hx := R.iso.injective ((R.iso.apply_symm_apply _).trans (R.r_right hx).symm)

@[simp] theorem r_symm_r (x : ℝ) : R.r (R.symm.r x) = x := R.iso.apply_symm_apply x

@[simp] theorem symm_r_r (x : ℝ) : R.symm.r (R.r x) = x := R.iso.symm_apply_apply x

@[simp] theorem symm_symm : R.symm.symm = R := by
  ext x
  exact R.symm.strictMono_r.injective ((R.symm.r_symm_r x).trans (R.symm_r_r x).symm)

/-! ## Neck stretch -/

open Real

private def flare (a b x : ℝ) : ℝ := x * smoothTransition ((x-a) * b)

private theorem cd_flare (a b : ℝ) : ContDiff ℝ ∞ (flare a b) :=
  contDiff_id.mul (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const))

private theorem flare_zero {a b x : ℝ} (h : (x-a) * b ≤ 0) : flare a b x = 0 := by
  rw [flare, smoothTransition.zero_of_nonpos h, mul_zero]

private theorem flare_one {a b x : ℝ} (h : 1 ≤ (x-a) * b) : flare a b x = x := by
  rw [flare, smoothTransition.one_of_one_le h, mul_one]

private theorem monotone_flare {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Monotone (flare a b) := by
  intro x y h
  rcases le_total y 0 with hy|hy
  · rw [flare_zero, flare_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy.trans ha)) hb
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.trans (hy.trans ha))) hb
  · exact mul_le_mul h (smoothTransition.monotone
      (mul_le_mul_of_nonneg_right (sub_le_sub_right h _) hb)) (smoothTransition.nonneg _) hy

/-- Identity offset about 0.17 outside the support; zero on the stretched region. -/
private def offset (x : ℝ) :=
  flare 0.0345 2000 (x-0.17) - flare 0.021 250 (0.17-x)

private theorem cd_offset : ContDiff ℝ ∞ offset :=
  ((cd_flare ..).comp (contDiff_id.sub contDiff_const)).sub
    ((cd_flare ..).comp (contDiff_const.sub contDiff_id))

private theorem monotone_offset : Monotone offset := fun _ _ h => sub_le_sub
  (monotone_flare (by norm_num) (by norm_num) (sub_le_sub_right h _))
  (monotone_flare (by norm_num) (by norm_num) (sub_le_sub_left h _))

private theorem offset_left {x : ℝ} (h : x ≤ 0.145) : offset x = x - 0.17 := by
  rw [offset, flare_zero, flare_one]
  · rarith
  · linarith only [h]
  · linarith only [h]

private theorem offset_right {x : ℝ} (h : 0.205 ≤ x) : offset x = x - 0.17 := by
  rw [offset, flare_one, flare_zero, sub_zero]
  · linarith only [h]
  · linarith only [h]

private theorem offset_eq {x : ℝ} (h : x ∈ Icc 0.149 0.2045) : offset x = 0 := by
  rw [offset, flare_zero, flare_zero, sub_zero]
  · linarith only [h.1]
  · linarith only [h.2]

private def stretch (s : ℝ) (hs : s ∈ Ioo 0 1) : Rechart where
  r x := 0.17 + s * (x-0.17) + (1-s) * offset x
  cd_r :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul cd_offset)
  deriv_r_pos x := by
    rw [((((hasDerivAt_id' x).sub_const (0.17 : ℝ)).const_mul s).const_add 0.17 |>.fun_add
      ((cd_offset.differentiable (by simp) x).hasDerivAt.const_mul (1-s))).deriv]
    rw [mul_one]
    exact add_pos_of_pos_of_nonneg hs.1
      (mul_nonneg (sub_nonneg.mpr hs.2.le) monotone_offset.deriv_nonneg)
  r_left h := by rw [offset_left h]; rarith
  r_right h := by rw [offset_right h]; rarith

instance : Inhabited Rechart := ⟨{
  r := id
  cd_r := contDiff_id
  deriv_r_pos := by simp
  r_left _ := rfl
  r_right _ := rfl
}⟩

open Classical in
/-- Stretch the neck with slope `s ∈ Ioo 0 1`. (Junk rechart otherwise.) -/
def neck (s : ℝ) : Rechart :=
  if h : s ∈ Ioo 0 1 then stretch s h else default

variable {s x : ℝ}

private theorem neck_eq {s : ℝ} (h : s ∈ Ioo 0 1) (x : ℝ) :
    (neck s).r x = 0.17 + s * (x - 0.17) + (1-s) * offset x := by rw [neck, dite_eq_left h]; rfl

theorem neck_r_nhds (hs : s ∈ Ioo 0 1) (hx : x ∈ Icc 0.15 0.204) :
    (neck s).r =ᶠ[𝓝 x] fun y => 0.17 + s * (y - 0.17) := by
  have l : 0.149 < x := by linarith only [hx.1]
  have r : x < 0.2045 := by linarith only [hx.2]
  filter_upwards [Icc_mem_nhds l r] with y hy
  rw [neck_eq hs, offset_eq hy, mul_zero, add_zero]

theorem neck_r (hs : s ∈ Ioo 0 1) (hx : x ∈ Icc 0.15 0.204) :
    (neck s).r x = 0.17 + s * (x - 0.17) :=
  (neck_r_nhds hs hx).self_of_nhds

theorem cd_neck_r (hs : s ∈ Ioo 0 1) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (neck z.1).r z.2) (s,x) := by
  let f : ℝ × ℝ → ℝ := fun z => 0.17 + z.1 * (z.2 - 0.17) + (1-z.1) * offset z.2
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_fst.mul (contDiff_snd.sub contDiff_const))).add
      ((contDiff_const.sub contDiff_fst).mul (cd_offset.comp contDiff_snd))
  refine hf.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hs)] with z hz
  exact neck_eq hz _

/-! ## Spatial change in E coordinates -/

section Space
variable {u : V 3}

/-- Send a new space coordinate to the corresponding old coordinate. -/
@[expose] def space (u : V 3) : V 3 := R.r (rad u) • dir u

theorem space_left (hu : rad u ≤ 0.145) : R.space u = u := by
  rw [space, R.r_left hu, rad_smul_dir]

theorem space_right (hu : 0.205 ≤ rad u) : R.space u = u := by
  rw [space, R.r_right hu, rad_smul_dir]

@[simp] theorem space_zero : R.space 0 = 0 := by simp [space]

@[simp] theorem rad_space (u : V 3) : rad (R.space u) = R.r (rad u) := by
  by_cases h : u = 0
  · simp [h]
  rw [space, rad_smul, rad_dir h, mul_one, abs_of_nonneg (R.r_nonneg.mpr (rad_nonneg _))]

@[simp] theorem dir_space (u : V 3) : dir (R.space u) = dir u := by
  by_cases h : u = 0
  · simp [h]
  rw [space, dir_smul (R.r_pos.mpr (rad_pos_iff.mpr h)), dir_dir]

theorem space_smul_unit (hx : 0 ≤ x) (hu : rad u = 1) :
    R.space (x • u) = R.r x • u := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  rw [space, rad_smul, abs_of_nonneg hx, hu, mul_one, dir_smul h, dir_eq hu]

@[simp] theorem space_symm_space (u : V 3) : R.space (R.symm.space u) = u := by
  rw [space, rad_space, r_symm_r, dir_space, rad_smul_dir]

@[simp] theorem symm_space_space (u : V 3) : R.symm.space (R.space u) = u := by
  rw [space, rad_space, symm_r_r, dir_space, rad_smul_dir]

@[simp] theorem space_eq_zero : R.space u = 0 ↔ u = 0 := by
  have hinj : Function.Injective R.space :=
    Function.LeftInverse.injective (g := R.symm.space) R.symm_space_space
  simpa only [space_zero] using hinj.eq_iff (a := u) (b := 0)

/-- Space-smoothness, including parameter dependence. -/
theorem cd_space_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → Rechart} {p : P}
    (hc : ∀ x, ContDiffAt ℝ ∞ (fun z : P × ℝ => (A z.1).r z.2) (p,x))
    (u : V 3) :
    ContDiffAt ℝ ∞ (fun z : P × V 3 => (A z.1).space z.2) (p,u) := by
  by_cases h : u = 0
  · have hc : Continuous (fun z : P × V 3 => rad z.2) := continuous_rad.comp continuous_snd
    refine contDiff_snd.contDiffAt.congr_of_eventuallyEq ?_
    have hu : rad u < 0.145 := by rw [h, rad_zero]; norm_num
    filter_upwards [hc.continuousAt.eventually (ge_mem_nhds hu)] with z hz
    exact (A z.1).space_left hz
  · exact ((hc (rad u)).comp (p,u)
      (contDiffAt_fst.prodMk ((contDiffAt_rad h).comp (p,u) contDiffAt_snd))).smul
      ((contDiffAt_dir h).comp (p,u) contDiffAt_snd)

theorem cd_space : ContDiff ℝ ∞ R.space :=
  contDiff_iff_contDiffAt.mpr fun u =>
    (cd_space_param (A := fun _ : ℝ => R) (p := 0)
      (fun _ => (R.cd_r.comp contDiff_snd).contDiffAt) u).comp u
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

end Space

theorem fderiv_space {u : V 3} (hu : u ≠ 0) (v : V 3) :
    fderiv ℝ R.space u v =
      (deriv R.r (rad u) * (dir u ⬝ᵥ v)) • dir u +
      (R.r (rad u) / rad u) • (v - (dir u ⬝ᵥ v) • dir u) := by
  have h := ((R.hasDerivAt_r _).hasFDerivAt.comp u
    (differentiableAt_rad hu).hasFDerivAt).smul (differentiableAt_dir hu).hasFDerivAt
  change HasFDerivAt R.space _ u at h
  rw [h.fderiv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    fderiv_dir hu, fderiv_rad hu, smul_smul, div_eq_mul_inv,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul,
    mul_comm _ (deriv _ _), add_comm]

/-! ## Map in E coordinates -/

variable {z : V 4}

@[expose] def onE (z : V 4) : V 4 := tx (z 0) (R.space (sp z))

@[simp] theorem onE_time (z : V 4) : R.onE z 0 = z 0 := by rw [onE, tx_zero]

@[simp] theorem sp_onE (z : V 4) : sp (R.onE z) = R.space (sp z) := by rw [onE, sp_tx]

theorem onE_left (hz : rad (sp z) ≤ 0.145) : R.onE z = z := by
  rw [onE, R.space_left hz, tx_sp]

theorem onE_right (hz : 0.205 ≤ rad (sp z)) : R.onE z = z := by
  rw [onE, R.space_right hz, tx_sp]

@[simp] theorem onE_symm_onE (z : V 4) : R.onE (R.symm.onE z) = z := by
  rw [onE, onE_time, sp_onE, space_symm_space, tx_sp]

@[simp] theorem symm_onE_onE (z : V 4) : R.symm.onE (R.onE z) = z := by
  rw [onE, onE_time, sp_onE, symm_space_space, tx_sp]

theorem cd_onE : ContDiff ℝ ∞ R.onE :=
  (contDiff_apply ℝ ℝ 0).tx (R.cd_space.comp contDiff_sp)

theorem fderiv_onE (z v : V 4) :
    fderiv ℝ R.onE z v = tx (v 0) (fderiv ℝ R.space (sp z) (sp v)) := by
  have hs := (R.cd_space.differentiable (by simp) (sp z)).hasFDerivAt.comp z
    (spCLM 3).hasFDerivAt
  have he := (txCLE 3).hasFDerivAt.comp z
    ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.prodMk hs)
  change HasFDerivAt R.onE _ z at he
  rw [he.fderiv]
  rfl

/-! ## Physical rechart -/

open Classical in
/-- Physical map from the new chart to the old, a diffeomorphism on
the punctured cylinder. -/
def map (z : V 4) : V 4 :=
  if z ∈ domI then ofE (R.onE (toE z)) else z

theorem map_ofE (z : V 4) : R.map (ofE z) = ofE (R.onE z) := by
  rw [map, ite_eq_left (ofE_mem z), toE_ofE]

theorem map_domI (h : z ∈ domI) : R.map z = ofE (R.onE (toE z)) := by
  rw [map, ite_eq_left h]

theorem map_out (h : z ∉ domI) : R.map z = z := by rw [map, ite_eq_right h]

@[simp] theorem map_zero : R.map 0 = 0 := R.map_out fun h => domI_subset_X h rfl

@[simp] theorem symm_map_map (z : V 4) : R.symm.map (R.map z) = z := by
  by_cases h : z ∈ domI
  · rw [map_domI _ h, map_ofE, symm_onE_onE, ofE_toE h]
  · rw [map_out _ h, map_out _ h]

@[simp] theorem map_symm_map (z : V 4) : R.map (R.symm.map z) = z := by
  simpa only [symm_symm] using R.symm.symm_map_map z

theorem injective_map : Function.Injective R.map :=
  Function.LeftInverse.injective R.symm_map_map

@[simp] theorem map_eq_zero : R.map z = 0 ↔ z = 0 := by
  simpa only [map_zero] using R.injective_map.eq_iff (a := z) (b := 0)

theorem map_ne_zero (h : z ≠ 0) : R.map z ≠ 0 := R.map_eq_zero.not.mpr h

@[simp] theorem map_mem_domI : R.map z ∈ domI ↔ z ∈ domI := by
  by_cases h : z ∈ domI
  · rw [map_domI _ h]
    exact iff_of_true (ofE_mem _) h
  · rw [map_out _ h]

theorem toE_map (h : z ∈ domI) : toE (R.map z) = R.onE (toE z) := by
  rw [map_domI _ h, toE_ofE]

open World

private theorem half : radiusAt (1/2) ≤ 0.14 :=
  radiusAt_half.le.trans (by norm_num)

private theorem half' : radiusAt (1/2) ≤ 0.145 := half.trans (by norm_num)

@[simp] theorem map_time (z : V 4) : R.map z 0 = z 0 := by
  by_cases h : z ∈ domI
  · obtain ⟨u, rfl⟩ : z ∈ range ofE := ⟨_, ofE_toE h⟩
    rw [map_ofE]
    rcases le_total (rad (sp u)) 0.145 with h|h
    · rw [onE_left _ h]
    · have h' : 0.145 ≤ rad (sp (R.onE u)) := by
        simpa only [sp_onE, rad_space, R.r_left le_rfl] using R.strictMono_r.monotone h
      rw [ofE_time (half'.trans h'), ofE_time (half'.trans h), onE_time]
  · rw [map_out _ h]

theorem map_left (h : lat z ≤ cut 0.145) : R.map z = z := by
  by_cases hz : z ∈ domI
  · obtain ⟨u, rfl⟩ : z ∈ range ofE := ⟨_, ofE_toE hz⟩
    rw [map_ofE, onE_left _ ((lat_ofE_le half').mp h)]
  · exact R.map_out hz

theorem map_right (h : cut 0.205 ≤ lat z) : R.map z = z := by
  by_cases hz : z ∈ domI
  · obtain ⟨u, rfl⟩ : z ∈ range ofE := ⟨_, ofE_toE hz⟩
    rw [map_ofE, onE_right _ ((le_lat_ofE (half.trans (by norm_num))).mp h)]
  · exact R.map_out hz

variable {b : ℝ}

theorem r_lower (hb : 0.14 ≤ b) : 0.14 ≤ R.r b :=
  (R.r_left (by norm_num : (0.14 : ℝ) ≤ 0.145)).ge.trans (R.strictMono_r.monotone hb)

private theorem lat_out (hz : z ∉ domI) (h : z ≠ 0) : 1 ≤ lat z :=
  not_lt.mp fun hl => hz (mem_domI_of_lat h hl)

theorem lat_map_le (hb : 0.14 ≤ b) :
    lat (R.map z) ≤ cut (R.r b) ↔ lat z ≤ cut b := by
  by_cases h : z ∈ domI
  · obtain ⟨u, rfl⟩ : z ∈ range ofE := ⟨_, ofE_toE h⟩
    rw [map_ofE, lat_ofE_le (half.trans (R.r_lower hb)), lat_ofE_le (half.trans hb),
      sp_onE, rad_space, R.strictMono_r.le_iff_le]
  rw [map_out _ h]
  by_cases hz : z = 0
  · rw [hz, lat, Pi.zero_apply, zero_div]
    exact iff_of_true (cut_pos _).le (cut_pos _).le
  · have bp : 0 < b := lt_of_lt_of_le (by norm_num) hb
    exact iff_of_false ((cut_lt_one (R.r_pos.mpr bp)).trans_le (lat_out h hz)).not_ge
      ((cut_lt_one bp).trans_le (lat_out h hz)).not_ge

theorem le_lat_map (hb : 0.14 ≤ b) :
    cut (R.r b) ≤ lat (R.map z) ↔ cut b ≤ lat z := by
  by_cases h : z ∈ domI
  · obtain ⟨u, rfl⟩ : z ∈ range ofE := ⟨_, ofE_toE h⟩
    rw [map_ofE, le_lat_ofE (half.trans (R.r_lower hb)), le_lat_ofE (half.trans hb),
      sp_onE, rad_space, R.strictMono_r.le_iff_le]
  rw [map_out _ h]
  by_cases hz : z = 0
  · rw [hz, lat, Pi.zero_apply, zero_div]
    exact iff_of_false (cut_pos _).not_ge (cut_pos _).not_ge
  · have bp : 0 < b := lt_of_lt_of_le (by norm_num) hb
    exact iff_of_true ((cut_lt_one (R.r_pos.mpr bp)).le.trans (lat_out h hz))
      ((cut_lt_one bp).le.trans (lat_out h hz))

theorem onE_tx (t : ℝ) (u : V 3) : R.onE (tx t u) = tx t (R.space u) := by
  rw [onE, tx_zero, sp_tx]

theorem map_pos_smul {a : ℝ} (ha : 0 < a) (z : V 4) : R.map (a • z) = a • R.map z := by
  by_cases h : z ∈ domI
  · obtain ⟨u, rfl⟩ : z ∈ range ofE := ⟨_, ofE_toE h⟩
    rw [← tx_sp u, ← exp_log ha, ← ofE_shift, map_ofE, map_ofE,
      onE_tx, onE_tx, ofE_shift]
  rw [R.map_out h]
  by_cases hz : z = 0
  · simp [hz]
  apply R.map_right
  rw [lat_smul ha]
  exact (cut_lt_one (by norm_num)).le.trans (lat_out h hz)

theorem cd_map_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : P → Rechart} {p : P}
    (hc : ∀ x, ContDiffAt ℝ ∞ (fun z : P × ℝ => (A z.1).r z.2) (p,x))
    (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : P × V 4 => (A u.1).map u.2) (p,z) := by
  by_cases h : z ∈ domI
  · have hc₁ : ContDiffAt ℝ ∞ (fun u : P × V 4 => toE u.2) (p,z) :=
      (contDiffAt_toE h).comp (f := Prod.snd) (p,z) contDiffAt_snd
    have hs := (cd_space_param hc (sp (toE z))).comp (p,z)
      (contDiffAt_fst.prodMk hc₁.sp)
    have hc₂ : ContDiffAt ℝ ∞ (fun u : P × V 4 => (A u.1).onE (toE u.2)) (p,z) :=
      ((contDiff_apply ℝ ℝ 0).comp_contDiffAt _ hc₁).tx hs
    refine (contDiff_ofE.comp_contDiffAt _ hc₂).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_domI.mem_nhds h)] with u hu
    exact (A u.1).map_domI hu
  · have hcut : cut 0.205 < lat z :=
      (cut_lt_one (by norm_num)).trans_le (lat_out h hz)
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      ((contDiffAt_lat (k := 0) hz).continuousAt.eventually (le_mem_nhds hcut))] with u hu
    exact (A u.1).map_right hu

theorem cd_neck_map (hs : s ∈ Ioo 0 1) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : ℝ × V 4 => (neck u.1).map u.2) (s,z) :=
  cd_map_param (A := neck) (cd_neck_r hs) hz

theorem cd_map (hz : z ≠ 0) : ContDiffAt ℝ ∞ R.map z :=
  (cd_map_param (A := fun _ : ℝ => R) (p := 0)
    (fun _ => (R.cd_r.comp contDiff_snd).contDiffAt) hz).comp z
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

/-! ## Map in D -/

@[expose] def disk (u : V 3) : V 3 := toDisk (R.space (ofDisk u))

@[expose] def onD (z : V 4) : V 4 := tx (z 0) (R.disk (sp z))

@[simp] theorem onD_time (z : V 4) : R.onD z 0 = z 0 := by rw [onD, tx_zero]

@[simp] theorem sp_onD (z : V 4) : sp (R.onD z) = R.disk (sp z) := by rw [onD, sp_tx]

@[simp] theorem disk_symm_disk (u : V 3) : R.disk (R.symm.disk u) = u := by
  simp only [disk, ofDisk_toDisk, space_symm_space, toDisk_ofDisk]

@[simp] theorem symm_disk_disk (u : V 3) : R.symm.disk (R.disk u) = u := by
  simp only [disk, ofDisk_toDisk, symm_space_space, toDisk_ofDisk]

theorem onD_tx (t : ℝ) (u : V 3) : R.onD (tx t u) = tx t (R.disk u) := by
  rw [onD, tx_zero, sp_tx]

theorem map_ofD (z : V 4) : R.map (ofD z) = ofD (R.onD z) := by
  obtain ⟨t,u,h⟩ : ∃ t u, z = tx t u := ⟨_, _, (tx_sp z).symm⟩
  subst z
  rw [onD_tx, disk]
  rcases le_total (rad (ofDisk u)) 0.145 with hr | hr
  · rw [R.space_left hr, toDisk_ofDisk]
    by_cases hu : u = 0
    · apply R.map_right
      rw [hu, ofD_axis, lat_axis_pos (exp_pos _)]
      exact (cut_lt_one (by norm_num)).le
    apply R.map_left
    rwa [ofD_eq_ofI t hu, lat_ofI_le half', sp_tx]
  · have h : ofD (tx t u) = ofE (tx t (ofDisk u)) := by
      rw [ofE_tx t ((show (1:ℝ) / 32 ≤ 0.145 by norm_num).trans hr), toDisk_ofDisk]
    rw [h, map_ofE, onE_tx]
    apply ofE_tx
    rw [rad_space]
    exact (show (1:ℝ) / 32 ≤ 0.14 by norm_num).trans (R.r_lower
      (le_trans (by norm_num : (0.14 : ℝ) ≤ 0.145) hr))

theorem cd_onD : ContDiff ℝ ∞ R.onD := by
  have e : R.onD = toD ∘ R.map ∘ ofD :=
    funext fun z => by rw [Function.comp_apply, Function.comp_apply, map_ofD, toD_ofD]
  rw [e]
  refine contDiff_iff_contDiffAt.mpr fun z =>
    (contDiffAt_toD ?_).comp z ((R.cd_map (ofD_ne z)).comp z contDiff_ofD.contDiffAt)
  rw [Function.comp_apply, map_ofD]
  exact ofD_mem _

theorem cd_disk : ContDiff ℝ ∞ R.disk := by
  have e : R.disk = fun u => sp (R.onD (tx 0 u)) := funext fun u => by rw [sp_onD, sp_tx]
  rw [e]
  exact (R.cd_onD.comp (contDiff_const.tx contDiff_id)).sp

/-! ## Action on metrics -/

/-- Pullback, same normalization in physical Cartesian coordinates. -/
@[irreducible] def fabric (g : Fabric) : Fabric :=
  fun z => EAlg.ten (pull (met g (R.map z)) (jacmat R.map z))

theorem met_fabric (g : Fabric) (z : V 4) :
    met (R.fabric g) z = pull (met g (R.map z)) (jacmat R.map z) := by
  rw [met, fabric]
  exact EAlg.mat_ten_of_isSymm ((met_symm g _).pull _)

/-- The same launch is used; the coordinate change fixes an open neighborhood
of the entire launch on the punctured cylinder. -/
@[expose] def seed (a : Render.Seed) : Render.Seed := (R.fabric a.1, a.2)

end Rechart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Clasp

open Set Filter
open scoped Real Topology

/-! ## Clasp radial and height profiles -/

section

/-!
We use two opposite clasp arcs, parametrized by their signed sine coordinate.
This will serve as a height coordinate for a simple explicit isotopy as well as
for exhibiting and controlling a spanning disk.
-/

@[fun_prop] theorem continuous_sn : Continuous sn := by unfold sn; fun_prop
@[fun_prop] theorem continuous_cs : Continuous cs := by unfold cs; fun_prop

@[fun_prop] theorem gAt_sn {z : ℝ} : GevreyAt sn z := by unfold sn; fun_prop
@[fun_prop] theorem gAt_cs {z : ℝ} : GevreyAt cs z := by unfold cs; fun_prop

theorem abs_sn (z) : |sn z| ≤ 1 := Real.abs_sin_le_one _
theorem abs_cs (z) : |cs z| ≤ 1 := Real.abs_cos_le_one _

theorem hasDerivAt_sn (z) : HasDerivAt sn (2 * π * cs z) z := by
  unfold sn cs
  simpa [mul_comm] using ((hasDerivAt_id' z).const_mul (2 * π)).sin

/-- Active interval in the signed sine coordinate. -/
abbrev active : Set ℝ := Icc 0.20 0.25
/-- Interval on which the radius has controlled slope for packing. -/
abbrev plateau : Set ℝ := Icc 0.18 0.27
/-- Support interval for all modifications in the page diffeomorphism. -/
abbrev strip : Set ℝ := Icc 0.15 0.30
abbrev collar : Set ℝ := Ioo 0.10 0.35

theorem active_plateau : active ⊆ plateau := Icc_subset_Icc (by norm_num) (by norm_num)
theorem plateau_strip : plateau ⊆ strip := Icc_subset_Icc (by norm_num) (by norm_num)
theorem active_strip : active ⊆ strip := active_plateau.trans plateau_strip
theorem strip_collar : strip ⊆ collar :=
  Icc_subset_Ioo (by norm_num) (by norm_num)
theorem active_collar : active ⊆ collar := active_strip.trans strip_collar

variable {z σ r : ℝ}

def coord (z : ℝ) := if 0 ≤ cs z then sn z else -sn z

/-- The two branches (either convention at endpoints works). -/
structure Branch (σ z : ℝ) : Prop where
  sign : |σ| = 1
  nonneg : 0 ≤ σ * cs z
  coord_eq : coord z = σ * sn z

theorem abs_coord (z) : |coord z| = |sn z| := by unfold coord; split <;> simp

theorem Same.coord_eq {x y} (h : Same x y) : coord x = coord y := by
  unfold coord
  rw [h.sin, h.cos]

theorem branch (z) : ∃ σ, Branch σ z := by
  by_cases h : 0 ≤ cs z
  · exact ⟨1, by simp, by simpa, by simp [coord, h]⟩
  · exact ⟨-1, by simp, by simpa using (not_le.mp h).le, by simp [coord, h]⟩

theorem sign_sq (h : |σ| = 1) : σ ^ 2 = 1 := by rw [← sq_abs, h]; norm_num

theorem branch_of_pos (h : |σ| = 1) (hc : 0 < σ * cs z) : Branch σ z := by
  refine ⟨h, hc.le, ?_⟩
  rcases sign_cases h with rfl | rfl
  · simp [coord, show 0 ≤ cs z by linarith]
  · simp [coord, show ¬ 0 ≤ cs z by linarith]

theorem Branch.sn_eq (h : Branch σ z) : sn z = σ * coord z := by
  rw [h.coord_eq, ← mul_assoc, ← sq, sign_sq h.sign, one_mul]

theorem sq_coord (z) : coord z ^ 2 = sn z ^ 2 := by rw [← sq_abs, abs_coord, sq_abs]

theorem Branch.cs_sq (h : Branch σ z) : (σ * cs z) ^ 2 = 1 - coord z ^ 2 := by
  rw [mul_pow, sign_sq h.sign, one_mul, sq_coord]
  linarith [unit z]

theorem Branch.cs_ge (h : Branch σ z) (hz : |coord z| ≤ 0.35) : 0.9 ≤ σ * cs z := by
  apply le_of_sq_le_sq _ h.nonneg
  rw [h.cs_sq]
  linarith [sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2]

theorem abs_of_mem_collar (h : r ∈ collar) : |r| ≤ 0.35 :=
  abs_le.mpr ⟨by linarith [h.1], h.2.le⟩

theorem Branch.eventually (h : Branch σ z) (hz : |coord z| ≤ 0.35) :
    ∀ᶠ x in 𝓝 z, Branch σ x := by
  filter_upwards [continuousAt_const.eventually_lt
    (continuousAt_const.mul continuous_cs.continuousAt)
    (show 0 < σ * cs z from lt_of_lt_of_le (by norm_num) (h.cs_ge hz))]
    with x hx using branch_of_pos h.sign hx

theorem continuousAt_coord (hz : |coord z| ≤ 0.35) : ContinuousAt coord z := by
  obtain ⟨σ, h⟩ := branch z
  exact (continuousAt_const.mul continuous_sn.continuousAt).congr
    ((h.eventually hz).mono fun _ hx => hx.coord_eq.symm)

theorem eventually_coord_not_strip (hz : coord z ∉ strip) :
    ∀ᶠ x in 𝓝 z, coord x ∉ strip := by
  by_cases h : |coord z| ≤ 0.35
  · exact continuousAt_coord h (isClosed_Icc.isOpen_compl.mem_nhds hz)
  rw [abs_coord] at h
  filter_upwards [continuousAt_const.eventually_lt continuous_sn.abs.continuousAt (not_le.mp h)]
    with x hx hmem
  rw [← abs_coord] at hx
  exact hx.not_ge (abs_of_mem_collar (strip_collar hmem))

def band (r : ℝ) : ℝ := step 0.15 0.18 r * (1 - step 0.27 0.30 r)

def scale (r : ℝ) := mix (band r) 1 (0.05 + 0.1 * r)

@[fun_prop] theorem gAt_scale : GevreyAt scale r := by unfold scale band; fun_prop

theorem scale_one (h : r ∉ strip) : scale r = 1 := by
  unfold scale band
  rcases not_and_or.mp h with h | h
  · rw [step_zero (by norm_num) (not_le.mp h).le]
    simp
  · rw [step_one (by norm_num) (not_le.mp h).le]
    simp

theorem scale_eq (h : r ∈ plateau) : scale r = 0.05 + 0.1 * r := by
  unfold scale band
  rw [step_one (by norm_num) h.1, step_zero (by norm_num) h.2]
  simp

theorem scale_strip (h : r ∈ strip) : scale r ∈ Icc (0.05 + 0.1 * r) 1 := by
  have ha := @step_mem 0.15 0.18 r
  have hb := @step_mem 0.27 0.30 r
  have h₁ : 0 ≤ band r := mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
  have h₂ : band r ≤ 1 := ProductBound.le_one ha.2 (sub_nonneg.mpr hb.2) (sub_le_self _ hb.1)
  have he : 0.05 + 0.1 * r ≤ 1 := by linarith [h.2]
  exact mix_mem (convex_Icc ..) ⟨h₁, h₂⟩ ⟨he, le_rfl⟩ ⟨le_rfl, he⟩

theorem scale_mem (r) : scale r ∈ Icc 0.05 1 := by
  by_cases h : r ∈ strip
  · exact ⟨le_trans (by linarith [h.1]) (scale_strip h).1, (scale_strip h).2⟩
  rw [scale_one h]
  constructor <;> norm_num

theorem scale_small (h : r ∈ active) : scale r ≤ 0.1 := by
  rw [scale_eq (active_plateau h)]
  linarith [h.2]

/-- Radius of the clasp curve before radial compression. -/
def radial (z : ℝ) := scale (coord z)

theorem radial_mem (z) : radial z ∈ Icc 0.05 1 := scale_mem _
theorem radial_pos (z) : 0 < radial z := lt_of_lt_of_le (by norm_num) (radial_mem z).1
theorem radial_one (h : coord z ∉ strip) : radial z = 1 := scale_one h

@[fun_prop] theorem gAt_radial : GevreyAt radial z := by
  by_cases hz : coord z ∈ strip
  · obtain ⟨σ, h⟩ := branch z
    have : GevreyAt coord z := (gevreyAt_const.mul gAt_sn).congr
      ((h.eventually (abs_of_mem_collar (strip_collar hz))).mono fun _ hx => hx.coord_eq)
    exact this.post gAt_scale
  exact gevreyAt_const.congr ((eventually_coord_not_strip hz).mono fun _ hx => radial_one hx)

theorem Same.radial_eq {x y} (h : Same x y) : radial x = radial y := congrArg scale h.coord_eq

@[simp] theorem coord_zero : coord 0 = 0 := by simp [coord]
theorem coord_zero_not_strip : coord 0 ∉ strip := by norm_num [strip]

@[simp] theorem radial_zero : radial 0 = 1 := radial_one coord_zero_not_strip

theorem eventually_radial : ∀ᶠ z in 𝓝 (0 : ℝ), radial z = 1 :=
  (eventually_coord_not_strip coord_zero_not_strip).mono fun _ hz => radial_one hz

/-- Gate away from sine zero. -/
def gate (z : ℝ) : ℝ := step (0.02 ^ 2) (0.05 ^ 2) (sn z ^ 2)

@[fun_prop] theorem gAt_gate : GevreyAt gate z := by unfold gate; fun_prop

theorem gate_mem (z) : gate z ∈ Icc 0 1 := step_mem

theorem Same.gate_eq {x y} (h : Same x y) : gate x = gate y := by unfold gate; rw [h.sin]

theorem gate_one (h : 0.05 ≤ |sn z|) : gate z = 1 :=
  step_one (by norm_num) (sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num)]))

theorem eventually_gate : ∀ᶠ z in 𝓝 (0 : ℝ), gate z = 0 := by
  filter_upwards [((continuous_sn.pow 2).continuousAt (x := 0)).eventually_lt
    continuousAt_const (show sn 0 ^ 2 < 0.02 ^ 2 by norm_num)]
    with z hz using step_zero (by norm_num) hz.le

/-- Tilt used to compare framings. -/
def tilt (z : ℝ) : ℝ :=
  gate z * (step 0 0.9 (cs z) - step 0 0.9 (-cs z))

@[fun_prop] theorem gAt_tilt : GevreyAt tilt z := by unfold tilt; fun_prop

theorem Same.tilt_eq {x y} (h : Same x y) : tilt x = tilt y := by
  unfold tilt; rw [h.cos, h.gate_eq]

@[simp] theorem tilt_zero : tilt 0 = 0 := by simp [tilt, eventually_gate.self_of_nhds]

theorem abs_tilt (z) : |tilt z| ≤ 1 := by
  have ha := @step_mem 0 0.9 (cs z)
  have hb := @step_mem 0 0.9 (-cs z)
  rw [tilt, abs_mul, abs_of_nonneg (gate_mem z).1]
  apply ProductBound.le_one (gate_mem z).2 (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

theorem tilt_sign (h : tilt z ≠ 0) : 0 < tilt z * cs z := by
  rcases lt_trichotomy (cs z) 0 with hc | hc | hc
  · have hn : tilt z ≤ 0 := by
      rw [tilt, step_zero (by norm_num) hc.le]
      exact mul_nonpos_of_nonneg_of_nonpos (gate_mem z).1 (sub_nonpos.mpr step_mem.1)
    exact mul_pos_of_neg_of_neg (hn.lt_of_ne h) hc
  · exact (h (by simp [tilt, hc])).elim
  · have hn : 0 ≤ tilt z := by
      rw [tilt, step_zero (by norm_num) (neg_nonpos.mpr hc.le), sub_zero]
      exact mul_nonneg (gate_mem z).1 step_mem.1
    exact mul_pos (hn.lt_of_ne h.symm) hc

theorem Branch.tilt_eq (h : Branch σ z) (hz : coord z ∈ collar) : tilt z = σ := by
  have hc := h.cs_ge (abs_of_mem_collar hz)
  have hs : 0.05 ≤ |sn z| := by
    rw [← abs_coord]
    exact le_trans (by linarith [hz.1]) (le_abs_self (coord z))
  rw [tilt, gate_one hs, one_mul]
  rcases sign_cases h.sign with rfl | rfl
  · rw [step_one (by norm_num) (by linarith), step_zero (by norm_num) (by linarith)]
    ring
  · rw [step_zero (by norm_num) (by linarith), step_one (by norm_num) (by linarith)]
    ring

/-- Height of the uncompressed disk above a boundary point. -/
def height (z : ℝ) := -0.05 * sn z

/-- A small deformation to make the transverse offset stationary near the mark. -/
def flatten (t z : ℝ) := height z * mix t 1 (gate z)

@[fun_prop] theorem gAt_height : GevreyAt height z := by unfold height; fun_prop

@[fun_prop] theorem gAt_flatten
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t z : E → ℝ} {x : E} (ht : GevreyAt t x) (hz : GevreyAt z x) :
    GevreyAt (fun y => flatten (t y) (z y)) x := by unfold flatten; fun_prop

theorem Same.height_eq {x y} (h : Same x y) : height x = height y := by
  unfold height; rw [h.sin]

theorem Same.flatten_eq {x y} (h : Same x y) (t) : flatten t x = flatten t y := by
  unfold flatten; rw [h.height_eq, h.gate_eq]

@[simp] theorem height_zero : height 0 = 0 := by simp [height]

@[simp] theorem flatten_start (z) : flatten 0 z = height z := by simp [flatten]

theorem eventually_flatten : ∀ᶠ z in 𝓝 (0 : ℝ), flatten 1 z = 0 := by
  filter_upwards [eventually_gate] with z hz
  simp [flatten, hz]

theorem flatten_eq_height (h : 0.05 ≤ |sn z|) (t) : flatten t z = height z := by
  simp [flatten, gate_one h]

theorem abs_flatten {t : ℝ} (ht : t ∈ Icc 0 1) (z) : |flatten t z| ≤ 0.05 := by
  have h := mix_mem (convex_Icc ..) ht (right_mem_Icc.mpr zero_le_one) (gate_mem z)
  rw [flatten, height, mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_mul,
    abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (by norm_num) (ProductBound.le_one (abs_sn _) h.1 h.2)

end

/-! ## Clasp angles and spacing -/

variable {x y z r σ : ℝ}

def angle (r : ℝ) : ℝ := Real.arcsin r / (2 * π)

@[fun_prop] theorem continuous_angle : Continuous angle :=
  Real.continuous_arcsin.div_const _

theorem collar_abs_lt (hr : r ∈ collar) : |r| < 1 :=
  (abs_of_mem_collar hr).trans_lt (by norm_num)

theorem gAt_angle (hr : |r| < 1) : GevreyAt angle r :=
  (contDiffAt_gevreyAt (Real.contDiffAt_arcsin (abs_lt.mp hr).1.ne' (abs_lt.mp hr).2.ne)).div_const _

theorem sn_angle (hr : r ∈ collar) : sn (angle r) = r := by
  rw [sn, angle, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨h, g⟩ := abs_lt.mp (collar_abs_lt hr)
  exact Real.sin_arcsin h.le g.le

theorem cs_angle_nonneg : 0 ≤ cs (angle r) := by
  rw [cs, angle, mul_div_cancel₀ _ (by positivity), Real.cos_arcsin]
  positivity

theorem coord_angle (hr : r ∈ collar) : coord (angle r) = r := by
  simp [coord, cs_angle_nonneg, sn_angle hr]

theorem branch_angle : Branch 1 (angle r) :=
  ⟨by simp, by simpa using (cs_angle_nonneg (r := r)), by simp [coord, cs_angle_nonneg]⟩

theorem cs_angle_ge (hr : r ∈ collar) : 0.9 ≤ cs (angle r) := by
  simpa using (branch_angle (r := r)).cs_ge (by rw [coord_angle hr]; exact abs_of_mem_collar hr)

theorem Branch.cs_angle (h : Branch σ z) (hz : coord z ∈ collar) :
    cs (angle (coord z)) = σ * cs z := by
  apply (sq_eq_sq₀ cs_angle_nonneg h.nonneg).mp
  rw [h.cs_sq]
  linear_combination unit (angle (coord z)) -
    (sn (angle (coord z)) + coord z) * sn_angle hz

theorem deriv_angle_pos (hr : r ∈ collar) : 0 < deriv angle r := by
  obtain ⟨h, g⟩ := abs_lt.mp (collar_abs_lt hr)
  unfold angle
  rw [((Real.hasDerivAt_arcsin h.ne' g.ne).div_const _).deriv]
  have : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  positivity

theorem cs_half (x) : cs (x + 1 / 2) = -cs x := by
  rw [cs, show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring, Real.cos_add_pi]; rfl

theorem sn_half (x) : sn (x + 1 / 2) = -sn x := by
  rw [sn, show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring, Real.sin_add_pi]; rfl

theorem angle_left : 0 < angle 0.20 :=
  div_pos (Real.arcsin_pos.mpr (by norm_num)) (by positivity)

theorem angle_gap : angle 0.20 < angle 0.25 :=
  div_lt_div_of_pos_right (Real.strictMonoOn_arcsin (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)) (by positivity)

theorem angle_right : angle 0.25 < 1 / 2 := by
  rw [angle, div_lt_iff₀ (by positivity)]
  linarith [Real.arcsin_le_pi_div_two 0.25, Real.pi_pos]

/-- A lift of degree one, increasing only on a short arc. -/
def ramp (x : ℝ) := (⌊x⌋ : ℝ) + step (angle 0.20) (angle 0.25) (Int.fract x)

theorem ramp_shift (x : ℝ) (k : ℤ) : ramp (x + k) = ramp x + k := by
  simp [ramp]
  ring

theorem ramp_cell (hx : x ∈ Ico (0 : ℝ) 1) :
    ramp x = step (angle 0.20) (angle 0.25) x := by
  have h : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr hx
  simp [ramp, Int.fract, h]

@[simp] theorem ramp_zero : ramp 0 = 0 := by
  rw [ramp_cell (by norm_num), step_zero angle_gap angle_left.le]

@[simp] theorem ramp_half : ramp (1 / 2) = 1 := by
  rw [ramp_cell (by constructor <;> norm_num), step_one angle_gap angle_right.le]

theorem ramp_extend (hx : x ∈ Ioo (-1 / 2) 1) :
    ramp x = step (angle 0.20) (angle 0.25) x := by
  rcases lt_or_ge x 0 with h | h
  · have e : ramp (x + 1) = ramp x + 1 := by simpa using ramp_shift x 1
    rw [ramp_cell ⟨by linarith [hx.1], by linarith⟩, step_one angle_gap
      (by linarith [hx.1, angle_right])] at e
    rw [step_zero angle_gap (h.trans angle_left).le]
    linarith
  exact ramp_cell ⟨h, hx.2⟩

@[fun_prop] theorem gAt_ramp : GevreyAt ramp x := by
  let k := ⌊x⌋
  have h : x - k ∈ Ioo (-1 / 2) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (Int.fract_nonneg x), Int.fract_lt_one x⟩
  refine (by fun_prop :
    GevreyAt (fun y => step (angle 0.20) (angle 0.25) (y - k) + k) x).congr ?_
  filter_upwards [(continuousAt_id.sub continuousAt_const).eventually
    (isOpen_Ioo.eventually_mem h)] with y hy
  rw [← ramp_extend (x := y - k) hy, ← ramp_shift, sub_add_cancel]

theorem ramp_mono : Monotone ramp := by
  intro x y h
  rcases (Int.floor_mono h).eq_or_lt with he | he
  · unfold ramp Int.fract
    rw [he]
    exact add_le_add le_rfl (step_mono angle_gap (by linarith))
  · refine (add_le_add le_rfl step_mem.2).trans ?_
    exact le_add_of_le_of_nonneg (by exact_mod_cast (show ⌊x⌋ + 1 ≤ ⌊y⌋ by omega))
      step_mem.1

theorem ramp_cases (x) : Same 0 (ramp x) ∨ (coord x ∈ active ∧ 0 < cs x) := by
  rcases le_or_gt (Int.fract x) (angle 0.20) with h | h
  · left; exact ⟨⌊x⌋, by simp [ramp, step_zero angle_gap h]⟩
  rcases le_or_gt (angle 0.25) (Int.fract x) with g | g
  · left; exact ⟨⌊x⌋ + 1, by simp [ramp, step_one angle_gap g]⟩
  right
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (0.20 : ℝ) ≤ 0.25)
    continuous_angle.continuousOn ⟨h.le, g.le⟩
  have hs : Same (angle r) x := ⟨⌊x⌋, by rw [he, Int.fract, sub_add_cancel]⟩
  rw [← hs.coord_eq, ← hs.cos, coord_angle (active_collar hr)]
  exact ⟨hr, by linarith [cs_angle_ge (active_collar hr)]⟩

def other (x : ℝ) := ramp (x + 1 / 2) - 1

@[simp] theorem other_zero : other 0 = 0 := by simp [other, -one_div]

theorem other_shift (x : ℝ) (k : ℤ) : other (x + k) = other x + k := by
  unfold other
  rw [add_right_comm, ramp_shift]
  ring

theorem other_mono : Monotone other :=
  fun _ _ h => sub_le_sub (ramp_mono (add_le_add h le_rfl)) le_rfl

theorem other_cases (x) : Same 0 (other x) ∨ (coord x ∈ active ∧ cs x < 0) := by
  rcases ramp_cases (x + 1 / 2) with ⟨k, h⟩ | ⟨h, g⟩
  · left; exact ⟨k - 1, by simp [other, h, -one_div]⟩
  right
  have gx : cs x < 0 := by rw [cs_half] at g; linarith
  exact ⟨by simpa [coord, g.le, not_le.mpr gx, sn_half, -one_div] using h, gx⟩

@[fun_prop] theorem gAt_other : GevreyAt other x := by unfold other; fun_prop

abbrev turns (m : ℕ) := 2 * m + 1

/-- Phase after putting in two clasps with `m` turns apiece. -/
def phase (m : ℕ) (x : ℝ) := x + m * (ramp x + other x)

/-- Angle for cancelling the frame twists. -/
def twist (m : ℕ) (x : ℝ) := m * (other x - ramp x)

@[fun_prop] theorem gAt_phase (m) : GevreyAt (phase m) x := by unfold phase; fun_prop
@[fun_prop] theorem gAt_twist (m) : GevreyAt (twist m) x := by unfold twist; fun_prop

@[simp] theorem phase_zero (m) : phase m 0 = 0 := by simp [phase]
@[simp] theorem twist_zero (m) : twist m 0 = 0 := by simp [twist]

theorem phase_shift (m) (x : ℝ) (k : ℤ) :
    phase m (x + k) = phase m x + turns m * k := by
  rw [phase, phase, ramp_shift, other_shift]
  unfold turns; push_cast; ring

theorem Same.phase_eq (h : Same x y) (m) : Same (phase m x) (phase m y) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨turns m * k, by rw [phase_shift]; push_cast; rfl⟩

theorem Same.twist_eq (h : Same x y) (m) : twist m x = twist m y := by
  obtain ⟨k, rfl⟩ := h
  simp [twist, ramp_shift, other_shift]

theorem phase_half (m) (x : ℝ) : Same (phase m x + 1 / 2) (phase m (x + 1 / 2)) := by
  refine ⟨m, ?_⟩
  have h : ramp (x + 1 / 2 + 1 / 2) = ramp x + 1 := by
    rw [show x + 1 / 2 + 1 / 2 = x + (1 : ℤ) by push_cast; ring, ramp_shift]; norm_num
  unfold phase other
  rw [h, Int.cast_natCast]
  ring

theorem off_active (m) (hx : coord x ∉ active) :
    Same x (phase m x) ∧ Same 0 (twist m x) := by
  obtain ⟨k, hk⟩ := (ramp_cases x).resolve_right (fun h => hx h.1)
  obtain ⟨l, hl⟩ := (other_cases x).resolve_right (fun h => hx h.1)
  constructor
  · exact ⟨m * (k + l), by simp [phase, hk, hl]⟩
  · exact ⟨m * (l - k), by simp [twist, hk, hl]⟩

theorem Branch.phase_twist (h : Branch σ z) (m) :
    Same (z - σ * twist m z) (phase m z) := by
  have hc := h.nonneg
  rcases sign_cases h.sign with rfl | rfl
  · obtain ⟨k, hk⟩ := (other_cases z).resolve_right (fun h => by linarith [h.2])
    exact ⟨m * (2 * k), by rw [phase, twist, hk]; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := (ramp_cases z).resolve_right (fun h => by linarith [h.2])
    exact ⟨m * (2 * k), by rw [phase, twist, hk]; push_cast; ring⟩

/-- Phase on the positive branch, in the signed sine coordinate. -/
def bend (m : ℕ) (r : ℝ) := phase m (angle r)

theorem Branch.phase_bend (h : Branch σ z) (hz : coord z ∈ collar) (m) :
    cs (phase m z) = σ * cs (bend m (coord z)) ∧
    sn (phase m z) = σ * sn (bend m (coord z)) := by
  unfold bend
  rcases sign_cases h.sign with rfl | rfl
  · have e : Same (angle (coord z)) z :=
      .of_trig (by rw [h.cs_angle hz, one_mul]) (by rw [sn_angle hz, h.coord_eq, one_mul])
    rw [(e.phase_eq m).cos, (e.phase_eq m).sin]
    simp
  · have e : Same (angle (coord z) + 1 / 2) z :=
      .of_trig (by rw [cs_half, h.cs_angle hz]; ring)
        (by rw [sn_half, sn_angle hz, h.coord_eq]; ring)
    have ee := (phase_half m _).trans (e.phase_eq m)
    rw [← ee.cos, ← ee.sin, cs_half, sn_half]
    simp

theorem bend_off_active (hr : r ∈ collar) (h : r ∉ active) (m) :
    Same (angle r) (bend m r) :=
  (off_active m (by rwa [coord_angle hr])).1

theorem gAt_bend (hr : r ∈ collar) (m) : GevreyAt (bend m) r :=
  (gAt_angle (collar_abs_lt hr)).post (gAt_phase m)

theorem phase_rising (m) : UniformRise 1 (phase m) := UniformRise.add_id fun _ _ h =>
  mul_le_mul_of_nonneg_left (add_le_add (ramp_mono h) (other_mono h)) (by positivity)

theorem deriv_phase_lower (m) (x) : 1 ≤ deriv (phase m) x :=
  (phase_rising m).le (gAt_phase m).differentiableAt.hasDerivAt

theorem deriv_phase_pos (m) (x) : 0 < deriv (phase m) x :=
  one_pos.trans_le (deriv_phase_lower m x)

theorem deriv_bend_pos (hr : r ∈ collar) (m) : 0 < deriv (bend m) r := by
  rw [show deriv (bend m) r = deriv (phase m) (angle r) * deriv angle r from
    ((gAt_phase m).differentiableAt.hasDerivAt.comp _
      (gAt_angle (collar_abs_lt hr)).differentiableAt.hasDerivAt).deriv]
  exact mul_pos (deriv_phase_pos _ _) (deriv_angle_pos hr)

/-- A spacing constant for the returns of the clasp angle. -/
structure Spacing (D : ℝ) : Prop where
  pos : 0 < D
  small : D ≤ 0.01
  sep : ∀ {m : ℕ} {x y : ℝ}, x ∈ strip → y ∈ strip → Same (bend m x) (bend m y) →
    turns m * |x - y| < D → x = y

theorem exists_spacing : ∃ D, Spacing D := by
  have h₁ : GevreyOn (bend 1) strip := fun _ hr => gAt_bend (strip_collar hr) 1
  obtain ⟨L, hL⟩ := h₁.contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc ..) isCompact_Icc
  refine ⟨1 / ((L : ℝ) + 100), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [L.coe_nonneg]
  intro m x y hx hy he h
  wlog hxy : y ≤ x generalizing x y
  · exact (this hy hx he.symm (by rwa [abs_sub_comm]) (le_of_not_ge hxy)).symm
  rw [lt_div_iff₀ (by positivity)] at h
  have hh : angle y ≤ angle x := by
    have hx' := abs_lt.mp (collar_abs_lt (strip_collar hx))
    have hy' := abs_lt.mp (collar_abs_lt (strip_collar hy))
    exact div_le_div_of_nonneg_right (Real.strictMonoOn_arcsin.monotoneOn
      ⟨hy'.1.le, hy'.2.le⟩ ⟨hx'.1.le, hx'.2.le⟩ hxy) (by positivity)
  have hm (n) : bend n y ≤ bend n x := (phase_rising n).strictMono.monotone hh
  suffices hsmall : |bend m x - bend m y| < 1 by
    have e := (phase_rising m).strictMono.injective (he.eq_of_lt_one hsmall)
    rw [← sn_angle (strip_collar hx), ← sn_angle (strip_collar hy), e]
  rw [abs_of_nonneg (sub_nonneg.mpr (hm m))]
  calc
    _ ≤ turns m * (bend 1 x - bend 1 y) := by
      unfold bend phase turns
      push_cast
      linear_combination (2 * (m : ℝ)) * hh + ((m : ℝ) + 1) * ramp_mono hh +
        ((m : ℝ) + 1) * other_mono hh
    _ ≤ turns m * ((L : ℝ) * |x - y|) := by
      have hl := hL.dist_le_mul x hx y hy
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm 1))] at hl
      gcongr
    _ < 1 := by
      linarith [show 0 ≤ (turns m : ℝ) * |x - y| by positivity]

theorem phase_surj (m) : Function.Surjective (phase m) :=
  (phase_rising m).surj (LocallyGevrey.continuous fun _ => gAt_phase m)

/-- Reparametrization making the phase linear. -/
def straighten (m : ℕ) (x : ℝ) := Function.invFun (phase m) (turns m * x)

@[simp] theorem phase_straighten (m) (x : ℝ) : phase m (straighten m x) = turns m * x :=
  Function.rightInverse_invFun (phase_surj m) _

theorem straighten_shift (m) (x : ℝ) (k : ℤ) :
    straighten m (x + k) = straighten m x + k := by
  apply (phase_rising m).strictMono.injective
  rw [phase_straighten, phase_shift, phase_straighten, mul_add]

@[simp] theorem straighten_zero (m) : straighten m 0 = 0 := by
  apply (phase_rising m).strictMono.injective
  simp

@[fun_prop] theorem gAt_straighten (m) : GevreyAt (straighten m) x := by
  refine (gevreyAt_const.mul gevreyAt_id).post ?_
  rw [← phase_straighten]
  apply (gAt_phase m).inverse
  · exact (phase_rising m).invertible (gAt_phase m).differentiableAt
  · exact .of_forall (Function.leftInverse_invFun (phase_rising m).strictMono.injective)

theorem deriv_straighten_mul (m) (x) :
    deriv (phase m) (straighten m x) * deriv (straighten m) x = turns m := by
  have h := (gAt_phase m).differentiableAt.hasDerivAt.comp x
    (gAt_straighten m).differentiableAt.hasDerivAt
  rw [show phase m ∘ straighten m = _ from funext (phase_straighten m)] at h
  rw [h.unique ((hasDerivAt_id' x).const_mul _), mul_one]

theorem deriv_straighten_pos (m) (x) : 0 < deriv (straighten m) x := by
  apply pos_of_mul_pos_right _ (deriv_phase_pos m (straighten m x)).le
  rw [deriv_straighten_mul]
  unfold turns; positivity

theorem deriv_straighten_upper (m) (x) : deriv (straighten m) x ≤ turns m := by
  rw [← deriv_straighten_mul m x]
  exact le_mul_of_one_le_left (deriv_straighten_pos m x).le (deriv_phase_lower ..)

def slide (m : ℕ) (t x : ℝ) : ℝ := mix t x (straighten m x)

@[simp] theorem slide_zero (m t) : slide m t 0 = 0 := by simp [slide]

theorem slide_shift (m t x) (k : ℤ) : slide m t (x + k) = slide m t x + k := by
  rw [slide, slide, straighten_shift, mix, mix]
  ring

@[fun_prop] theorem gAt_slide
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t z : E → ℝ} {x : E} (m) (ht : GevreyAt t x) (hz : GevreyAt z x) :
    GevreyAt (fun y => slide m (t y) (z y)) x := by unfold slide; fun_prop

theorem deriv_slide_pos (m) {t} (ht : t ∈ Icc (0 : ℝ) 1) (x) :
    0 < deriv (slide m t) x := by
  exact (hasDerivAt_mix (hasDerivAt_id' x)
    (gAt_straighten m).differentiableAt.hasDerivAt t).deriv.symm ▸
    mix_pos ht one_pos (deriv_straighten_pos ..)

theorem same_slide (m) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    Same (slide m t x) (slide m t y) ↔ Same x y := by
  have h := (strictMono_of_deriv_pos (deriv_slide_pos m ht)).injective
  unfold Same
  simp_rw [← slide_shift, h.eq_iff]

end VorticityPreparation.VortexWinding.Clasp

end

end OAI.MathematicalPhysics.NavierStokes

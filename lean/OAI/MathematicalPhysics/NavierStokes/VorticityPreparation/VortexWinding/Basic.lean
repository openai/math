module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CoordinatesForWinding
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.Analysis.AsymptoticField.Sequence
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition

/-! # Iterating a Single winding

Goals and notation. See Paper I, "Winding a tube and controlling its exterior".
Here a step winds the tube, while the whole chart grows by a constant dilation;
with suitable scale choices, costs besides principal rates are sub-power.

* `Single`: the data for iterating one model.
* `Single.Law`: basic equations and estimates up to a certain depth.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding

open Set

structure Single where
  /-- Degree factors (possibly unequal, for anisotropic lenses). -/
  d : ℕ
  e : ℕ
  /-- Extra contraction. -/
  b : ℝ
  /-- Scale growth. -/
  L : ℝ
  c : ℝ → R2
  motion : Motion
  /-- Forward rate at a point. -/
  flux : ℕ → R3 → ℝ
  backFlux : ℕ → R3 → ℝ

instance : Inhabited Single := ⟨⟨1, 1, 1, 1, 0, Motion.refl, 0, 0⟩⟩

namespace Single

variable (w : Single)

/-- Degree. -/
def m : ℝ := (w.d : ℝ) * w.e

/-- True linear scales in model coordinates (transverse and longitudinal). -/
def X (j : ℕ) := ((w.b * w.d) ^ j)⁻¹
def Y (j : ℕ) := ((w.b * w.e) ^ j)⁻¹
def Z (j : ℕ) := w.m ^ j

/-- One turn on lifted coordinates. -/
def turn := coil w.b w.d w.e w.c

def turns (j : ℕ) : R3 → R3 := w.turn^[j]

def chart (j : ℕ) (p : R3) : R3 := w.L ^ j • volumeCoordinates (w.turns j p)

/-- Roughly physical axes in the chart. -/
def axes (j : ℕ) (v : R3) : R3 :=
  matDiag ![(w.d : ℝ) ^ j, (w.e : ℝ) ^ j, (w.Z j)⁻¹] v

def step (j : ℕ) : Motion := w.motion.dilate (w.L ^ j)

/-- Prefix endpoint map (as constant motion). -/
def roll (j : ℕ) : Motion := rollPlain w.motion w.L j

structure Base : Prop where
  e_pos : 0 < w.e
  d_ge : 2 ≤ w.d
  e_le : w.e ≤ w.d
  b_ge : 100 ≤ w.b
  L_ge : 10 ≤ w.L
  scale : w.L ^ 3 = w.b ^ 2
  periodic : Function.Periodic w.c 1
  c_small (z : ℝ) : ‖w.c z‖ ≤ 3 / 10
  turn_endpoint : ∀ p ∈ ctube 1 1,
    w.motion 1 (volumeCoordinates p) = w.L • volumeCoordinates (w.turn p)

structure Law (J : ℕ) (P : ℝ) : Prop extends w.Base where
  one_le : 1 ≤ P
  J_le : (J : ℝ) ≤ P
  m_le : w.m ≤ P
  pow_b_le : w.b ^ J ≤ P
  pow_L_le : w.L ^ J ≤ P

  c_jet (k : ℕ) (z : ℝ) : JetBoundAt k 2 P⁻¹ w.c z P

  move (j : ℕ) : (w.step j).IsMove
  bound : ∀ j ≤ J, (w.step j).Bound P
  supp : ∀ j ≤ J, (w.step j).SupportedIn (Metric.ball 0 (4 * w.L ^ (j + 1)))
  chart_jet (k : ℕ) : ∀ j ≤ J, ∀ p ∈ ctube 1 1,
    JetBoundAt k 2 P⁻¹ (fun v => w.chart j (p + w.axes j v)) 0 P

  flux_zero (x : R3) : w.flux 0 x = 1
  flux_lo (j : ℕ) (x : R3) : w.flux j x * w.d ≤ w.flux (j + 1) x
  flux_hi (j : ℕ) (x : R3) : w.flux (j + 1) x ≤ w.flux j x * w.m
  active (j : ℕ) : ∀ p ∈ ctube 1 1, w.flux j (volumeCoordinates p) = w.m ^ j
  paired (j : ℕ) (x : R3) :
    w.flux j x * w.backFlux j x = w.m ^ j * (w.d : ℝ) ^ j

  warp : ∀ j ≤ J, ∀ t x,
    (w.roll j).Warp t x P (w.flux j x) (w.backFlux j x)
  cone : ∀ j ≤ J, ∀ t x, ∀ p ∈ ctube 1 1,
    (w.roll j).Cone t x (volumeCoordinates p) P (w.flux j x)

end Single

open Analysis.AsymptoticField

/-- A model and a depth matched to two transverse contraction requests `D` and `E`,
rounding both up (and retaining isotropy in the case of equal requests). -/
structure Single.Fit (w : Single) (J : ℕ) (P D E : ℝ) : Prop extends w.Law J P where
  J_pos : 0 < J
  d_pow : (w.d : ℝ) ^ J ∈ Icc D (P * D)
  e_pow : (w.e : ℝ) ^ J ∈ Icc E (P * E)
  aspect_pow (k : ℕ) (hk : 0 < k) : D ≤ E ^ k → w.d ≤ w.e ^ k

structure Single.FitSharp (w : Single) (J : ℕ) (P D E C : ℝ) : Prop extends w.Fit J P D E where
  slope (z : ℝ) : ‖deriv w.c z‖ ≤ C * w.m

namespace Single

variable (w : Single) (p : R3) (j : ℕ)

/-! ## The turns -/

@[simp] theorem X_zero : w.X 0 = 1 := by simp [X]
@[simp] theorem Y_zero : w.Y 0 = 1 := by simp [Y]
@[simp] theorem Z_zero : w.Z 0 = 1 := by simp [Z]

theorem X_add (j k : ℕ) : w.X (j + k) = w.X j * w.X k := by simp [X, pow_add, mul_comm]
theorem Y_add (j k : ℕ) : w.Y (j + k) = w.Y j * w.Y k := by simp [Y, pow_add, mul_comm]

theorem turn_fst : w.turn p 0 = w.X 1 * p 0 + w.c (p 2) 0 := by
  rw [turn, coil_fst, X, pow_one, div_eq_inv_mul]

theorem turn_snd : w.turn p 1 = w.Y 1 * p 1 + w.c (p 2) 1 := by
  rw [turn, coil_snd, Y, pow_one, div_eq_inv_mul]

theorem turn_thd : w.turn p 2 = w.m * p 2 := rfl

@[simp] theorem turns_zero : w.turns 0 p = p := rfl
@[simp] theorem turns_one : w.turns 1 p = w.turn p := rfl

theorem turns_succ : w.turns (j + 1) p = w.turn (w.turns j p) :=
  Function.iterate_succ_apply' ..

theorem turns_thd : w.turns j p 2 = w.m ^ j * p 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [turns_succ, turn_thd, ih, pow_succ', mul_assoc]

private theorem rec_sum (A : ℕ → ℝ) (A0 : A 0 = 1) (A1 : ∀ i, A (i + 1) = A i * A 1)
    (t c : ℕ → ℝ) (ht : ∀ i, t (i + 1) = A 1 * t i + c i) (j : ℕ) :
    t j = A j * t 0 + ∑ i ∈ Finset.range j, A (j - 1 - i) * c i := by
  induction j with
  | zero => simp [A0]
  | succ j ih =>
    rw [ht, ih, A1 j, mul_add, Finset.mul_sum, Finset.sum_range_succ, add_assoc,
      ← mul_assoc, mul_comm (A 1) (A j), Nat.add_sub_cancel, Nat.sub_self, A0, one_mul]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show j - i = j - 1 - i + 1 by omega, A1 (j - 1 - i), mul_comm _ (A 1), mul_assoc]

theorem turns_fst : w.turns j p 0 =
    w.X j * p 0 + ∑ i ∈ Finset.range j, w.X (j - 1 - i) * w.c (w.m ^ i * p 2) 0 :=
  rec_sum w.X w.X_zero (fun _ => w.X_add ..)
    (fun i => w.turns i p 0) (fun i => w.c (w.m ^ i * p 2) 0)
    (fun _ => by rw [turns_succ, turn_fst, turns_thd]) j

theorem turns_snd : w.turns j p 1 =
    w.Y j * p 1 + ∑ i ∈ Finset.range j, w.Y (j - 1 - i) * w.c (w.m ^ i * p 2) 1 :=
  rec_sum w.Y w.Y_zero (fun _ => w.Y_add ..)
    (fun i => w.turns i p 1) (fun i => w.c (w.m ^ i * p 2) 1)
    (fun _ => by rw [turns_succ, turn_snd, turns_thd]) j

@[simp] theorem axes_fst : w.axes j p 0 = (w.d : ℝ) ^ j * p 0 := rfl
@[simp] theorem axes_snd : w.axes j p 1 = (w.e : ℝ) ^ j * p 1 := rfl
@[simp] theorem axes_thd : w.axes j p 2 = (w.Z j)⁻¹ * p 2 := rfl
@[simp] theorem axes_zero : w.axes j 0 = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem chart_zero : w.chart 0 p = volumeCoordinates p := by simp [chart]

@[simp] theorem roll_zero : w.roll 0 = Motion.refl := rfl

theorem roll_succ : w.roll (j + 1) = (w.roll j).trans ((w.step j).freeze 1) := rfl

variable {w p}

namespace Base

variable (h : w.Base)
include h

theorem e_one : (1 : ℝ) ≤ w.e := by exact_mod_cast h.e_pos
theorem e_le_d : (w.e : ℝ) ≤ w.d := by exact_mod_cast h.e_le
theorem d_one : (1 : ℝ) ≤ w.d := h.e_one.trans h.e_le_d
theorem d_pos : 0 < w.d := h.e_pos.trans_le h.e_le

theorem d_le_m : (w.d : ℝ) ≤ w.m :=
  le_mul_of_one_le_right (zero_le_one.trans h.d_one) h.e_one

theorem m_one : 1 ≤ w.m := h.d_one.trans h.d_le_m
theorem m_pos : 0 < w.m := one_pos.trans_le h.m_one
theorem b_one : 1 ≤ w.b := (by norm_num : (1 : ℝ) ≤ 100).trans h.b_ge
theorem b_pos : 0 < w.b := one_pos.trans_le h.b_one
theorem L_one : 1 ≤ w.L := (by norm_num : (1 : ℝ) ≤ 10).trans h.L_ge
theorem L_pos : 0 < w.L := one_pos.trans_le h.L_one

theorem X_pos : 0 < w.X j :=
  inv_pos.mpr (pow_pos (mul_pos h.b_pos (one_pos.trans_le h.d_one)) _)
theorem Y_pos : 0 < w.Y j :=
  inv_pos.mpr (pow_pos (mul_pos h.b_pos (one_pos.trans_le h.e_one)) _)
theorem Z_one : 1 ≤ w.Z j := one_le_pow₀ h.m_one

theorem turn_half (hp : p ∈ ctube 1 1) : w.turn p ∈ tube (1 / 2) (1 / 2) :=
  coil_mem_tube h.b_ge h.d_pos h.e_pos h.c_small
    (ctube_subset_tube (by norm_num) (by norm_num) hp)

theorem turn_mem (hp : p ∈ ctube 1 1) : w.turn p ∈ ctube 1 1 :=
  tube_subset_ctube (tube_mono (by norm_num) (by norm_num) (h.turn_half hp))

theorem turns_mem (hp : p ∈ ctube 1 1) : w.turns j p ∈ ctube 1 1 := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [turns_succ]; exact h.turn_mem ih

theorem turns_half {j : ℕ} (hj : 0 < j) (hp : p ∈ ctube 1 1) :
    w.turns j p ∈ tube (1 / 2) (1 / 2) := by
  obtain _ | j := j
  · cases hj
  rw [turns_succ]
  exact h.turn_half (h.turns_mem _ hp)

theorem step_chart (hp : p ∈ ctube 1 1) :
    w.step j 1 (w.chart j p) = w.chart (j + 1) p := by
  have hL := (pow_pos h.L_pos j).ne'
  rw [chart, chart, step, Motion.dilate_apply _ hL, inv_smul_smul₀ hL,
    h.turn_endpoint _ (h.turns_mem j hp), smul_smul, pow_succ, turns_succ]

theorem roll_volumeCoordinates (t : ℝ) (hp : p ∈ ctube 1 1) :
    w.roll j t (volumeCoordinates p) = w.chart j p := by
  induction j with
  | zero => simp
  | succ j ih => rw [roll_succ, Motion.trans_apply, Motion.freeze_apply, ih, h.step_chart j hp]

end Base

namespace Law

variable {j J : ℕ} {P : ℝ} (h : w.Law J P)
include h

theorem d_pow_le_flux (j : ℕ) (x : R3) : (w.d : ℝ) ^ j ≤ w.flux j x := by
  induction j with
  | zero => rw [pow_zero, h.flux_zero]
  | succ j ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (h.flux_lo ..)

theorem flux_le (j : ℕ) (x : R3) : w.flux j x ≤ w.m ^ j := by
  induction j with
  | zero => rw [pow_zero, h.flux_zero]
  | succ j ih =>
    rw [pow_succ]
    exact (h.flux_hi ..).trans (mul_le_mul_of_nonneg_right ih h.m_pos.le)

theorem flux_one (j : ℕ) (x : R3) : 1 ≤ w.flux j x :=
  (one_le_pow₀ h.d_one).trans (h.d_pow_le_flux ..)

theorem flux_mono (x : R3) : Monotone (fun j => w.flux j x) :=
  monotone_nat_of_le_succ fun j => (le_mul_of_one_le_right
    (zero_le_one.trans (h.flux_one j x)) h.d_one).trans (h.flux_lo ..)

theorem d_pow_le_backFlux (j : ℕ) (x : R3) : (w.d : ℝ) ^ j ≤ w.backFlux j x := by
  apply le_of_mul_le_mul_left _ (one_pos.trans_le (h.flux_one j x))
  rw [h.paired]
  exact mul_le_mul_of_nonneg_right (h.flux_le ..) (by positivity)

theorem backFlux_le (j : ℕ) (x : R3) : w.backFlux j x ≤ w.m ^ j := by
  apply le_of_mul_le_mul_left _ (one_pos.trans_le (h.flux_one j x))
  rw [h.paired, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.d_pow_le_flux ..) (pow_nonneg h.m_pos.le _)

theorem backFlux_one (j : ℕ) (x : R3) : 1 ≤ w.backFlux j x :=
  (one_le_pow₀ h.d_one).trans (h.d_pow_le_backFlux ..)

theorem back_active (j : ℕ) (hp : p ∈ ctube 1 1) :
    w.backFlux j (volumeCoordinates p) = (w.d : ℝ) ^ j := by
  have he := h.paired j (volumeCoordinates p)
  rw [h.active j _ hp] at he
  exact mul_left_cancel₀ (pow_pos h.m_pos j).ne' he

theorem L_pow_le (hj : j ≤ J) : w.L ^ j ≤ P :=
  (pow_le_pow_right₀ h.L_one hj).trans h.pow_L_le

lemma gev : LocallyGevrey w.c :=
  fun _ => ⟨_, inv_pos.mpr (one_pos.trans_le h.one_le), _, .of_forall fun _ k => h.c_jet k _⟩

end Law

variable {J : ℕ} {P D E : ℝ}

lemma Fit.iso (h : w.Fit J P D E) (he : D = E) : w.d = w.e := by
  refine le_antisymm ?_ h.e_le
  simpa using h.aspect_pow 1 (by decide) (by simp [he])

lemma Fit.aspect (h : w.Fit J P D E) : D ≤ E ^ 3 → w.d ≤ w.e ^ 3 :=
  h.aspect_pow 3 (by decide)

end Single

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes

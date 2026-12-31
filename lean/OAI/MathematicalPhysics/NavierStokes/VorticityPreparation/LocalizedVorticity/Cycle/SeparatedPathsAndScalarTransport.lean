module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.CycleData
import OAI.Analysis.VectorCalculus.Volume
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.Analysis.Calculus.JetBounds.Inverse
import OAI.Analysis.VectorCalculus.Solenoidal
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Separated paths and scalar transport

We follow a known path of increasing diffeomorphisms. Its Eulerian
velocity profiles go into the helices, and its exact transport is used
for barriers and for identifying the final result. Here we prepare the
bounds and scalar calculus:

* One-dimensional path (`vel`, `jac`) and product map (`path`, `pre`).
* Componentwise vector-density transport (`move`), single-axis increments (`Jump`).
* Scalar Euler operator (`Jump.step`, `compare`, `consistent`).
* Link exact transport with the target specification (`target_eq`, `target_preheat`).

No pulse sequences needed in this file; see `Schedule` for compatibility
of steps with pairs of helices.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open _root_.MeasureTheory Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Cycle.CycleData
open scoped FastNormed FastVector

/-! ## Straight interpolation -/

section

abbrev Time := ↥unitInterval

variable (p : CycleData) (t : Time)

@[scoped trop_rule] theorem time_rule :
    Tropical.Trop.Trigger (t : ℝ) (0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1) := t.property

theorem map_sm : Sm (p.d.map t) :=
  contDiff_id.add (contDiff_const.mul p.design.d_cost.sm)

theorem map_deriv (x) : HasDerivAt (p.d.map t) (p.d.slope t x) x :=
  (hasDerivAt_id x).add ((dd p.design.d_cost.sm).hasDerivAt.const_mul _)

theorem slope_lower (x) : p.H⁻¹ ≤ p.d.slope t x := by
  have hs : p.H⁻¹ ≤ p.d.slope 1 x := by pay [p.design.slope x]
  have ho : p.H⁻¹ ≤ 1 := by pay []
  unfold Design.slope at *
  have hp := t.property.1
  have hn := sub_nonneg.mpr t.property.2
  linear_combination (t : ℝ) * hs + (1 - (t : ℝ)) * ho

theorem map_disp : Cost p.H (fun x => p.d.map t x - x) := by
  simp only [Design.map, add_sub_cancel_left]
  exact fun k x => ((p.design.d_cost k x).const_smul (t : ℝ)).weaken (by pay)

def iso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (p.d.map t)
  (strictMono_of_deriv_pos fun x => by rw [(p.map_deriv t x).deriv]; pay [p.slope_lower t x])
  (fun y => by
    have a x := abs_le.mp (p.map_disp t 0 x).norm_le
    have h : 0 ≤ p.H := by pay
    obtain ⟨x, -, h⟩ := intermediate_value_Icc (show y - p.H ≤ y + p.H by linarith)
      (p.map_sm t).continuous.continuousOn
      (show y ∈ Icc _ _ from ⟨by linarith [a (y - p.H)], by linarith [a (y + p.H)]⟩)
    exact ⟨x, h⟩)

def back : ℝ → ℝ := (p.iso t).symm

@[simp] theorem back_map (x) : p.back t (p.d.map t x) = x :=
  (p.iso t).symm_apply_apply x

@[simp] theorem map_back (x) : p.d.map t (p.back t x) = x :=
  (p.iso t).apply_symm_apply x

theorem slope_pos (x) : 0 < p.d.slope t x := by pay [p.slope_lower t x]

theorem back_sm : Sm (p.back t) :=
  (p.iso t).toHomeomorph.contDiff_symm_deriv (fun x => (p.slope_pos t x).ne')
    (p.map_deriv t) (p.map_sm t)

/-- Eulerian velocity: constant along the straight path. -/
def vel (x) := p.d.d (p.back t x)

@[simp] theorem vel_map (x) : p.vel t (p.d.map t x) = p.d.d x := by
  rw [vel, back_map]

theorem back_disp (x) : p.back t x = x - t * p.vel t x :=
  eq_sub_iff_add_eq.mpr (p.map_back t x)

theorem vel_per : Function.Periodic (p.vel t) p.d.pitch := by
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, p.d.map t y = x := ⟨_, p.map_back t x⟩
  rw [show p.d.map t y + p.d.pitch = p.d.map t (y + p.d.pitch) by
    rw [Design.map, Design.map, p.design.d_per, add_right_comm]]
  rw [vel_map, vel_map, p.design.d_per]

theorem vel_cost : Cost (p.H ^ 8) (p.vel t) := by
  intro k y
  let x := p.back t y
  obtain ⟨hf, hf'⟩ := hjet_disp (p.map_disp t k x)
  let L := (p.d.slope t x)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hi : Function.LeftInverse L (fderiv ℝ (p.d.map t) x) := by
    intro z
    rw [(p.map_deriv t x).hasFDerivAt.fderiv]
    simp [L]
    field_simp [(p.slope_pos t x).ne']
  have hl : ‖L‖ ≤ p.H := by
    simpa [L, norm_smul] using (by pay [p.slope_lower t x] : ‖(p.d.slope t x)⁻¹‖ ≤ p.H)
  have hd : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hb := ((p.back_sm t).of_le hd).contDiffAt (x := y)
  have hj := jetSeminorm_rightInverse hf hb (.of_forall (p.map_back t))
    hf' hi hl (show 0 < p.H ^ᵣ -6 by pay []) (by pay []) (by pay [])
    (ρ := (p.H ^ 8)⁻¹) (by pay [])
  exact ((p.design.d_cost k x).comp' (x := y) (f := p.back t) hb
    (hj.trans (by pay []))).weaken (by pay [])

/-! ### Low costs for transport -/

private theorem sm_deriv {f : ℝ → ℝ} (hf : Sm f) : Sm (deriv f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem slope_sm : Sm (p.d.slope t) :=
  contDiff_const.add (contDiff_const.mul (sm_deriv p.design.d_cost.sm))

private theorem jet_deriv {f : ℝ → ℝ} {A x} (hf : CJ 4 f x A) :
    CJ 3 (deriv f) x (16 * A) := by
  apply (hf.dir (k := 3) zero_lt_one 1).weaken
  norm_num

theorem slope_jet (x) : CJ 3 (p.d.slope t) x (p.H ^ 10) :=
  ((JetBoundAt.const (1 : ℝ)).add
    ((jet_deriv (p.design.d_cost.jet (by pay) 4 x)).const_smul (t : ℝ))).weaken (by pay)

theorem vel_sm : Sm (p.vel t) := (p.vel_cost t).sm
theorem vel'_sm : Sm (deriv (p.vel t)) := sm_deriv (p.vel_sm t)
theorem vel_jet (x) : CJ 4 (p.vel t) x (p.H ^ 40) :=
  ((p.vel_cost t).jet (by pay) 4 x).weaken (by pay)
theorem vel'_jet (x) : CJ 3 (deriv (p.vel t)) x (p.H ^ 41) :=
  (jet_deriv (p.vel_jet t x)).weaken (by pay)

/-- Inverse Jacobian. `jac_map`: reciprocal of slope at preimage. -/
def jac (y : ℝ) : ℝ := 1 - t * deriv (p.vel t) y

theorem jac_sm : Sm (p.jac t) :=
  contDiff_const.sub (contDiff_const.mul (p.vel'_sm t))
theorem jac_jet (y) : CJ 3 (p.jac t) y (p.H ^ 50) :=
  ((JetBoundAt.const (1 : ℝ)).sub ((p.vel'_jet t y).const_smul (t : ℝ))).weaken (by pay)

theorem vel'_map (x) :
    deriv (p.vel t) (p.d.map t x) * p.d.slope t x = deriv p.d.d x := by
  simpa [Function.comp_def] using
    ((dd (p.vel_sm t)).hasDerivAt.comp x (p.map_deriv t x)).deriv.symm

theorem jac_map (x) :
    p.jac t (p.d.map t x) * p.d.slope t x = 1 := by
  rw [jac, sub_mul, mul_assoc, vel'_map, Design.slope]
  ring

@[scoped trop_rule] theorem slope_rule (x) :
    Tropical.Trop.Trigger (p.d.slope t x) (p.H⁻¹ ≤ p.d.slope t x ∧ p.d.slope t x ≤ p.H ^ 10) :=
  ⟨p.slope_lower t x, (le_abs_self _).trans (p.slope_jet t x).norm_le⟩

@[scoped trop_rule] theorem jac_rule (y) :
    Tropical.Trop.Trigger (p.jac t y) (p.H ^ᵣ -10 ≤ p.jac t y ∧ p.jac t y ≤ p.H) := by
  conv => arg 2; rw [← p.map_back t y]
  constructor <;> pay [p.jac_map t (p.back t y)]

/-! ### Products of the paths -/

abbrev Times := Fin 3 → Time

variable (r : Times)

def path (x : R3) : R3 :=
  WithLp.toLp 2 fun i => p.d.map (r i) (x i)

def pre (x : R3) : R3 :=
  WithLp.toLp 2 fun i => p.back (r i) (x i)

theorem path_coord (x i) : p.path r x i = p.d.map (r i) (x i) := rfl
theorem pre_coord (x i) : p.pre r x i = p.back (r i) (x i) := rfl

@[simp] theorem pre_path (x) : p.pre r (p.path r x) = x := by
  ext; rw [pre_coord, path_coord, back_map]
@[simp] theorem path_pre (x) : p.path r (p.pre r x) = x := by
  ext; rw [path_coord, pre_coord, map_back]

theorem path_sm : Sm (p.path r) :=
  (contDiff_piLp _).mpr fun i => sm_axis i (p.map_sm _)

theorem pre_sm : Sm (p.pre r) :=
  (contDiff_piLp _).mpr fun i => sm_axis i (p.back_sm _)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {A B : ℝ} {k : ℕ} {x : R3}

theorem path_disp (x) :
    CJ 3 (fun z => p.path r z - z) x (p.H ^ 50) := by
  refine (JetBoundAt.of_coord_three (A := p.H ^ 3 * p.H) ?_).weaken (by pay)
  exact fun i => jet_axis i ((p.map_disp (r i)).jet (by pay) 3 (x i))

theorem pre_disp (x) :
    CJ 3 (fun z => p.pre r z - z) x (p.H ^ 50) := by
  refine (JetBoundAt.of_coord_three (A := p.H ^ 40) ?_).weaken (by pay)
  intro i
  simp only [PiLp.sub_apply, pre_coord, p.back_disp, sub_sub_cancel_left]
  exact jet_axis i (((((p.vel_jet (r i) (x i)).order (by decide : 3 ≤ 4)).const_smul
    (r i : ℝ)).neg).weaken (by pay))

private theorem disp_lip {f : R3 → R3}
    (h : ∀ x, CJ 3 (fun z => f z - z) x (p.H ^ 50)) (x y) :
    ‖f x - f y‖ ≤ p.H ^ 51 * ‖x - y‖ := by
  have hh := jet_lip (fun x => (h x).order (by decide)) x y
  rw [sub_sub_sub_comm] at hh
  exact norm_via (x - y) (by pay [hh])

theorem path_lip (x y) : ‖p.path r x - p.path r y‖ ≤ p.H ^ 51 * ‖x - y‖ :=
  p.disp_lip (p.path_disp r) x y

theorem pre_lip (x y) : ‖p.pre r x - p.pre r y‖ ≤ p.H ^ 51 * ‖x - y‖ :=
  p.disp_lip (p.pre_disp r) x y

/-! ### Exact transport of individual components -/

variable (i : Fin 3)

def part (x : R3) : ℝ := p.jac (r i) (x i)
def factor (x : R3) : ℝ := p.part r (i + 1) x * p.part r (i + 2) x

/-- Push component i of vector density: precompose with inverse, multiply by
inverse Jacobian determinant in the two directions transverse to i. -/
def move (f : R3 → Z) (x : R3) : Z := p.factor r i x • f (p.pre r x)

@[scoped trop_rule] theorem factor_rule (x) :
    Tropical.Trop.Trigger (p.factor r i x)
      (p.H ^ᵣ -20 ≤ p.factor r i x ∧ p.factor r i x ≤ p.H ^ 2) := by
  unfold factor part
  constructor <;> pay

theorem factor_sm : Sm (p.factor r i) :=
  (sm_axis _ (p.jac_sm _)).mul (sm_axis _ (p.jac_sm _))

theorem factor_jet (x) : CJ 3 (p.factor r i) x (p.H ^ 100) :=
  ((jet_axis _ (p.jac_jet _ _)).mul (jet_axis _ (p.jac_jet _ _))).weaken (by pay)

theorem move_sm {f : R3 → Z} (h : Sm f) : Sm (p.move r i f) :=
  (p.factor_sm r i).smul (h.comp (p.pre_sm r))

theorem move_jet {f : R3 → Z} (h : CJ 3 f (p.pre r x) A) :
    CJ 3 (p.move r i f) x (p.H ^ 300 * A) :=
  ((p.factor_jet r i x).smul (jet_after_disp (p.pre_disp r x) h)).weaken (by pay [h.nonneg])

@[simp] theorem path_zero (x) : p.path 0 x = x := by
  ext; simp [path_coord, Design.map]
@[simp] theorem pre_zero (x) : p.pre 0 x = x := by
  simpa using p.pre_path 0 x
@[simp] theorem factor_zero (x) : p.factor 0 i x = 1 := by
  simp [factor, part, jac]

/-! ### Single-axis step -/

/-- Jump from one map (`r`) to the next (`r'`), updating by time increment
h on one axis k. -/
structure Jump (p : CycleData) where
  r : Times
  r' : Times
  k : Fin 3
  h : ℝ
  bound : Tropical.Trop.Trigger h (0 ≤ h ∧ h ≤ p.δ)
  next : (r' k : ℝ) = r k + h
  other : ∀ i, i ≠ k → r' i = r i

attribute [scoped trop_rule] Jump.bound

namespace Jump

variable {p} (j : Jump p)

def speed (x : R3) : ℝ := p.vel (j.r j.k) (x j.k)

/-- Damping rate. No damping on the axial component. -/
def damp (i : Fin 3) (x : R3) : ℝ :=
  if i = j.k then 0 else deriv (p.vel (j.r j.k)) (x j.k)

theorem speed_jet (x) : CJ 1 j.speed x (p.H ^ 40) :=
  (jet_axis _ (p.vel_jet _ _)).order (by decide)

theorem damp_jet (x) : CJ 1 (j.damp i) x (p.H ^ 41) := by
  by_cases h : i = j.k
  · unfold damp; simp_rw [ite_eq_left h]
    exact JetBoundAt.zero.weaken (by pay)
  · unfold damp; simp_rw [ite_eq_right h]
    exact (jet_axis _ (p.vel'_jet _ _)).order (by decide)

theorem advance (x) :
    p.path j.r' x = p.path j.r x + (j.h * j.speed (p.path j.r x)) • unitVec j.k := by
  rw [speed, path_coord, vel_map]
  ext i
  by_cases h : i = j.k
  · subst i; simp [path_coord, Design.map, j.next, add_mul, add_assoc]
  · simp [path_coord, h, j.other i h]

private def stretch (x : R3) (l : Fin 3) : ℝ :=
  if l = j.k then 1 + j.h * deriv (p.vel (j.r j.k)) (x j.k) else 1

private theorem part_step (x) (l) :
    j.stretch (p.path j.r x) l * p.part j.r' l (p.path j.r' x) =
      p.part j.r l (p.path j.r x) := by
  rw [part, part, path_coord, path_coord, stretch]
  split
  next h =>
    subst l
    rw [path_coord]
    apply mul_right_cancel₀ (p.slope_pos (j.r j.k) (x j.k)).ne'
    rw [jac_map, mul_comm _ (p.jac _ _), mul_assoc, add_mul, mul_assoc j.h,
      vel'_map, one_mul]
    rw [show p.d.slope (j.r j.k) (x j.k) + j.h * deriv p.d.d (x j.k) =
      p.d.slope (j.r' j.k) (x j.k) by
        rw [Design.slope, Design.slope, j.next, add_mul, add_assoc], jac_map]
  next h => rw [one_mul, j.other l h]

private theorem combine (x) :
    1 + j.h * j.damp i x = j.stretch x (i + 1) * j.stretch x (i + 2) := by
  have tri : ∀ i k : Fin 3, i = k ∧ i + 1 ≠ k ∧ i + 2 ≠ k ∨ i ≠ k ∧ i + 1 = k ∧ i + 2 ≠ k ∨
      i ≠ k ∧ i + 1 ≠ k ∧ i + 2 = k := by decide
  rcases tri i j.k with h | h | h <;>
    simp only [damp, stretch, h.2.2, h.2.1, h.1] <;> simp

theorem move_step (f : R3 → Z) (x) :
    (1 + j.h * j.damp i (p.path j.r x)) • p.move j.r' i f (p.path j.r' x) =
      p.move j.r i f (p.path j.r x) := by
  rw [move, move, pre_path, pre_path, combine, factor, ← mul_smul, mul_mul_mul_comm,
    part_step, part_step, factor]

theorem speed_le (x) : ‖j.speed x‖ ≤ p.H ^ 40 := (j.speed_jet x).norm_le
theorem damp_le (x) : ‖j.damp i x‖ ≤ p.H ^ 41 := (j.damp_jet i x).norm_le

theorem gap (x) : ‖p.path j.r' x - p.path j.r x‖ ≤ p.G ^ᵣ -39 := by
  rw [advance, add_sub_cancel_left]
  pay [j.speed_le (p.path j.r x)]

end Jump

attribute [scoped trop_rule] Jump.speed_le Jump.damp_le

/-! ### Vector fields corresponding to target -/

def moved (W : VF) (x : R3) : C3 :=
  WithLp.toLp 2 fun i => p.move r i (fun z => W z i) x

theorem moved_coord (W : VF) (x i) :
    p.moved r W x i = p.factor r i x • W (p.pre r x) i := rfl

theorem moved_sm {W : VF} (h : Sm W) : Sm (p.moved r W) :=
  (contDiff_piLp _).mpr fun i => p.move_sm r i (sm_coord i h)

@[simp] theorem moved_zero (W : VF) : p.moved 0 W = W := by
  ext; simp [moved_coord]

def pot (s : Time) (W : VF) (x : R3) : ℂ :=
  (s * p.d.kick x) • W x 1

def kick (s : Time) (W : VF) (x : R3) : C3 :=
  W x + curl (fun y => p.pot s W y • unitVec 0) x

theorem coeff_sm : Sm p.d.kick :=
  ((sm_axis _ p.design.a_cost.sm).mul
    (sm_axis _ p.design.b_cost.sm)).mul
    (sm_axis _ p.design.c_cost.sm)

theorem coeff_jet (s : Time) (x) :
    CJ 4 (fun y => s * p.d.kick y) x (p.H ^ 15) := by
  exact ((((jet_axis _ (p.design.a_cost.jet (by pay) 4 _)).mul
    (jet_axis _ (p.design.b_cost.jet (by pay) 4 _))).mul
    (jet_axis _ (p.design.c_cost.jet (by pay) 4 _))).const_smul
      (s : ℝ)).weaken (by pay)

theorem pot_sm (s) {W} (hw : Sm W) : Sm (p.pot s W) :=
  (contDiff_const.mul p.coeff_sm).smul (sm_coord 1 hw)

theorem kick_sm (s) {W} (hw : Sm W) : Sm (p.kick s W) :=
  hw.add (sm_curl ((p.pot_sm s hw).smul contDiff_const))

theorem kick_jet (s) {W : VF} (hw : CJ 4 W x A) :
    CJ 3 (p.kick s W) x (p.H ^ 16 * A) := by
  exact ((hw.order (by decide)).add ((((p.coeff_jet s x).smul
    (hw.coord 1)).smul (JetBoundAt.const (unitVec 0 : C3))).curl
    (k := 3) zero_lt_one)).weaken (by pay [hw.nonneg])

end

/-!
## Near-positive Euler step

Scalar operator in a separated jump. Drift heat length in between
time step and its square root. Thus diffusion error on smooth functions
is lower order; on the other hand the heat kernel dominates even
the drift-differentiated term, except in the tiny tail.

We prove comparison on norms with a tiny error, as well as consistency
on transported smooth data. Both are local results.
-/

section

namespace Jump

variable {p : CycleData} (j : Jump p) (i : Fin 3)
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Eulerian approximation to the single-axis transport, on one
component. Start with a little heat. -/
def step (f : R3 → Z) (y : R3) : Z :=
  (1 - j.h * j.damp i y) • filterK p.N p.driftHeat f y -
    (j.h * j.speed y) • partialDeriv j.k (filterK p.N p.driftHeat f) y

private def row (y x : R3) : ℝ :=
  (1 - j.h * j.damp i y) * K p.N x -
    (j.h * j.speed y * p.driftHeat⁻¹) * partialDeriv j.k (K p.N) x

open Metric

variable {f g : R3 → Z} {A : ℝ} {y : R3}

omit [NormedSpace ℝ Z] in
private theorem disk {g : R3 → Z} (hg : Continuous g) :
    IntegrableOn g (closedBall 0 (radius p.N)) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_closedBall ..)

private theorem row_cont : Continuous (j.row i y) :=
  (continuous_const.mul (K_smooth p.N).continuous).sub
    (continuous_const.mul (sm_pd _ (K_smooth p.N)).continuous)

private theorem row_int (hf : Sm f) :
    IntegrableOn (fun x => j.row i y x • f (y - p.driftHeat • x))
      (closedBall 0 (radius p.N)) volume :=
  disk ((j.row_cont i).smul (hf.continuous.comp (by fun_prop)))

variable [CompleteSpace Z]

private theorem step_row (hf : Sm f) :
    j.step i f y = ∫ x in closedBall 0 (radius p.N),
      j.row i y x • f (y - p.driftHeat • x) := by
  have hc : Continuous (fun x => f (y - p.driftHeat • x)) :=
    hf.continuous.comp (by fun_prop)
  rw [step, p.ker.pd_filt_row hf (by pay : 0 < p.driftHeat)]
  unfold row
  generalize 1 - j.h * j.damp i y = d
  simp only [sub_smul, mul_smul]
  rw [integral_sub, integral_smul]
  congr 1
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro x hx; rw [p.ker.supp (by simpa using hx), zero_smul]
  · rw [integral_smul, integral_smul, integral_smul,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [p.ker.pd_supp (by simpa using hx), zero_smul]
  · exact disk (continuous_const.smul ((K_smooth p.N).continuous.smul hc))
  · exact disk (continuous_const.smul (continuous_const.smul
      (continuous_const.smul ((sm_pd _ (K_smooth p.N)).continuous.smul hc))))

theorem step_sub (hf : Sm f) (hg : Sm g) :
    j.step i (fun x => f x - g x) y = j.step i f y - j.step i g y := by
  rw [step_row _ _ (hf.sub hg), step_row _ _ hf, step_row _ _ hg]
  simp only [smul_sub]
  exact integral_sub (j.row_int i hf) (j.row_int i (y := y) hg)

private theorem row_lower {x : R3} (hx : ‖x‖ ≤ radius p.N) :
    -(p.G ^ᵣ -200) ≤ j.row i y x := by
  let b := j.h * j.speed y * p.driftHeat⁻¹
  let c := -x j.k / 2
  have hm : 0 ≤ 1 - j.h * j.damp i y - b * c := by
    rw [sub_sub, sub_nonneg]
    exact (le_abs_self _).trans (by pay)
  have err : ‖b * (partialDeriv j.k (K p.N) x - c * K p.N x)‖ ≤ p.G ^ᵣ -200 := by
    pay [p.ker.pd_shift hx j.k]
  unfold row
  linear_combination (mul_nonneg hm (K_nonneg p.N x)) + (le_abs_self _).trans err

/-- Local comparison up to a tiny cost: integrate against the same
scalar row, positive up to a tiny error. -/
theorem compare {g : R3 → ℝ} (hf : Sm f) (hg : Sm g)
    (hb : ∀ x, ‖x - y‖ ≤ p.G ^ᵣ -29 → ‖f x‖ ≤ g x ∧ g x ≤ A) :
    ‖j.step i f y‖ ≤ j.step i g y + p.G ^ᵣ -100 * A := by
  have ha : 0 ≤ A := by pay [hb y (by pay [])]
  rw [step_row _ _ hf, step_row _ _ hg]
  have hc := disk (p := p) (continuous_const (y := p.G ^ᵣ -199 * A))
  refine (norm_integral_le_of_norm_le ((j.row_int i (y := y) hg).add hc) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have hx' : ‖x‖ ≤ radius p.N := by simpa using hx
    obtain ⟨h, h'⟩ := hb (y - p.driftHeat • x) (by
      rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      pay [hx'])
    rw [Pi.add_apply, norm_smul, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
    rw [← sub_le_iff_le_add', ← sub_mul]
    have hrow : ‖j.row i y x‖ - j.row i y x ≤ 2 * p.G ^ᵣ -200 := by
      rw [Real.norm_eq_abs, abs_eq_max_neg, ← max_sub_sub_right, max_le_iff]
      constructor <;> linarith only [j.row_lower i (y := y) hx', show 0 ≤ p.G ^ᵣ -200 by pay []]
    pay [h, h', hrow]
  · simp only [Pi.add_apply]
    rw [integral_add (j.row_int i (y := y) hg) hc, setIntegral_const, smul_eq_mul]
    refine add_le_add le_rfl ?_
    pay [ha, volume_closedBall_le 0 (by pay [] : 0 ≤ radius p.N)]

/-- Consistency with the exact transport value v, when y is the jump of x. -/
private theorem single {x : R3} {v : Z} (hf : Sm f)
    (hy : y = x + (j.h * j.speed x) • unitVec j.k)
    (hx : (1 + j.h * j.damp i x) • v = f x)
    (hb : ∀ z, ‖z - y‖ ≤ p.G ^ᵣ -29 → CJ 3 f z A) :
    ‖j.step i f y - v‖ ≤ p.G ^ᵣ -58 * A := by
  let d := j.h * j.damp i x
  let d' := j.h * j.damp i y
  let c := j.h * j.speed x
  let c' := j.h * j.speed y
  have hyx : x - y = (-c) • unitVec j.k := by rw [hy, neg_smul]; abel
  have hg : ‖x - y‖ ≤ p.G ^ᵣ -39 := by rw [hyx]; pay []
  have hd : ‖d - d'‖ ≤ p.G ^ᵣ -78 := by
    rw [show d - d' = j.h * (j.damp i x - j.damp i y) by ring]
    pay [jet_lip (j.damp_jet i) x y, hg]
  have hc : ‖c - c'‖ ≤ p.G ^ᵣ -78 := by
    rw [show c - c' = j.h * (j.speed x - j.speed y) by ring]
    pay [jet_lip j.speed_jet x y, hg]
  have hfy := hb y (by pay [])
  have hpd z hz := (hb z hz).partialDeriv (k := 2) j.k zero_lt_one
  have hb' z hz := (hb z hz).order (by decide : 2 ≤ 3)
  have ht := step2 hb' (x := x) (by pay [hg])
  rw [hyx, map_smul, ← partialDeriv] at ht
  have t0 := p.ker.filt_error (r := p.driftHeat) (y := y) (by pay []) hf.continuous
    (fun z hz => hb' z (by pay [hz]))
  have t1 := p.ker.filt_error (r := p.driftHeat) (y := y) (by pay []) (sm_pd j.k hf).continuous
    (fun z hz => hpd z (by pay [hz]))
  have he : ‖(1 + d) • (j.step i f y - v)‖ ≤ p.G ^ᵣ -59 * A := by
    rw [smul_sub, hx, step, p.ker.op_filt (partialDeriv_op ℝ _) hf]
    let a := filterK p.N p.driftHeat f y
    let b := filterK p.N p.driftHeat (partialDeriv j.k f) y
    let m := partialDeriv j.k f y
    rw [show (1 + d) • ((1 - d') • a - c' • b) - f x =
      ((1 + d) * (1 - d')) • (a - f y) - ((1 + d) * c') • (b - m) +
      ((d - d') - d * d') • f y + ((c - c') - d * c') • m - (f x - (f y + (-c) • m)) by module]
    pay [hfy.norm_le, (hpd y (by pay [])).norm_le, hd, hc, ht, t0, t1]
  have hl : 1 / 2 ≤ 1 + d := by
    have : |d| ≤ 1 / 2 := by pay []
    linarith only [(abs_le.mp this).1]
  rw [norm_smul] at he
  pay [hl, he, hfy.nonneg]

/-- Error is higher order (compared with δ, about G^-40). -/
theorem consistent (hf : Sm f)
    (hb : ∀ z, ‖z - y‖ ≤ p.G ^ᵣ -29 → CJ 3 (p.move j.r i f) z A) :
    ‖j.step i (p.move j.r i f) y - p.move j.r' i f y‖ ≤ p.G ^ᵣ -58 * A := by
  obtain ⟨x, rfl⟩ : ∃ x, p.path j.r' x = y := ⟨_, p.path_pre _ _⟩
  exact j.single i (p.move_sm _ _ hf) (j.advance x) (j.move_step i f x) hb

end Jump

end

/-!
## Target representation

Identify the unit filtering of exact transport via change of variables
and moving the curl off the input. Also, the target is insensitive
to inserting the tiny kick preheat.
-/

variable (p : CycleData)

private def jacDet (r : Times) (x : R3) : ℝ :=
  ∏ i, p.d.slope (r i) (x i)

theorem pd_path (r i x) :
    partialDeriv i (p.path r) x = p.d.slope (r i) (x i) • unitVec i := by
  ext j
  rw [← partialDeriv_val i (dd (p.path_sm r))]
  simp only [path_coord, pd_axis (p.map_sm _), (p.map_deriv _ _).deriv]
  by_cases h : j = i <;> simp [h]

private theorem path_det (r x) :
    |(fderiv ℝ (p.path r) x).det| = p.jacDet r x := by
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun _ _).toBasis
      (EuclideanSpace.basisFun _ _).toBasis (fderiv ℝ (p.path r) x).toLinearMap =
      Matrix.diagonal (fun i => p.d.slope (r i) (x i)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change partialDeriv j (p.path r) x i = _
    by_cases h : i = j <;> simp [pd_path, h]
  change |LinearMap.det _| = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun _ _).toBasis, hm,
    Matrix.det_diagonal, jacDet]
  exact abs_of_pos (Finset.prod_pos fun _ _ => p.slope_pos _ _)

private theorem pullback (r) (f : R3 → ℂ) :
    (∫ y, f y) = ∫ x, p.jacDet r x • f (p.path r x) := by
  have hinj := (show Function.LeftInverse _ _ from p.pre_path r).injective
  have hsur := (show Function.RightInverse _ _ from p.path_pre r).surjective
  simpa [hsur.range_eq, path_det] using integral_image_eq_integral_abs_det_fderiv_smul
    volume MeasurableSet.univ
    (fun _ _ => (dd (p.path_sm r)).hasFDerivAt.hasFDerivWithinAt) hinj.injOn f

private theorem jac_factor (r x i) :
    p.jacDet r x * p.factor r i (p.path r x) = p.d.slope (r i) (x i) := by
  have h (f : Fin 3 → ℝ) : ∏ k, f k = f i * (f (i + 1) * f (i + 2)) := by
    fin_cases i <;> rw [Fin.prod_univ_three] <;> ring!
  rw [jacDet, h, factor, mul_assoc, mul_comm _ (p.part _ _ _ * _),
    mul_mul_mul_comm (p.part _ _ _), part, part, path_coord, path_coord, jac_map, jac_map]
  ring

variable (t s : Time) (y : R3) (i : Fin 3)

variable {W : VF}

theorem path_eq : p.d.path t = p.path (fun _ => t) := rfl

private theorem obs_int (hw : Sm W) :
    filterK p.N 1 (p.moved (fun _ => t) W) y i = ∫ x, obs p.N p.d t y i x • W x i := by
  let r : Times := fun _ => t
  change (fun y => filterK p.N 1 (p.moved r W) y i) y = _
  rw [← p.ker.filt_proj (p.moved_sm r hw).continuous, KernelOK.filt_center zero_lt_one,
    p.pullback r]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [one_pow, inv_one, one_smul, one_mul, moved_coord, pre_path]
    rw [smul_comm _ (p.factor _ _ _), smul_smul, jac_factor, smul_smul]
    rfl

private theorem obs_sm : Sm (obs p.N p.d t y i) :=
  (sm_axis i (p.slope_sm t)).mul
    ((K_smooth p.N).comp (contDiff_const.sub (p.path_sm _)))

private theorem pd_obs (j : Fin 3) (h : i ≠ j) (x) :
    partialDeriv j (obs p.N p.d t y i) x = - (p.d.slope t (x i) * p.d.slope t (x j) *
      partialDeriv j (K p.N) (y - p.path (fun _ => t) x)) := by
  let r : Times := fun _ => t
  have hsm : Sm (fun x => y - p.path r x) :=
    contDiff_const.sub (p.path_sm r)
  have hk : Sm (fun x => K p.N (y - p.path r x)) := (K_smooth p.N).comp hsm
  unfold obs
  rw [path_eq p t]
  rw [partialDeriv_mul j (dd (sm_axis i (p.slope_sm t))) (dd hk),
    pd_axis (p.slope_sm t), ite_eq_right h, zero_mul, zero_add,
    partialDeriv_comp j (dd (K_smooth p.N)) (dd hsm), partialDeriv_sub _ (differentiableAt_const _)
      (dd (p.path_sm r)), partialDeriv_const, zero_sub, pd_path, map_neg, map_smul,
    ← partialDeriv, smul_eq_mul, mul_neg, ← mul_assoc]

private theorem obs_jet (x) : CJ 3 (obs p.N p.d t y i) x (p.H ^ 180) := by
  have hk z : CJ 3 (fun w => K p.N (y - w)) z 108 := by
    simp only [sub_eq_add_neg]
    exact (p.ker.jet _ _).pull (a := y) (-ContinuousLinearMap.id ℝ R3) (by simp)
  exact ((jet_axis i (p.slope_jet t _)).mul
    (jet_after_disp (p.path_disp _ x) (hk _))).weaken (by pay)

private theorem kick_coord (hw : Sm W) (x) :
    p.kick s W x i = W x i + sgn i • partialDeriv (off i) (p.pot s W) x := by
  rw [kick, PiLp.add_apply, curl_first (dd (p.pot_sm s hw))]

/-- Moving derivative in kick term onto the kernel creates two
factors of slope in the weights: slope from transporting the output
component, slope from differentiating on the off-axis variable
(where the first slope does not vary). -/
private theorem sense_eq :
    sense p.N p.d t s y i = fun x =>
      -(sgn i * partialDeriv (off i) (obs p.N p.d t y i) x * (s * p.d.kick x)) := by
  funext x
  rw [sense, path_eq p t, pd_obs _ _ _ _ _ (show i ≠ off i by fin_cases i <;> decide)]
  fin_cases i <;> simp [sgn, off, J_coord] <;> ring

private structure Test (f : R3 → ℝ) : Prop where
  sm : Sm f
  supp : ∀ x, radius p.N < ‖y - p.path (fun _ => t) x‖ → f x = 0
  jet : ∀ x, CJ 2 f x (p.H ^ 250)

private theorem test_obs : p.Test t y (obs p.N p.d t y i) where
  sm := p.obs_sm t y i
  supp x h := by rw [obs, path_eq p t, p.ker.supp h, mul_zero]
  jet x := ((p.obs_jet t y i x).order (by decide)).weaken (by pay)

private theorem test_sense : p.Test t y (sense p.N p.d t s y i) where
  sm := by
    rw [sense_eq]
    exact ((contDiff_const.mul (sm_pd _ (p.obs_sm t y i))).mul
      (contDiff_const.mul p.coeff_sm)).neg
  supp x h := by rw [sense, path_eq p t, p.ker.J_supp h]; simp
  jet x := by
    rw [sense_eq]
    have hs := norm_sgn i
    exact (((JetBoundAt.const _).mul ((p.obs_jet t y i x).partialDeriv (k := 2) _ zero_lt_one)).mul
      ((p.coeff_jet s x).order (by decide))).neg.weaken (by pay)

open Metric

private theorem large_ball {x} (h : ‖y - p.path (fun _ => t) x‖ ≤ p.N ^ᵣ 0.05) :
    x ∈ closedBall y (p.H ^ 60) := by
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact err_via (p.path (fun _ => t) x) (by pay [h, (p.path_disp (fun _ => t) x).norm_le])

variable {p t y} in
private theorem Test.compact {f} (hf : p.Test t y f) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (p.H ^ 60))
    fun x hx => p.large_ball t y ?_
  by_contra! hn
  exact hx (hf.supp x (by pay [hn]))

variable {p t y} in
private theorem Test.integrable {f} (hf : p.Test t y f)
    {g : R3 → ℂ} (hg : Sm g) :
    Integrable (fun x => f x • g x) volume :=
  (hf.sm.continuous.smul hg.continuous).integrable_of_hasCompactSupport hf.compact.smul_right

/-- Exact target representation. -/
theorem target_eq (hw : Sm W) :
    filterK p.N 1 (p.moved (fun _ => t) (p.kick s W)) y = target p.N p.d t s W y := by
  ext i
  have h := p.test_obs t y i
  rw [p.obs_int t y i (p.kick_sm s hw), target, WithLp.ofLp_toLp]
  simp only [kick_coord _ _ _ hw, smul_add]
  have hg : Sm (fun x => sgn i • partialDeriv (off i) (p.pot s W) x) :=
    (contDiff_const (c := sgn i)).smul (sm_pd (off i) (p.pot_sm s hw))
  rw [integral_add (h.integrable (sm_coord i hw)) (h.integrable hg)]
  congr 1
  simp_rw [smul_comm _ (sgn i)]
  rw [integral_smul, integral_smul_partialDeriv ((p.pot_sm s hw).of_le (by simp))
    (h.sm.of_le (by simp)) h.compact, smul_neg,
    ← integral_smul, ← integral_neg, sense_eq]
  simp only [pot, smul_smul, neg_smul, mul_assoc]

variable {p t y} in
private theorem Test.preheat {f} (h : p.Test t y f) (hw : Sm W)
    {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x, ‖y - p.path (fun _ => t) x‖ ≤ p.N ^ᵣ 0.05 → ‖W x‖ ≤ L)
    (j : Fin 3) :
    ‖(∫ x, f x • filterK p.N p.kickHeat W x j) - (∫ x, f x • W x j)‖ ≤ p.F ^ᵣ -8 * L := by
  have hwc := sm_coord j hw
  let g := filterK p.N p.kickHeat f
  have supp x (hx : p.N ^ᵣ 0.05 < ‖y - p.path (fun _ => t) x‖) :
      g x = 0 ∧ f x = 0 := by
    refine ⟨norm_le_zero_iff.mp (p.ker.filt_le (by pay : 0 ≤ p.kickHeat) ?_),
      h.supp x (by pay [hx])⟩
    intro z hz
    refine norm_le_zero_iff.mpr (h.supp z ?_)
    by_contra! hn
    exact (not_le.mpr hx) (err_chain hn (p.path_lip _ z x) (by pay [hz]))
  have hc : HasCompactSupport g := by
    refine .of_support_subset_isCompact (isCompact_closedBall y (p.H ^ 60)) fun x hx =>
      p.large_ball t y (le_of_not_gt fun hn => hx (supp x hn).1)
  have hi : Integrable (fun x => g x • W x j) volume :=
    ((p.ker.filt_smooth h.sm p.kickHeat).continuous.smul hwc.continuous)
      |>.integrable_of_hasCompactSupport hc.smul_right
  simp_rw [← congrFun (p.ker.filt_proj hw.continuous j p.kickHeat)]
  have he := p.ker.integral_filt (ContinuousLinearMap.lsmul ℝ ℝ)
    h.sm.continuous h.compact hwc.continuous (by pay : 0 < p.kickHeat)
  simp only [ContinuousLinearMap.lsmul_apply] at he
  rw [he,
    ← integral_sub hi (h.integrable hwc)]
  simp only [← sub_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall y (p.H ^ 60))]
  · refine (norm_integral_closedBall_le (C := p.F ^ᵣ -9 * L) (by pay) ?_).trans ?_
    · intro x _
      rcases le_or_gt ‖y - p.path (fun _ => t) x‖ (p.N ^ᵣ 0.05) with hx | hx
      · pay [hb x hx, p.ker.filt_error (r := p.kickHeat) (by pay) h.sm.continuous
          (y := x) (fun z _ => h.jet z)]
      · rw [(supp x hx).1, (supp x hx).2, sub_self, zero_smul, norm_zero]
        pay [hL]
    · pay [hL]
  · intro x hx
    obtain ⟨hg, hf⟩ := supp x (lt_of_not_ge fun hn => hx (p.large_ball t y hn))
    rw [hg, hf, sub_self, zero_smul]

theorem target_preheat (hw : Sm W) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x, ‖y - p.path (fun _ => t) x‖ ≤ p.N ^ᵣ 0.05 → ‖W x‖ ≤ L) :
    ‖target p.N p.d t s (filterK p.N p.kickHeat W) y - target p.N p.d t s W y‖ ≤ p.F ^ᵣ -7 * L := by
  refine (norm_le_sum_coord _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => p.F ^ᵣ -8 * L + p.F ^ᵣ -8 * L) ?_).trans ?_
  · intro j _
    simp only [PiLp.sub_apply, target]
    rw [add_sub_add_comm]
    exact (norm_add_le ..).trans (add_le_add ((p.test_obs t y j).preheat hw hL hb j)
      ((p.test_sense t s y j).preheat hw hL hb 1))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    pay [hL]

end VorticityPreparation.LocalizedVorticity.Cycle.CycleData

end

end OAI.MathematicalPhysics.NavierStokes

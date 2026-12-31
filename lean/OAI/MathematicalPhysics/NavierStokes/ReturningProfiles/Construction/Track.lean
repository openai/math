module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sync
public import Mathlib.Order.Interval.Set.Union
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Event
import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationLaunch

/-!
# Sharp geometry of epochs

A convenient bundle; keep slot numbers separate from the
scale index `i`. In epoch arguments `e` is a nonnegative physical
epoch number, slot numbers `b` are birth epochs, times `t` in
lab units. `F` below is the static epoch frame; the moving frames
of all surviving slots are positioned in it.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction

open Analysis.AsymptoticField StableCascade.PhysicalCascade Locking Set Filter StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

section

variable [Scale] [p : Params] [Calendar] [Almanac] [Markers] [Cinema]

structure Track (i : ℕ) extends History i where
  budget : GeoBudget
  good : toHistory.Good budget

namespace Track

variable {i : ℕ} (x : Track i)

def T := limUnder atTop fun e => (x.base e).t

def z := limUnder atTop fun e => (x.base e).f.c

def τ (e : ℕ) := (x.base e).t

def ℓ (e : ℕ) := (x.base e).f.l

theorem pos (e) : 0 < x.ℓ e := (x.base e).f.pos

def F (e : ℕ) : Frame := (x.base e).f

theorem static (e) : (x.F e).u = 0 := (x.base e).static

def epoch (e : ℕ) : Set ℝ := Icc (x.τ e) (x.τ (e+1))

theorem shrink (e) : x.ℓ (e+1) ≤ x.ℓ e / 2 := (x.good.step e).shrinks

private theorem steps : Steps x.budget.toParam x.life x.v x.base :=
  ⟨x.good.base_zero, x.good.step⟩

open Topology

section

theorem life_eq : x.life = x.T := x.steps.endpoint_eq x.good.regular

theorem time_lim : Tendsto x.τ atTop (𝓝 x.T) := x.steps.endpoint.1

theorem unique_site : ∀ z, SingularSite x.T z x.v ↔ z = x.z :=
  x.steps.envelope.unique_site x.steps.unbounded

theorem τ_zero : x.τ 0 = 0 := by rw [τ, x.good.base_zero]; rfl

theorem unit : x.ℓ 0 = 1 := by rw [ℓ, x.good.base_zero]; rfl

theorem anti : Antitone x.ℓ := antitone_nat_of_succ_le fun e =>
  (x.shrink e).trans (half_le_self (x.pos e).le)

theorem small (e) : x.ℓ e ≤ 1 := (x.anti e.zero_le).trans x.unit.le

@[scoped trop_rule] theorem length_charge (e) :
    Trop.Trigger (x.ℓ e) (0 < x.ℓ e ∧ x.ℓ e ≤ 1) := ⟨x.pos e, x.small e⟩

theorem len_step (e) : x.ℓ (e+1) = (x.out e).l * x.ℓ e := by
  rw [ℓ, x.good.next, mul_comm]
  rfl

theorem next_down (e) : x.ℓ e ≤ (2 * ratio i) * x.ℓ (e+1) := by
  pay [x.len_step e, (x.good.rig e).n_pos, (x.good.out_len e).1]

theorem time_step (e) : x.τ (e+1) = x.τ e + x.span e * x.ℓ e ^ 2 :=
  x.good.step_time e

theorem strict : StrictMono x.τ := x.steps.strict

theorem starts (e) : x.τ e ∈ Ico 0 x.T :=
  ⟨(x.good.step e).nonneg, x.steps.before e⟩

theorem alive {e} : x.epoch e ⊆ Ico 0 x.T :=
  fun _ ht => ⟨(x.starts e).1.trans ht.1, ht.2.trans_lt (x.starts (e+1)).2⟩

theorem cover {t} (ht : t ∈ Ico 0 x.T) :
    ∃ e, t ∈ Ico (x.τ e) (x.τ (e+1)) := x.steps.cover t ht

theorem cover_from {b t} (ht : t ∈ Ico (x.τ b) x.T) :
    ∃ e ≥ b, t ∈ x.epoch e := by
  obtain ⟨e, he⟩ := x.cover ⟨(x.starts b).1.trans ht.1, ht.2⟩
  exact ⟨e, Nat.le_of_lt_succ (x.strict.lt_iff_lt.mp (ht.1.trans_lt he.2)), he.1, he.2.le⟩

theorem remaining (e) : x.T - x.τ e ∈ Icc (x.ℓ e ^ 2 / 2) (3 * x.ℓ e ^ 2) :=
  x.steps.remaining e

theorem prefix_left {e t} (ht : x.τ e ≤ t) :
    x.T - t ≤ 3 * x.ℓ e ^ 2 :=
  (sub_le_sub_left ht _).trans (x.remaining e).2

theorem nextF (e) : x.F (e+1) = ((x.F e).comp (x.out e)).still :=
  congrArg Epoch.f (x.good.next e)

theorem lenF (e) : (x.F e).l = x.ℓ e := rfl

theorem tight (e) : (x.rig e).Good maxAge (K i) (ratio i) (big 300 i) := by
  rw [← x.good.cost.B]
  exact x.good.rig e

/-! ## Envelope and sharp estimates -/

/-- The lab envelope weight. -/
def rad (e : ℕ) := x.budget.weightRadius (x.base e)

theorem radius (e y) : min 1 (2 * x.ℓ e + dist y x.z) ≤ x.rad e y :=
  (min_le_min x.budget.one_le_R le_rfl).trans (x.steps.radius e y)

@[scoped trop_rule] theorem rad_charge (e y) :
    Trop.Trigger (x.rad e y) (0 < x.rad e y ∧ x.ℓ e ≤ x.rad e y) :=
  have h : x.ℓ e ≤ x.rad e y :=
    (le_min (x.small e) (le_add_of_le_of_nonneg (by pay []) dist_nonneg)).trans (x.radius e y)
  ⟨(x.pos e).trans_le h, h⟩

theorem sharp {e t} (ht : t ∈ x.epoch e) (y) :
    JetBoundAt 1 1 (x.rad e y) (x.v t) y (big 885 i / x.rad e y) := by
  rw [← x.good.cost.Q]
  exact (x.good.trace e).sharp t ⟨(x.alive ht).1, ht.2.trans_eq (x.good.step_time e)⟩ y

private theorem envelope (e) : PhysicalRecovery.Envelope (m + 8) (x.rad e) (high 950.05 i)
    x.v (Icc 0 (x.τ (e+1))) := by
  rw [← x.good.cost.J, ← x.good.cost.k, τ, x.good.step_time]
  exact (x.good.trace e).envelope

/-- Even across epochs. -/
theorem time_jet {e s t} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ x.τ (e+1)) (y) :
    JetBoundAt 1 1 (x.rad e y) (x.v t - x.v s) y
      (high 950.05 i * (t-s) / x.rad e y ^ 3) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hst)]
  exact ((x.envelope e).time ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ y).order (by decide)

variable [Separated p] [Funded i]

theorem origin (e) : dist x.z (x.F e).c ≤ big 302 i * x.ℓ e :=
  (x.steps.center.2 e).trans (by
    change _ * x.ℓ e ≤ _
    bank [x.good.cost.B])

theorem speed {t} (ht : t ∈ Ico 0 x.T) (y) :
    ‖x.v t y‖ ≤ big 910 i + big 910 i / (Real.sqrt (x.T-t) + ‖y-x.z‖) := by
  apply (x.steps.speed t ht y).trans
  change _ * (1 + 1 / (Real.sqrt (x.T-t) + ‖y-x.z‖)) ≤ _
  bank [sub_pos.mpr ht.2, x.good.cost.Q]

-- The instance is used by bank even when not needed in the proof term.
omit [Funded i] in
theorem grad {e t} (ht : t ∈ x.epoch e) (y) :
    ‖fderiv ℝ (x.v t) y‖ ≤ big 910 i / x.ℓ e ^ 2 :=
  ((x.sharp ht y).fderiv_le ((x.rad e).pos y) le_rfl).trans (by bank [])

omit [Funded i] in
theorem lip {e t} (ht : t ∈ x.epoch e) (y z : R3) :
    dist (x.v t y) (x.v t z) ≤ big 910 i / x.ℓ e ^ 2 * dist y z := by
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => (x.sharp ht w).smooth.differentiableAt (by simp))
    (fun w _ => x.grad ht w) (mem_univ _) (mem_univ _)

theorem higher {t y} (ht : t ∈ Ico 0 x.T) (hy : dist y x.z ≤ 1) :
    let r := Real.sqrt (2 * (x.T-t)) + dist y x.z
    JetBoundAt 3 1 r (x.v t) y (high 951 i / r) := by
  intro r
  obtain ⟨e, h, k⟩ := x.cover ht
  have hw : r ≤ 32 * x.rad e y := by
    unfold r
    bank [hy, x.prefix_left h, sub_pos.mpr ht.2, x.radius e y]
  have hr : 0 < r := add_pos_of_pos_of_nonneg
    (Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr ht.2))) dist_nonneg
  exact ((((x.envelope e).jet t ⟨ht.1, k.le⟩ y |>.order (by decide : 3 ≤ _)).scale
    (by norm_num : (1:ℝ) ≤ 32)).shrink hw).weaken (by bank [hr, hw])

end

/-! ## Plates of an epoch -/

def lab (e : ℕ) (t : ℝ) : ℝ := x.τ e + t * x.ℓ e ^ 2

def date (e j : ℕ) : ℝ := x.lab e (x.time e j)

/-- Positive or degenerate plate. -/
def plate (e j : ℕ) : Set ℝ := Icc (x.date e j) (x.date e (j+1))

def when (e j : ℕ) (u : ℝ) : ℝ := x.date e j + u * (x.date e (j+1) - x.date e j)

theorem zero (e) : x.date e 0 = x.τ e := by simp [date, lab]

theorem endpt (e) : x.date e (K i) = x.τ (e+1) := (x.time_step e).symm

theorem date_step (e j) :
    x.date e (j+1) - x.date e j = x.ℓ e ^ 2 * (x.spot e 0 j).duration := by
  rw [date, date, lab, lab, x.time_succ]
  ring

theorem date_mono (e) {j k} (h : j ≤ k) (hk : k ≤ K i) :
    x.date e j ≤ x.date e k :=
  (x.base e).timeLab_mono (x.good.time_mono e h hk)

theorem date_le (e) {j} (hj : j < K i) : x.date e j ≤ x.date e (j+1) :=
  x.date_mono e (Nat.le_succ _) hj

theorem date_mem (e) {j} (hj : j ≤ K i) : x.date e j ∈ x.epoch e :=
  ⟨(x.zero e).symm.trans_le (x.date_mono e (Nat.zero_le _) hj),
    (x.date_mono e hj le_rfl).trans (x.endpt e).le⟩

theorem plate_sub {e j} (hj : j < K i) : x.plate e j ⊆ x.epoch e :=
  Icc_subset_Icc (x.date_mem e hj.le).1 (x.date_mem e hj).2

theorem when_lab (e j u) : x.when e j u = x.lab e (x.sliceTime e j u) := by
  rw [when, x.date_step, History.sliceTime, date, lab, lab]
  ring

theorem when_mem (e) {j u} (hj : j < K i) (hu : u ∈ Icc 0 1) :
    x.when e j u ∈ x.plate e j :=
  have h := sub_nonneg.mpr (x.date_le e hj)
  ⟨le_add_of_nonneg_right (mul_nonneg hu.1 h), by
    rw [when, ← le_sub_iff_add_le']
    exact mul_le_of_le_one_left h hu.2⟩

theorem U_lab (e t) :
    x.U e t = (x.F e).pull (x.v (x.lab e t)) := rfl

variable [Snapshots i]

theorem armed (e) {a j} (ha : a ≤ maxAge) (hj : j ≤ K i) : Armed i a j (x.spot e a j) :=
  Snapshots.armed (x.good.seen e ha hj)

theorem date_lt_iff (e) {j} (hj : j < K i) :
    x.date e j < x.date e (j+1) ↔ Positive i j := by
  rw [← sub_pos, x.date_step, mul_pos_iff_of_pos_left (sq_pos_of_pos (x.pos e))]
  exact (x.armed e (Nat.zero_le _) hj.le).duration_pos

theorem date_lt (e) {j} (hj : Positive i j) : x.date e j < x.date e (j+1) :=
  (x.date_lt_iff e hj.lt).mpr hj

theorem find_plate {e t} (ht : t ∈ x.epoch e) :
    ∃ j, Positive i j ∧ t ∈ x.plate e j := by
  rcases ht.1.eq_or_lt with rfl|h
  · have h0 : Positive i 0 := positive_zero i
    exact ⟨0, h0, (x.zero e).le, (x.zero e).symm.trans_le (x.date_lt e h0).le⟩
  obtain ⟨j, hj, ht⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (K i) (x.date e)
    (show t ∈ Ioc _ _ from ⟨(x.zero e).trans_lt h, ht.2.trans (x.endpt e).ge⟩))
  exact ⟨j, (x.date_lt_iff e (Finset.mem_range.mp hj)).mp (ht.1.trans_le ht.2), ht.1.le, ht.2⟩

theorem find_when {e t} (ht : t ∈ x.epoch e) :
    ∃ j, Positive i j ∧ ∃ u ∈ Icc 0 1, t = x.when e j u := by
  obtain ⟨j, hj, h⟩ := x.find_plate ht
  have hp := sub_pos.mpr (x.date_lt e hj)
  refine ⟨j, hj, (t - x.date e j) / (x.date e (j+1) - x.date e j),
    ⟨div_nonneg (sub_nonneg.mpr h.1) hp.le, (div_le_one hp).mpr
      (sub_le_sub_right h.2 _)⟩, ?_⟩
  rw [when, div_mul_cancel₀ _ hp.ne', add_sub_cancel]

omit [Snapshots i] in
theorem mesh {e j t} (hj : j < K i) (ht : t ∈ x.plate e j) :
    t - x.date e j ∈ Icc 0 (x.ℓ e ^ 2 * chilly 1 i) := by
  refine ⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 _).trans ?_⟩
  rw [x.date_step, ← x.good.cost.Lmesh]
  exact mul_le_mul_of_nonneg_left (x.good.mesh e hj.le) (sq_nonneg _)

end Track
end

namespace Track

/-! ## Exponential cost in age -/

/-- Nominal ratio from slot b to the newest slot in epoch e. -/
def stretch [Scale] (i b e : ℕ) := ratio i ^ (e - b)

theorem stretch_shift [Scale] (i b e r) : stretch i (b+r) (e+r) = stretch i b e := by
  rw [stretch, stretch, Nat.add_sub_add_right]

variable [Scale] {i b e : ℕ}

theorem stretch_self (i b) : stretch i b b = 1 := by simp [stretch]

theorem stretch_next (i) (h : b ≤ e) :
    stretch i b (e+1) = stretch i b e * ratio i := by
  rw [stretch, stretch, show e+1-b = e-b+1 by omega, pow_succ]

@[scoped trop_rule] theorem stretch_lb (i b e) :
    Trop.Trigger (stretch i b e) (1 ≤ stretch i b e) :=
  one_le_pow₀ (one_le_scalePower (by norm_num [HarmonicTransfer.Ex.N]) i)

variable [p : Params] [Separated p] [Funded i]

omit [Separated p] [Funded i] in
private theorem cost (b) :
    stretch i b (b + maxAge) = scalePower (HarmonicTransfer.Ex.N * p.B 1120) i * ratio i := by
  rw [stretch, Nat.add_sub_cancel_left, maxAge, pow_succ, Params.B, scalePower_mul_natCast,
    Pi.pow_apply]

-- Funded instance used by bank.
omit [Funded i] in
theorem retire_far (b) : high 952 i ≤ stretch i b (b + maxAge) := by
  rw [cost]
  bank []

omit [Funded i] in
theorem young (h : e ≤ b + maxAge + 1) : stretch i b e ≤ big 1121 i := by
  calc
    _ ≤ stretch i b (b + maxAge + 1) :=
      pow_le_pow_right₀ (by bank []) (Nat.sub_le_sub_right h _)
    _ ≤ _ := by
      rw [stretch_next i (Nat.le_add_right ..), cost]
      bank []

variable [Calendar] [Almanac] [Markers] [Cinema] (x : Track i)

theorem stretches (h : b ≤ e) :
    x.ℓ b ≤ x.ℓ e * stretch i b e ^ 2 ∧
    x.ℓ e ^ 2 ≤ x.ℓ b ^ 2 / stretch i b e := by
  induction e, h using Nat.le_induction with
  | base => simp [stretch_self]
  | succ e h ih =>
    rw [stretch_next i h]
    constructor
    · bank [ih.1, x.next_down e]
    · bank [ih.2, x.len_step e, (x.good.out_len e).2, (x.out e).pos]

end Track

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction

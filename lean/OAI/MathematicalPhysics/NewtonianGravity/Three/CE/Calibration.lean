module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.ResetSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Program
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

open Filter Metric NC Two Final
open scoped FastNormed FastCore

/-! ## Helper: concatenate rows of a fixed length -/

namespace Tile

section
variable (n k : ℕ)

/-- Tile index (use the last tile for the very last boundary). -/
def num (j : ℕ) := min (j / k) (n - 1)

/-- Index in tile. -/
def pos (j : ℕ) := j - num n k j * k

variable {n k} {j i u : ℕ}

theorem num_lt (hn : 0 < n) : num n k j < n :=
  (min_le_right _ _).trans_lt (by omega)

theorem lt (hi : i < n) (hu : u < k) : i * k + u < n * k :=
  (Nat.add_lt_add_left hu _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)

theorem at_index (hi : i < n) (hu : u < k) :
    num n k (i * k + u) = i ∧ pos n k (i * k + u) = u := by
  have d : (i * k + u) / k = i := (Nat.div_eq_iff (by omega)).mpr ⟨by omega, by omega⟩
  have m := min_eq_left (show i ≤ n - 1 by omega)
  unfold pos num
  rw [d, m, Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

theorem eq (n k j) : num n k j * k + pos n k j = j :=
  Nat.add_sub_of_le ((Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..))

theorem pos_lt (h : j < n * k) : pos n k j < k := by
  have hk : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < n * k)
  have hi := (Nat.div_lt_iff_lt_mul hk).mpr h
  have hu := Nat.mod_lt j hk
  rw [← Nat.div_add_mod j k, Nat.mul_comm k, (at_index hi hu).2]
  exact hu

private theorem last (hn : 0 < n) (hk : 0 < k) :
    num n k (n * k) = n - 1 ∧ pos n k (n * k) = k := by
  have h : num n k (n * k) = n - 1 := by
    rw [num, Nat.mul_div_cancel _ hk, min_eq_right (by omega)]
  refine ⟨h, ?_⟩
  rw [pos, h, Nat.sub_mul, one_mul, Nat.sub_sub_self (Nat.le_mul_of_pos_left k hn)]

theorem pos_le (hn : 0 < n) (hk : 0 < k) (h : j ≤ n * k) : pos n k j ≤ k := by
  rcases h.lt_or_eq with h | rfl
  · exact (pos_lt h).le
  · exact (last hn hk).2.le

end

variable {d : ℕ} {T : Type} (n k : ℕ) (p : ℕ → Trail d T)

/-- Concatenation of `n` rows of stride `k`. -/
def trail : Trail d T where
  len := n * k
  tag j := (p (num n k j)).tag (pos n k j)
  loc j := (p (num n k j)).loc (pos n k j)

/-- Concatenation with boundary arrows `a`. -/
structure Tiled (a : ℕ → Arr d) : Prop where
  count : 0 < n
  stride : 0 < k
  length (i) : i < n → (p i).len = k
  start (i) : i < n → (p i).start = a i
  stop (i) : i < n → (p i).stop = a (i + 1)

namespace Tiled
variable {n k p} {a} (h : Tiled n k p a) {i u : ℕ}
include h

private theorem stop_loc (hi : i < n) : (p i).loc k = a (i + 1) := by
  rw [← h.length i hi]
  exact h.stop i hi

private theorem boundary (hi : i ≤ n) :
    (trail n k p).loc (i * k) = a i := by
  dsimp only [trail]
  rcases hi.lt_or_eq with hi | e
  · obtain ⟨m, u⟩ := at_index hi h.stride
    rw [Nat.add_zero] at m u
    rw [m, u]
    exact h.start i hi
  · rw [e]
    have hn := h.count
    obtain ⟨m, u⟩ := last hn h.stride
    rw [m, u, h.stop_loc (by omega), Nat.sub_add_cancel hn]

theorem loc (hi : i < n) (hu : u ≤ k) :
    (trail n k p).loc (i * k + u) = (p i).loc u := by
  rcases hu.lt_or_eq with hu | e
  · dsimp only [trail]
    obtain ⟨m, u⟩ := at_index hi hu
    rw [m, u]
  · rw [e, ← Nat.succ_mul, h.boundary hi, h.stop_loc hi]

theorem first : (trail n k p).start = a 0 := by
  simpa only [Trail.start, zero_mul] using h.boundary (Nat.zero_le _)

theorem end_eq : (trail n k p).stop = a n :=
  h.boundary le_rfl

theorem trail_on {S : Track d T} {x r B ε}
    (hp : ∀ i, i < n → (p i).On S id x r B ε) :
    (trail n k p).On S id x r B ε where
  control j hj := by
    have hi : num n k j < n := num_lt h.count
    exact (hp _ hi).control _ ((pos_le h.count h.stride hj).trans_eq (h.length _ hi).symm)
  step j hj := by
    have hi : num n k j < n := num_lt h.count
    have hu : pos n k j < k := pos_lt hj
    have e := h.loc hi (show pos n k j + 1 ≤ k from hu)
    rw [← Nat.add_assoc, eq] at e
    rw [e]
    exact (hp _ hi).step _ (hu.trans_eq (h.length _ hi).symm)

end Tiled
end Tile

variable {D : Dim}

/-! ## Longitude slope from the mixed derivative -/

theorem first_bil (z : PC D.d) :
    Prim.bil 0 (first D) z = 0 ∧ Prim.bil 0 z (first D) = z.2 0 := by
  simp [Prim.bil_apply, first, Pi.single_apply]

/-- Take mixed derivatives to relate spin response and offset variation of yaw,
in the nonsymmetric gauge. `mixed` differentiates the exact equation for the
offset derivative of K. Eliminate its Hessian from the derivative of yaw.
At a fixed center, with spin response e and identity offset derivative,
this leaves scale times bil(z,e) - scale times bil(e,z). -/
theorem slope_identity {A : Arr D.d} {g : Prim D.d} {a : Param}
    (r : A.Reg g g (a, 0)) (gw : g.wt = 0)
    (fixed : A.f (a, 0) = 0)
    (spin : fderiv ℝ A.f (a, 0) (ej, 0) = first D)
    (z) (dz : fderiv ℝ A.f (a, 0) (0, z) = z) :
    fderiv ℝ (A.yaw g) (a, 0) (0, z) = g.scale a * z.2 0 := by
  have mixed := AutoDiff.diffEq ℝ (r.exact_nhds.mono (fun _ h => h z)) (ej, 0)
  unfold Arr.yaw
  simp only [Prim.beta, Arr.fst_eval, Arr.snd_eval, smul_apply,
    smul_eq_mul, gw] at mixed ⊢

  fd [r.analytic_f, r.analytic_K, r.source.2] at mixed
  fd [r.analytic_f, r.analytic_K, r.source.2]
  rw [(r.analytic_K.contDiffAt.isSymmSndFDerivAt le_rfl).eq, mixed]
  simp [fixed, spin, dz, (first_bil (D := D) z).1, (first_bil (D := D) z).2]

variable (x : Scene D)

/-! ## Frame after a number of calls -/

/-- Prefix with through bias. -/
def frame (p : Priv D) (i j : ℕ) := x.pref p i * x.slip p j

abbrev innerCount (p : Priv D) (i : ℕ) := i * x.both p.n

/-- Frame as of a row boundary. -/
def entry (p i) := x.frame p i (x.innerCount p i)

/-- Final summary with all biases. -/
def core (p : Priv D) := x.frame p (x.count p.n) (x.total p.n)

private theorem entry_zero (p : Priv D) : x.entry p 0 = 1 := by
  rw [entry, innerCount, zero_mul, frame, pref, slip, drift_zero, one_mul]

private theorem entry_step (p : Priv D) (i) :
    x.entry p (i + 1) =
      x.call (p, i) * x.slip p (x.both p.n) * x.entry p i := by
  have e : x.innerCount p (i + 1) = x.both p.n + x.innerCount p i := by
    rw [innerCount, Nat.succ_mul, Nat.add_comm]
  unfold entry frame
  rw [pref, e, mul_assoc, mul_assoc, ← mul_assoc (x.slip p (x.both p.n)), slip_comm,
    mul_assoc (x.pref p i)]
  rw [slip, drift_add]

namespace Ready
variable {x} {p : Priv D} (h : x.Ready p)
include h

theorem frame_center {i} (hi : i ≤ x.count p.n) (j) :
    (x.frame p i j).eval (x.origin p) = x.origin p := by
  rw [frame, Arr.eval_mul, slip_eval]
  exact h.pref_center hi

theorem frame_control {i j} (hi : i ≤ x.count p.n) (hj : j ≤ x.total p.n) :
    Controlled (x.g p) (x.frame p i j) id (x.origin p)
      (x.r p 30180) (x.b p 30160) := by
  have b : (j : ℝ) ≤ x.b p 31800 := (Nat.cast_le.mpr hj).trans h.toHere.total
  refine (h.toHere.slip_right b ?_ (h.pref_control hi)).mono ?_
  · power_bound h.hb; cost
  · power_bound h.hb; cost

theorem core_control :
    Controlled (x.g p) (x.core p) id (x.origin p)
      (x.r p 30100) (x.b p 30100) :=
  ((h.frame_control le_rfl le_rfl).shrink (by power_bound h.hb; cost)).mono
    (by power_bound h.hb; cost)

theorem inner_count {i} (hi : i ≤ x.count p.n) :
    x.innerCount p i ≤ x.total p.n := by
  rw [h.toHere.total_eq]
  exact (Nat.mul_le_mul_right _ hi).trans (Nat.le_add_left ..)

theorem entry_control {i} (hi : i ≤ x.count p.n) :
    Controlled (x.g p) (x.entry p i) id (x.origin p)
      (x.r p 30180) (x.b p 30160) :=
  h.frame_control hi (h.inner_count hi)

end Ready

/-! ## Calibration at the center -/

private abbrev allSlip (p : Priv D) := x.slip p (x.total p.n)

private abbrev biasClock (p) := (x.allSlip p).clock (x.g p) (x.origin p)
private abbrev biasYaw (p) := (x.allSlip p).yaw (x.g p) (x.origin p)

namespace Ready
variable {x} {p : Priv D} (h : x.Ready p)
include h

open Finset

private theorem movement (v z) :
    Move (x.g p) (x.core p) (x.origin p) (x.origin p)
      (v, z) (v, z + (x.response p).V v)
      (x.biasYaw p + ∑ i ∈ range (x.count p.n), x.angle (p, i))
      (x.biasClock p + ∑ i ∈ range (x.count p.n), x.duration (p, i)) := by
  rw [← h.toAmplified.sum_kick]
  refine (h.pref_move le_rfl _ _).mul ⟨h.calm.drift_reg h.param _ _, drift_eval .., ?_, rfl, rfl⟩
  rw [slip_eval, fderiv_id]
  rfl

private theorem core_center : (x.core p).f (x.origin p) = 0 :=
  congrArg Prod.snd (h.movement 0 0).eval

private theorem linear (v z) :
    fderiv ℝ (x.core p).f (x.origin p) (v, z) = z + (x.response p).V v :=
  (h.movement v z).snd

private theorem slope (z) :
    fderiv ℝ ((x.core p).yaw (x.g p)) (x.origin p) (0, z) =
      (x.g p).scale (x.a p) * z.2 0 :=
  slope_identity (h.movement 0 0).reg rfl h.core_center
    (by rw [h.linear, zero_add, h.toAmplified.response_good.spin])
    z (by rw [h.linear, map_zero, add_zero])

private theorem longitude :
    |(x.core p).yaw (x.g p) (x.origin p) - totalYaw (x.lap p) - x.u.target x.k p|
      ≤ P p (-1.004 * x.k.A) := by
  rw [(h.movement 0 0).yaw, sub_right_comm, add_sub_right_comm]
  exact h.dial.near

private theorem biasClock_le : |x.biasClock p| ≤ x.b p 31400 := by
  have c := h.toHere.slip h.toHere.total le_rfl
  have z : x.origin p ∈ ball (x.origin p) (x.r p 40000) := mem_ball_self (by positivity)
  have hk : ‖(x.allSlip p).K (x.origin p)‖ ≤ x.b p 31500 := c.K_bound.bound _ z
  have hy : ‖x.biasYaw p‖ ≤ x.b p 31500 := c.yaw_bound.bound _ z
  have hj : ‖(x.origin p).1.1‖ ≤ x.b p 55000 := h.j
  rw [Scene.biasClock, Arr.clock]
  power_bound h.hb [hk, hy, hj]; cost

private theorem long (t : x.u = .tick) :
    x.mark (p, 3) x.fwd ∈ x.l.longDom p.n ∧
      2 * P p x.k.ρ ≤ x.duration (p, 3) := by
  have e := (h.row (Layout.count_ge ..)).valid.long (x.chip (p, 3))
    ((Layout.who_long ..).mpr ⟨t, rfl⟩)
  have f : x.fwd = true := by rw [fwd, t]; rfl
  rw [duration, f]
  exact e

private theorem clock_long (t : x.u = .tick) :
    P p x.k.ρ ≤ (x.core p).clock (x.g p) (x.origin p) := by
  let rest := (range (x.count p.n)).erase 3
  have b : |∑ i ∈ rest, x.duration (p, i)| ≤ (x.count p.n : ℝ) * x.b p 39000 := by
    have c : rest.card ≤ x.count p.n := (card_erase_le ..).trans_eq (card_range _)
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le_of_le rest (n := fun _ => x.b p 39000) ?_).trans ?_
    · intro i hi
      obtain ⟨ne, mem⟩ := mem_erase.mp hi
      exact (h.row (mem_range.mp mem)).valid.short _ _
        (fun e => ne ((Layout.who_long ..).mp e).2)
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (by positivity)
  have pay : x.b p 31400 + (x.count p.n : ℝ) * x.b p 39000 ≤ P p x.k.ρ := by
    power_bound h.hb [h.count]
    · positivity
    · cost
  rw [(h.movement 0 0).clock, ← add_sum_erase _ _ (mem_range.mpr (Layout.count_ge ..))]
  est [h.biasClock_le, b, pay, (h.long t).2]

end Ready

/-! ## Tiling -/

def piece (p : Priv D) (i) :=
  (x.rowPath (p, i)).right (x.entry p i)

def trail (p : Priv D) :=
  Tile.trail (x.count p.n) (x.stride p.n) (x.piece p)

abbrev margin (p : Priv D) := P p (-0.9038 * x.k.A)

theorem count_pos (n) : 0 < x.count n :=
  lt_of_lt_of_le (by decide) (Layout.count_ge ..)

def long (p : Priv D) := 3 * x.stride p.n + x.halfLen p.n

private theorem half_lt (n) : x.halfLen n < x.stride n :=
  Nat.lt_succ_of_le (Nat.le_add_left ..)

private theorem long_lt (p : Priv D) : x.long p < (x.trail p).len :=
  Tile.lt (Layout.count_ge ..) (x.half_lt _)

namespace Active
variable {x} {p : Priv D} (h : x.Active p)
include h

private theorem tiled :
    Tile.Tiled (x.count p.n) (x.stride p.n) (x.piece p)
      (fun i => x.seatArrow p i * x.entry p i) where
  count := x.count_pos _
  stride := x.stride_pos _
  length _ hi := (h.working _ hi).row_len
  start i hi := congrArg (· * x.entry p i) (h.working i hi).row_start
  stop i hi := by
    rw [piece, Trail.right_stop, (h.working i hi).row_stop,
      x.entry_step, mul_assoc]

theorem margin_le : x.margin p ≤ x.r p 30180 := by
  power_bound h.hb; cost

theorem shift {i} (hi : i < x.count p.n) :
    ABound (x.margin p) (fun z => (x.entry p i).eval z - x.origin p)
      (x.origin p) (x.rowRad p / 4) := by
  refine ((h.toReady.entry_control hi.le).movement
    (h.toReady.frame_center hi.le _) h.margin_le).mono ?_
  power_bound h.hb
  · positivity
  · cost

/-- Pull the row trail bounds back through the preceding prefix with bias,
then concatenate. Still a little margin for Lipschitz estimates. -/
theorem trail_on :
    (x.trail p).On (x.track p) id (x.origin p) (x.margin p) (x.b p 30100) (x.tol p) := by
  refine h.tiled.trail_on fun i hi => ?_
  have e := (h.toReady.entry_control hi.le).shrink h.margin_le
  have lt : x.rowRad p / 4 < x.rowRad p := by est [show 0 < x.rowRad p by positivity]
  refine ((h.working i hi).row_on.right_base e (h.shift hi) lt).mono ?_ le_rfl
  power_bound h.hb; cost

private theorem special (j) :
    (x.trail p).tag j = Lab.special x.E ↔ x.u = .tick ∧ j = x.long p := by
  dsimp only [trail, Tile.trail]
  rw [piece, Trail.right_tag, (h.working _ (Tile.num_lt (x.count_pos _))).special]
  dsimp only
  constructor
  · rintro ⟨m, t, n⟩
    have e := Tile.eq (x.count p.n) (x.stride p.n) j
    rw [m, n] at e
    exact ⟨t, e.symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨n, m⟩ := Tile.at_index (Layout.count_ge x.k p.n) (x.half_lt p.n)
    exact ⟨m, t, n⟩

private theorem match_near :
    dist (x.mark (p, 3) x.fwd).2 (((x.trail p).loc (x.long p)).f (x.origin p)) ≤
      P p (-x.k.syn) := by
  have i : 3 < x.count p.n := Layout.count_ge ..
  have row := h.working 3 i
  rw [trail, long, h.tiled.loc i (x.half_lt _).le, piece, Trail.right_loc,
    row.at_raw, ← Arr.snd_eval, Arr.eval_mul, entry, h.toReady.frame_center i.le,
    Arr.eval_mul, half, slip_eval, ← gate_eval, dist_comm, dist_eq_norm]
  have b := (row.toRow.dock_diff x.fwd).fst.bound _ (mem_ball_self (by positivity))
  exact b.trans (show P p (-x.k.hi 29480) ≤ _ by power_bound h.hb; cost)

end Active

/-! ## Reset plan -/

def reset (p : Priv D) : Reset D (Lab.Tag x.E) where
  trail := x.trail p
  core := x.core p
  response := x.response p
  laps := x.lap p

def plan : ResetPlan x.E where
  ops := x.ops
  run := x.reset
  long := x.long

namespace Active
variable {x} {p : Priv D} (h : x.Active p)
include h

private theorem start : (x.trail p).start = x.plan.src x.l x.k x.u p := by
  rw [trail, h.tiled.first, entry_zero, mul_one, seatArrow, Layout.cut, Nat.sub_zero]
  dsimp only [ResetPlan.src, plan]
  rw [h.size]
  cases x.u.fwd
  · rfl
  · rw [Bool.cond_true, Nat.zero_mul, Nat.add_zero]; rfl

private theorem stop :
    (x.trail p).stop =
      x.plan.dst x.l x.k x.u p * (x.plan.extra x.l x.k x.u p.job)⁻¹ * x.core p := by
  have dst : x.seatArrow p (x.count p.n) = x.plan.dst x.l x.k x.u p := by
    rw [seatArrow, Layout.cut]
    dsimp only [ResetPlan.dst, plan]
    rw [h.size, count, Nat.sub_self]
    cases x.u.fwd
    · rw [Bool.cond_false, Nat.zero_mul, Nat.add_zero]; rfl
    · rfl
  have extra : x.plan.extra x.l x.k x.u p.job = x.slip p (x.outside p.n) := by
    dsimp only [ResetPlan.extra, plan]
    rw [h.size]; rfl
  have e : x.core p = x.slip p (x.outside p.n) * x.entry p (x.count p.n) := by
    unfold core entry frame
    rw [← mul_assoc, slip_comm, mul_assoc,
      h.toHere.total_eq, slip, drift_add]
  rw [trail, h.tiled.end_eq, dst, extra, e, mul_assoc, inv_mul_cancel_left]

private theorem calibrated :
    (x.reset p).Calibrated x.k (scaleL p.n) (x.track p) (x.a p)
      (x.u.target x.k p) (x.plan.src x.l x.k x.u p) (x.plan.dst x.l x.k x.u p)
      (x.plan.extra x.l x.k x.u p.job) where
  start := h.start
  stop := h.stop
  length := h.toHere.length
  on := (h.trail_on.shrink (by power_bound h.hb; cost)).mono le_rfl (by power_bound h.hb; cost)
  control := h.toReady.core_control
  good := h.toAmplified.response_good
  center := h.toReady.core_center
  linear := h.toReady.linear
  longitude := h.toReady.longitude
  slope := h.toReady.slope

theorem trace : x.plan.Trace x.l x.k x.u p where
  calibrated := h.calibrated
  special j _ := h.special j
  full t := {
    lt := x.long_lt p
    match_near := by
      dsimp only [plan, reset]
      exact ⟨_, (h.toReady.long t).1, h.match_near⟩
    duration := h.toReady.clock_long t
  }

end Active

/-! ## Discrete access -/

theorem runs_len : Runs .nc x.W (fun p => (x.trail p).len) :=
  (Layout.runs_count x.k Runs.n IsPoly.self).mul (x.runs_stride Runs.n IsPoly.self)

theorem runs_long : Runs .nc x.W x.long :=
  ((Runs.const 3).mul (x.runs_stride Runs.n IsPoly.self)).add (x.runs_halfLen Runs.n IsPoly.self)

abbrev num (p : Priv D) := Tile.num (x.count p.n) (x.stride p.n)
abbrev pos (p : Priv D) := Tile.pos (x.count p.n) (x.stride p.n)

theorem num_lt (p j) : x.num p j < x.count p.n :=
  Tile.num_lt (x.count_pos _)

theorem Active.pos_le {x : Scene D} {p} (h : x.Active p)
    {j} (hj : j ≤ (x.trail p).len) :
    x.pos p j ≤ (x.rowPath (p, x.num p j)).len := by
  rw [(h.working _ (x.num_lt _ _)).row_len]
  exact Tile.pos_le (x.count_pos _) (x.stride_pos _) hj

section
variable {α : Type} {ctx : Ctx α} {p : α → Priv D} (e : Ext x.K ctx p)
    {j : α → ℕ} (rj : Runs .nc ctx j)
include e rj

theorem runs_num : Runs .nc ctx (fun a => x.num (p a) (j a)) := by
  have r : Runs .nc x.K Priv.n := Runs.n
  have s := (x.runs_stride r IsPoly.self).lift e
  have c := (Layout.runs_count x.k r IsPoly.self).lift e
  exact (rj.div s).minNat (c.sub (.const _))

theorem runs_pos : Runs .nc ctx (fun a => x.pos (p a) (j a)) := by
  have r : Runs .nc x.K Priv.n := Runs.n
  unfold pos Tile.pos
  exact rj.sub ((x.runs_num e rj).mul ((x.runs_stride r IsPoly.self).lift e))

theorem ext_num : Ext x.R ctx (fun a => (p a, x.num (p a) (j a))) :=
  x.toRow e (x.runs_num e rj) (Eventually.of_forall fun _ => x.num_lt ..)

theorem access_tag (hj : ∀ᶠ a in ctx.l, j a < (x.trail (p a)).len) :
    Runs (middle x.k) ctx (fun a => (x.trail (p a)).tag (j a)) := by
  have t := x.ext_num e rj
  refine x.access_row_tag t (x.runs_pos e rj) ?_
  filter_upwards [t.tendsto.eventually x.working, hj] with a h hj
  rw [h.row_len]
  exact Tile.pos_lt hj

end

/-!
## Prediction

Here we finish by predicting arbitrary slots and core.
At supplied high accuracy, first approximate the iterated map to
the row entrance. Evaluate the row's nominal path there by exact
access, using a Lipschitz estimate for the resulting error.
Then use Lipschitz also with respect to the reset input to
reconcile input and output precisions in `Predict`.
-/

variable {α : Type} {ctx : Ctx α}

abbrev rate := x.k.lo 28500
abbrev accuracy := x.k.hi 28500

abbrev err (p : Priv D) := P p (-x.k.hi 28600)
abbrev errSlot (p : Priv D) := P p (-x.k.hi 28550)

-- The requested domain.
abbrev disk (p : Priv D) := closedBall (x.origin p) (P p (-0.905 * x.k.A))

-- Larger, to accommodate input precision.
abbrev buffer (p : Priv D) := closedBall (x.origin p) (P p (-0.904 * x.k.A))

namespace Active
variable {x} {p} (h : x.Active p)
include h

theorem small {z} (hz : z ∈ x.buffer p) :
    z ∈ ball (x.origin p) (x.margin p) :=
  closedBall_subset_ball (by power_bound h.hb; cost) hz

theorem parameter {z} (hz : z ∈ x.buffer p) : dist z.1 x.l.ref ≤ x.l.rad / 2 :=
  h.toHere.inner_param (by power_bound h.hb; cost) (h.small hz)

/-! ### Prediction of a row entrance frame -/

theorem frame_eq {z} (hz : z ∈ x.buffer p) {i} (hi : i ≤ x.count p.n) (j) :
    readout (x.g p) (x.frame p i j) z =
      (0, (readout (x.g p) (x.slip p j) z).2) + readout (x.g p) (x.pref p i) z := by
  have reg : (x.pref p i).Reg (x.g p) (x.g p) z :=
    (h.toReady.pref_control hi).regular _
      (ball_subset_ball h.margin_le (h.small hz))
  rw [frame, readout_mul _ (h.calm.drift_reg (h.parameter hz) _ _), drift_eval]
  rwa [drift_eval]

end Active

theorem predict_frame
    {p} (e : Ext x.K ctx p) {z} (rz : RunsR .nc ctx z)
    (hz : ∀ᶠ a in ctx.l, z a ∈ x.buffer (p a))
    {i j} (ri : Runs .nc ctx i) (rj : Runs .nc ctx j)
    (hi : ∀ᶠ a in ctx.l, i a ≤ x.count (p a).n) :
    ∃ y, RunsR (middle x.k) ctx y ∧
      ∀ᶠ a in ctx.l,
        dist (readout (x.g (p a)) (x.frame (p a) (i a) (j a)) (z a)) (y a) ≤ x.err (p a) := by
  have act := e.tendsto.eventually x.active
  have w : Ext x.W ctx p := x.extK.trans e
  obtain ⟨_, r, g⟩ := x.predict_pref w ri rz hi hz
  have s := x.access_slip w rj rz.up ((act.and hz).mono fun _ h => h.1.parameter h.2)
  refine ⟨_, (RunsR.zero.pair s.snd).add r, ?_⟩
  filter_upwards [act, hz, hi, g] with a h z i g
  rwa [h.frame_eq z i, dist_add_left]

/-! ### Using a row entrance prediction for an arbitrary slot -/

abbrev Output (D : Dim) := PC D.d × ℝ × ℝ

def arg (z : Loc D.d) (y : Output D) : Loc D.d := (z.1, y.1)

namespace Active
variable {x} {p} (h : x.Active p)
    {z} (hz : z ∈ x.buffer p) {i} (hi : i < x.count p.n)
include h hz hi

private theorem reaches :
    (x.entry p i).eval z ∈ closedBall (x.origin p) (x.rowRad p / 4) :=
  mem_closedBall_iff_norm.mpr ((h.shift hi).bound _ (h.small hz))

variable {y : Output D} (near : dist (readout (x.g p) (x.entry p i) z) y ≤ x.err p)
include near

omit h hz hi in
private theorem arg_near : dist ((x.entry p i).eval z) (arg z y) ≤ x.err p := by
  rw [Prod.dist_eq]
  rw [Prod.dist_eq] at near
  exact max_le ((dist_self z.1).le.trans (by positivity)) ((le_max_left ..).trans near)

private theorem arg_mem : arg z y ∈ closedBall (x.origin p) (x.rowRad p / 2) := by
  have a := (dist_comm ..).trans_le (arg_near near)
  have r := mem_closedBall.mp (h.reaches hz hi)
  refine mem_closedBall.mpr ((dist_triangle ..).trans ((add_le_add a r).trans ?_))
  have e : x.err p ≤ x.rowRad p / 4 := by
    power_bound h.hb
    · positivity
    · cost
  est [e]

theorem arg_ok : arg z y ∈ x.RowBall (p, i) :=
  closedBall_subset_ball (half_lt_self (by positivity)) (h.arg_mem hz hi near)

theorem piece_err {u} (hu : u ≤ (x.rowPath (p, i)).len) :
    dist (readout (x.g p) ((x.piece p i).loc u) z)
      ((0, y.2) + readout (x.g p) ((x.rowPath (p, i)).loc u) (arg z y)) ≤
        x.errSlot p := by
  have pos : 0 < x.rowRad p := by positivity
  have half := half_lt_self pos
  have front := h.toReady.entry_control hi.le
  have back : Controlled (x.g p) _ id (x.origin p) (x.rowRad p) (x.b p 30170) :=
    (h.working i hi).row_on.control u hu
  have b := closedBall_subset_closedBall
    (show x.rowRad p / 4 ≤ x.rowRad p / 2 by est [pos]) (h.reaches hz hi)
  rw [piece, Trail.right_loc, readout_mul
    (back.regular _ (closedBall_subset_ball half b))
    (front.regular _ (ball_subset_ball h.margin_le (h.small hz)))]
  have g := back.bound.lip half b (h.arg_mem hz hi near)
  rw [sub_half] at g
  refine (dist_add_add_le ..).trans ((add_le_add
    (show _ ≤ x.err p from ?_) (g.trans (mul_le_mul_of_nonneg_left
      (arg_near near) (by positivity)))).trans ?_)
  · rw [Prod.dist_eq] at near ⊢
    exact max_le ((dist_self _).le.trans (by positivity)) ((le_max_right ..).trans near)
  · power_bound h.hb
    · positivity
    · cost

end Active

/-- Exact-input predictor (on the buffer) returning a real-computable approximant. -/
def AccessOnBuffer (ctx : Ctx α) (p : α → Priv D) (A : α → Arr D.d) : Prop :=
  ∀ {z}, RunsR .nc ctx z → (∀ᶠ a in ctx.l, z a ∈ x.buffer (p a)) →
    ∃ y, RunsR (middle x.k) ctx y ∧ ∀ᶠ a in ctx.l,
      dist (readout (x.g (p a)) (A a) (z a)) (y a) ≤ x.errSlot (p a)

theorem access_core {p} (e : Ext x.K ctx p) :
    x.AccessOnBuffer ctx p (fun a => x.core (p a)) := by
  intro z rz hz
  obtain ⟨y, r, g⟩ := x.predict_frame e rz hz
    ((Layout.runs_count x.k Runs.n IsPoly.self).lift e)
    ((x.runs_total Runs.n IsPoly.self).lift e)
    (Eventually.of_forall fun _ => le_rfl)
  refine ⟨y, r, ?_⟩
  filter_upwards [g, e.tendsto.eventually x.active] with a g h
  refine g.trans ?_
  power_bound h.hb; cost

theorem access_trail {p} (e : Ext x.K ctx p)
    {j} (rj : Runs .nc ctx j)
    (hj : ∀ᶠ a in ctx.l, j a ≤ (x.trail (p a)).len) :
    x.AccessOnBuffer ctx p (fun a => (x.trail (p a)).loc (j a)) := by
  intro z rz hz
  let i a := x.num (p a) (j a)
  have hi a : i a < x.count (p a).n := x.num_lt ..
  have ri : Runs .nc ctx i := x.runs_num e rj
  have rc : Runs .nc ctx (fun a => x.innerCount (p a) (i a)) :=
    ri.mul ((x.runs_both (show Runs .nc x.K Priv.n from Runs.n) IsPoly.self).lift e)
  obtain ⟨y, r, g⟩ := x.predict_frame e rz hz ri rc (Eventually.of_forall fun a => (hi a).le)
  have act := e.tendsto.eventually x.active
  have arg_ok : ∀ᶠ a in ctx.l, arg (z a) (y a) ∈ x.RowBall (p a, i a) := by
    filter_upwards [act, hz, g] with a h z near using h.arg_ok z (hi a) near
  have pos := (act.and hj).mono fun _ h => h.1.pos_le h.2
  have row := x.access_row (x.ext_num e rj)
    (rz.fst.up.pair r.fst) arg_ok (x.runs_pos e rj) pos
  refine ⟨_, (RunsR.zero.pair r.snd).add row, ?_⟩
  filter_upwards [act, hz, g, pos] with a h z near hp
  have result := h.piece_err z (hi a) near hp
  dsimp only [i, trail, Tile.trail, num, Scene.pos, arg] at result ⊢
  exact result

/-! ### Lipschitz transfer in the input -/

abbrev Safe (p : Priv D) (A : Arr D.d) :=
  Controlled (x.g p) A id (x.origin p) (x.margin p) (x.b p 30100)

namespace Active
variable {x} {p} (h : x.Active p)
include h

theorem core : x.Safe p (x.core p) :=
  h.toReady.core_control.shrink (by power_bound h.hb; cost)

theorem loc {j} (hj : j ≤ (x.trail p).len) : x.Safe p ((x.trail p).loc j) :=
  h.trail_on.control _ hj

theorem disk_mem {z} (hz : z ∈ x.disk p) : z ∈ x.buffer p :=
  closedBall_subset_closedBall (by power_bound h.hb; cost) hz

theorem bound {A} (ha : x.Safe p A) {z} (hz : z ∈ x.disk p) :
    ‖readout (x.g p) A z‖ ≤ P p 100 :=
  (ha.bound.bound _ (h.small (h.disk_mem hz))).trans (by power_bound h.hb; cost)

variable {q : ℝ} (hq : 0 ≤ q)
    {z} (hz : z ∈ x.disk p)
    {u} (hu : dist z u ≤ P p (-(q + 100)))
include hq hz hu

theorem in_buffer : u ∈ x.buffer p := by
  refine mem_closedBall.mpr ((dist_triangle ..).trans ((add_le_add
    ((dist_comm ..).trans_le hu) (mem_closedBall.mp hz)).trans ?_))
  power_bound h.hb; cost [hq]

theorem input_err {A} (ha : x.Safe p A) (cap : q ≤ x.accuracy)
    {y} (hy : dist (readout (x.g p) A u) y ≤ x.errSlot p) :
    dist y (readout (x.g p) A z) ≤ P p (-(q + 1)) := by
  have half : P p (-0.904 * x.k.A) ≤ x.margin p / 2 := by
    power_bound h.hb
    · positivity
    · cost
  have lip := ha.bound.lip (half_lt_self (by positivity))
    (closedBall_subset_closedBall half (h.disk_mem hz))
    (closedBall_subset_closedBall half (h.in_buffer hq hz hu))
  rw [sub_half] at lip
  rw [dist_comm]
  refine (dist_triangle ..).trans ((add_le_add
    (lip.trans (mul_le_mul_of_nonneg_left hu (by positivity))) hy).trans ?_)
  unfold accuracy at cap
  power_bound h.hb
  · positivity
  · cost [cap]

end Active

theorem middle_le : x.k.lo 31600 ≤ x.rate := by unfold rate; cost

/-- With a predictor on the buffer and analytic control, predict also for
approximate input on the small disk, losing a fixed 100 in the exponent. -/
theorem forecast {p} (e : Ext x.K ctx p)
    {A} (access : x.AccessOnBuffer ctx p A) (safe : ∀ᶠ a in ctx.l, x.Safe (p a) (A a))
    {q} (hq : 0 ≤ q) (cap : q ≤ x.accuracy)
    {z} (az : Approx .nc ctx (q + 100) z)
    (hz : ∀ᶠ a in ctx.l, z a ∈ x.disk (p a)) :
    Approx (.rate x.rate) ctx q
      (fun a => readout (x.g (p a)) (A a) (z a)) := by
  obtain ⟨w, r, near⟩ := az
  have n (a) : (p a).n = ctx.n a := e.n a
  simp only [← n] at near
  have act := e.tendsto.eventually x.active
  obtain ⟨y, ry, g⟩ := access (RunsR.unword r)
    ((act.and (hz.and near)).mono fun _ h => h.1.in_buffer hq h.2.1 h.2.2)
  refine ((ry.approx _).rate_mono x.middle_le).of_dist (x.tends (x.extK.trans e)) ?_
  filter_upwards [act, hz, near, safe, g] with a h z u s g
  rw [← n]
  exact h.input_err hq z u s cap g

/-! ## Packaging -/

abbrev ValidOp := x.plan.Valid x.S x.k x.u

theorem large : ∀ᶠ n in atTop, ∀ p, x.ValidOp n p → x.Active p := by
  filter_upwards [Priv.eventually_iff.mp (x.W.eventually_on.mp x.active)]
  rintro n h ⟨m, r, s⟩ ⟨rfl, g, l⟩
  exact h _ _ g l

/-- Obtain extension for eventually valid queries. Patching `n`
handles irrelevant instances without size equality. -/
theorem obtain_ext (ht : Tendsto ctx.n ctx.l atTop)
    {p} (r : Runs .nc ctx p) {P : α → ℕ → Priv D → Prop}
    (g : ∀ᶠ a in ctx.l, x.ValidOp (ctx.n a) (p a) ∧ P a (ctx.n a) (p a)) :
    ∃ v, Ext x.K ctx v ∧ ∀ᶠ a in ctx.l, P a (v a).n (v a) := by
  let v (a) := { p a with n := ctx.n a }
  have eq : p =ᶠ[ctx.l] v := g.mono fun a h => by simp [v, ← h.1.1]
  have g' := (g.and eq).mono fun a h => show
    x.ValidOp (v a).n (v a) ∧ P a (v a).n (v a) from by
      change x.ValidOp (ctx.n a) _ ∧ P a (ctx.n a) _
      rw [← h.2]
      exact h.1
  refine ⟨v, ?_, g'.mono fun _ => And.right⟩
  exact (Priv.ext_ctx (fun _ => rfl) ht (r.congr eq)
    (g'.mono fun _ h => h.1.2.1)).of_on (g'.mono fun _ h => h.1.2.2)

theorem predictD {T : Type} [Encode T] {f : Priv D → T}
    (r : Runs (.rate x.rate) x.W f) :
    PredictD x.rate (fun n p y => x.ValidOp n p ∧ y = f p) := by
  intro α C p y ht rp hv
  obtain ⟨_, e, g⟩ := x.obtain_ext (P := fun a _ p => y a = f p) ht rp hv
  exact (r.lift (x.extK.trans e)).congr (g.mono fun _ => Eq.symm)

theorem predicts_core :
    Predict x.rate x.accuracy 100 fun n p z y =>
      x.ValidOp n p ∧ z ∈ ResetPlan.domain x.l x.k n p ∧
      y = readout (x.l.g n) (x.core p) z where
  bound := by
    filter_upwards [x.large]
    rintro n large p z _ ⟨valid, z, rfl⟩
    have h := large p valid
    rw [← valid.1] at z ⊢
    exact h.bound h.core z
  approx := by
    intro q hq cap α C p z y ht rp az hv
    obtain ⟨_, e, g⟩ := x.obtain_ext (P := fun a n p =>
      z a ∈ ResetPlan.domain x.l x.k n p ∧
      y a = readout (x.l.g n) (x.core p) (z a)) ht rp hv
    exact (x.forecast e (x.access_core e)
      ((e.tendsto.eventually x.active).mono fun _ h => h.core)
      hq cap az (g.mono fun _ => And.left)).congr (g.mono fun _ h => h.2.symm)

theorem predicts_trail :
    PredictTrail x.rate x.accuracy x.ValidOp (ResetPlan.domain x.l x.k)
      x.l.g (fun _ p => x.trail p) where
  len := x.predictD x.runs_len.up
  tag := by
    intro α C w y ht r hv
    obtain ⟨_, e, g⟩ := x.obtain_ext (P := fun a _ p =>
      (w a).2 < (x.trail p).len ∧ y a = (x.trail p).tag (w a).2) ht r.fst hv
    exact ((x.access_tag e r.snd (g.mono fun _ => And.left)).rate_mono
      x.middle_le).congr (g.mono fun _ h => h.2.symm)
  loc := {
    bound := by
      filter_upwards [x.large]
      rintro n large ⟨p, j⟩ z _ ⟨valid, j, z, rfl⟩
      dsimp only at valid j z ⊢
      have h := large p valid
      rw [← valid.1] at z ⊢
      exact h.bound (h.loc j) z
    approx := by
      intro q hq cap α C w z y ht r az hv
      obtain ⟨_, e, g⟩ := x.obtain_ext (P := fun a n p =>
        (w a).2 ≤ (x.trail p).len ∧ z a ∈ ResetPlan.domain x.l x.k n p ∧
        y a = readout (x.l.g n) ((x.trail p).loc (w a).2) (z a)) ht r.fst hv
      exact (x.forecast e (x.access_trail e r.snd (g.mono fun _ => And.left))
        (((e.tendsto.eventually x.active).and g).mono fun _ h => h.1.loc h.2.1)
        hq cap az (g.mono fun _ h => h.2.1)).congr (g.mono fun _ h => h.2.2.symm)
  }

theorem predicts :
    x.plan.Predicts x.S x.l x.k x.u x.rate x.accuracy where
  trail := x.predicts_trail
  core := x.predicts_core
  laps := x.predictD (x.dial.runs_lap.rate_mono (by unfold rate; cost))
  long := x.predictD x.runs_long.up
  response := by
    intro α C p y ht r hv
    obtain ⟨_, e, g⟩ := x.obtain_ext (P := fun a _ p => y a = (x.response p).V) ht r hv
    have le : x.k.lo 33000 ≤ x.rate := by unfold rate; cost
    exact (((x.mixer.runs_V.lift (x.extK.trans e)).approx _).rate_mono le).congr
      (g.mono fun _ => Eq.symm)

theorem plan_spec : x.plan.Spec x.S x.l x.k x.u where
  short := (x.program.size.and
    ((Job.tendsto D).eventually (Layout.eventually_room x.k))).mono fun _ h => h.1.le.trans h.2
  index := x.program.index
  trace := x.W.eventually_on.mp (x.active.mono fun _ h => h.trace)
  predict := x.predicts
  length := x.runs_len

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

/-- Calibration, given the linear and gateway strip constructions. -/
public theorem calibration : LinearTheorem → GatewayTheorem → CalibrationTheorem :=
  of_solver fun x => ⟨x.plan, x.plan_spec⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

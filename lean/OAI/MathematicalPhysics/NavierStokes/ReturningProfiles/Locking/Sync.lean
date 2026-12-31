module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Decay
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Readout
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.History
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.MotionLocks

/-!
# Matched epochs

Physical payoff of locking, stronger than needed just for the
limit argument. In particular we can compare velocities everywhere,
throughout a pair of epochs.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField Set StableCascade.PhysicalCascade StableCascade.Calendar
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params] [Calendar] {i : ℕ}

namespace History

variable (h : History i)

/-- Interpolated time in one step (usually of positive duration). -/
def sliceTime (e j : ℕ) (s : ℝ) : ℝ :=
  h.time e j + s * (h.spot e 0 j).duration

omit [Scale] [Calendar] in
theorem sliceTime_eq (e j s) :
    h.sliceTime e j s = (1-s) * h.time e j + s * h.time e (j+1) :=
  (h.rig e).sliceTime_eq j s

theorem Good.sliceTime_mem [Almanac] [Markers] [Cinema] {h : History i} {p}
    (hh : h.Good p) (e) {j} (hj : j < K i) {s} (hs : s ∈ Icc 0 1) :
    h.sliceTime e j s ∈ Icc 0 (h.span e) :=
  Icc_subset_Icc (hh.time_mem e hj.le).1 (hh.time_mem e hj).2
    ((hh.rig e).sliceTime_mem hj.le hs)

end History

namespace Motion

/-- Kinematic estimates for an entire matched pair of epochs.

Comparisons of frame origins and boosts are in *local units*, an
essential feature when the slot is very old. Step duration errors are
relative, even on the finest steps. -/
structure Near {i : ℕ} (h : History i) (e : ℕ) (h' : History i) (e' : ℕ) (δ : ℝ) : Prop where
  arm : ∀ a ≤ maxAge, ∀ j ≤ K i,
    Locks (h.spot e a j).arm (h'.spot e' a j).arm δ
  place : ∀ a ≤ maxAge, ∀ j ≤ K i,
    Locks (h.place e a j) (h'.place e' a j) δ
  impulse : ∀ a ≤ maxAge, ∀ j ≤ K i,
    ‖(h.place e a j).boost - (h'.place e' a j).boost‖ ≤ δ
  out : Locks (h.out e) (h'.out e') δ
  time : ∀ j ≤ K i, |h.time e j - h'.time e' j| ≤ δ
  step : ∀ a ≤ maxAge, ∀ j ≤ K i,
    |(h.spot e a j).duration - (h'.spot e' a j).duration| ≤
      δ * (h.spot e a j).duration

/-- Motion price at comparison scale `σ`. -/
abbrev Switch (i : ℕ) (σ : ℝ) (h : History i) (e : ℕ) (g : History i) (f : ℕ) :=
  Near h e g f (σ / high 951.05 i)

theorem Near.mono [Almanac] [Markers] [Cinema] {i e f : ℕ} {h g : History i}
    {δ η : ℝ} (q : Near h e g f δ) {p} (hh : h.Good p) (hδη : δ ≤ η) :
    Near h e g f η where
  arm _ ha _ hj := (q.arm _ ha _ hj).weaken hδη
  impulse _ ha _ hj := (q.impulse _ ha _ hj).trans hδη
  place _ ha _ hj := (q.place _ ha _ hj).weaken hδη
  out := q.out.weaken hδη
  time _ hj := (q.time _ hj).trans hδη
  step _ ha _ hj := (q.step _ ha _ hj).trans
    (mul_le_mul_of_nonneg_right hδη ((hh.rig e).knot _ hj _ ha).nonneg)

end Motion

/-- Matched episodes in youngest coordinates. -/
structure Match (h : History i) (e : ℕ) (g : History i) (f : ℕ) (δ : ℝ) : Prop
    extends Motion.Near h e g f δ where
  speed : ∀ j < K i, ∀ s ∈ Icc 0 1, ∀ x,
    ‖h.U e (h.sliceTime e j s) x - g.U f (g.sliceTime f j s) x‖ ≤ δ

/-- In particular at epoch entrances. -/
theorem Match.start {h g : History i} {e f δ} (q : Match h e g f δ) (x) :
    ‖h.U e 0 x - g.U f 0 x‖ ≤ δ := by
  simpa [History.sliceTime] using
    q.speed 0 ((Nat.zero_le _).trans_lt (assign_lt i)) 0 (left_mem_Icc.mpr zero_le_one) x

/-- Exponential synchronization, comparing with a lag `r`. -/
def Synchronized (h g : History i) (r : ℕ) : Prop :=
  ∃ δ : ℕ → ℝ, ReturningProfiles.Decays δ ∧ ∀ e, Match h e g (e + r) (δ e)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

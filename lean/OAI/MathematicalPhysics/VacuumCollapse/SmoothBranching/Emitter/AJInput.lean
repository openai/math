module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenContact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJKit

/-!
# Stationary tests for Jacobi exponents and programmable precision

`JTest`: coarse growth tests on contact variations at all fixed rays of the limiting station.
`OnScore`: precise transfer data on the slowly evolving red ray. The hypotheses here
compare the actual steps on slope space to predicted red centers and frames. All errors
are allowed at the reciprocal log log scale in seam index.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology Slope
open scoped Asymptotics

/-- Powers on `S` unbounded after scaling by powers of `r` (`r > 0`). -/
def Grows {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) (S : Submodule ℝ X) (r : ℝ) : Prop :=
  ∀ C : ℝ, ∃ x ∈ S, ∃ n : ℕ, C * r ^ n * ‖x‖ < ‖(A ^ n) x‖

variable {p : Profile}

/-- Frequency decay rate corresponding to an affine speed ratio. -/
def Station.k (s : Station p) (z : Z) : ℝ :=
  2 + Real.log (theta s.g 0 z p.P) / p.P

/-- Growth test at a stationary phase on the four contact dimensions. -/
def Station.grows (s : Station p) (z : Z) (r : ℝ) : Prop :=
  Grows (fderiv ℝ s.step z) (Slope.contact s.g 0 z) r

/-- Stationary tests for all non-red fixed points.

Either the exponential rate on contact variations is strictly higher than 1 (bridge);
or the frequency decay rate is at least that at red, the contact expansion exponent
is at least the frequency decay rate, and strictly below 1 (sink).

At red, even the full derivative has slower growth than rate 1 (`Good`). -/
structure JTest (s : Station p) : Prop where
  slice (t) : t ∈ uIcc 0 p.P → ∀ x ∈ p.D, Sliced (s.g (tx t x))
  fixed (z) : Stays s.g 0 z p.P p.D → b s.g 0 z = 0 → s.step z = z → z ≠ s.z →
    (∃ r > Real.exp p.P, s.grows z r) ∨
    (2 - p.d ≤ s.k z ∧ s.grows z (Real.exp (p.P * s.k z)) ∧
      ∃ r > 0, r < Real.exp p.P ∧ ¬s.grows z r)

/-- Window slices available for using the geodesic comparison in the chart. -/
def Slices (g : MatField) (D : Set (V 3)) : Prop :=
  ∀ t ≥ 0, ∀ x ∈ D, Sliced (g (tx t x))

/-- Predicted-red coordinates. -/
structure Score where
  center : ℕ → Z
  Q : ℕ → Z →L[ℝ] V 4
  Qlim : Z →L[ℝ] V 4
  diag : ℕ → V 4

/-- Projected transfer error across one window. -/
def Score.err (c : Score) (s : Station p) (g : MatField) (n : ℕ) (z : Z) (v : Z) : V 4 :=
  let out := fderiv ℝ (fun y => flow (s.window g n) 0 y p.P) z v
  c.Q (n + 1) out - c.diag n * c.Q n v

/-- A score for the red seam, including actual-chamber step estimates valid
even at states near the predicted centers.

* The centers approach stationary red; steps follow them approximately; they are
approximately null in seam window units.
* `Q` is a row of four covectors converging to a left eigenbasis on the limiting contact plane.
We don't require an exact eigenbasis at finite seams; we record how one step acts on these
coordinates, with the estimate allowed to use a different constant for each sequence of test
states. This action is approximately diagonal, first entry dominant.
* `r` prescribes approximate top log multipliers. -/
structure OnScore (s : Station p) (g : MatField) (c : Score) (r : ℕ → ℝ) : Prop where
  size : (fun n => Real.log (s.L (n + 1) / s.L n) + p.P) =O[atTop] Obs.rr
  approach : Tendsto c.center atTop (𝓝 s.z)
  step : (fun n => flow (s.window g n) 0 (c.center n) p.P - c.center (n + 1))
    =O[atTop] Obs.rr
  null : (fun n => b (s.window g n) 0 (c.center n)) =O[atTop] Obs.rr
  converges : Tendsto c.Q atTop (𝓝 c.Qlim)
  injective : ∀ x ∈ Slope.contact s.g 0 s.z, c.Qlim x = 0 → x = 0
  gap : ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, δ ≤ c.diag n 0 ∧
    ∀ i, i ≠ 0 → |c.diag n i| ≤ c.diag n 0 - δ
  rate : (fun n => Real.log (c.diag n 0) - r n) =O[atTop] Obs.rr
  affine (y : ℕ → Z) : (y - c.center) =O[atTop] Obs.rr →
    (fun n => theta (s.window g n) 0 (y n) p.P - s.θ) =O[atTop] Obs.rr
  action (y : ℕ → Z) : (y - c.center) =O[atTop] Obs.rr →
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ v, ‖c.err s g n (y n) v‖ ≤ C * Obs.rr n * ‖v‖

/-- Target log multiplier schedule. -/
def Profile.schedule (p : Profile) (f : Firmware) (scr : Script) (cal : Calendar)
    (reps : ℕ) (n : ℕ) : ℝ :=
  (1 - cal.alpha scr ((n : ℤ) * reps)) * (f.κ : ℝ) * p.P

class JacobiAnalysis : Prop where
  noFlatTide {p : Profile} {s : Station p} {g : MatField} :
    Good p s g → JTest s → Slices g p.D → NoFlatTide g p.D
  aj {p : Profile} {s : Station p} {g : MatField} {f : Firmware} {scr : Script}
      {cal : Calendar} {reps : ℕ} {c : Score} :
    f.Valid → f.Allows scr → f.Timed cal → 0 < f.lo → (f.κ < 1) →
    p.P = reps * cal.P → p.d = f.d → p.D = World.disk →
    Good p s g → s.Curvature true → JTest s →
    OnScore s g c (p.schedule f scr cal reps) →
    Tangential s.g s.z f.period f.κ scr.lim →
    s.MarksRed → Obs.AJInputs f scr p s.g g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

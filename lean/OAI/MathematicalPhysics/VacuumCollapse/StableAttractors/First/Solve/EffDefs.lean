module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Gentle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.ReductionAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Effective solves

Solver input and output vocabulary at the effective (not yet vacuum) stage,
for [V] C7 and C8. See `Eff` for the results. Stationary here means continuously self-similar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red

/-- Regularity allowance for stationary solutions (leaves room for reduction's `fuel`). -/
def fee (n : ℕ) : ℕ := 100000 + 100 * n

/-- Linear response prescription (`Frame.response`) on all dyadic periods, at level `n`
with cost uniform in the period. -/
def Fuel (n : ℕ) (u : Frame) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, 0 < k →
    ∃ R : Met →ₗ[ℝ] Frame,
      ∀ f : Met, f.Symm → Gear.Has k n f →
        (R f).Allowed false lip ∧
        u.response u.g (R f) = (f, 0) ∧
        Gear.Bd k n (R f) (C * Gear.norm k n f)

/-- Stationary solutions which can be used in slow cycles. -/
structure Usable (n : ℕ) (u : Frame) : Prop where
  reg : Gear.C (fee n) u
  css : Gear.CSS u
  allowed : u.Allowed false lip
  solved : u.err = 0
  temporal : Temp u.g
  pole : Pole u.g
  gentle : Gentle u.g (rate (n + 4000))
  fuel : ∀ j : ℕ, 10000 ≤ j → j ≤ n → Fuel (j + 4000) u

/-- Stationary solutions with mode density (expect from the spherical construction). -/
structure Seed (n : ℕ) (u : Frame) : Prop where
  reg : Gear.C n u
  css : Gear.CSS u
  allowed : u.Allowed false lip
  solved : u.err = 0
  temporal : Temp u.g
  pole : Pole u.g
  gentle : Gentle u.g (rate n)
  dense : u.DenseModes n

/-- Admissible input for a stationary correction. -/
def Admissible (p : ℕ) (x : Frame) : Prop :=
  Gear.Has 1 p x ∧ Gear.CSS x ∧ x.Allowed false lip

/-- Behavior at one point `(t, u)` along a path of seeds. A local "retraction"
in the sense that it produces usable solutions, fixes the seed and has strict
derivative in admissible stationary tangent directions, fixing such directions.
Also locally Lipschitz.

As used: `u` admissible (`p`); measure outputs at `q ≤ p`, within the regularity
guaranteed by `Usable`. -/
def Retracts (n p q : ℕ) (R : ℝ → Frame → Frame) (t : ℝ) (u : Frame) : Prop :=
  R t u = u ∧
  (∃ d C : ℝ, d > 0 ∧
    ∀ s x, Admissible p x → |s - t| < d → Gear.norm 1 p (x - u) < d →
      Usable n (R s x) ∧
      ∀ s' x', Admissible p x' → |s' - t| < d → Gear.norm 1 p (x' - u) < d →
        Gear.norm 1 q (R s x - R s' x') ≤ C * (|s - s'| + Gear.norm 1 p (x - x'))) ∧
  (∀ h : Frame, Admissible p h → u.derr h = 0 →
    ∀ ε : ℝ, ε > 0 →
      ∃ d : ℝ, d > 0 ∧ ∀ s x a,
        Admissible p x → |s - t| < d → Gear.norm 1 p (x - u) < d → |a| < d →
          Gear.norm 1 q (R s (x + a • h) - R s x - a • h) ≤ |a| * ε)

/-! ## Slow cycles -/

/-- Label variables for stationary profiles. -/
abbrev Panel := X 4 × ℝ

/-- Frozen profiles `u` (usable stationary solutions) for cycles `x`.
`y` are profile labels (`y t i` at parameter `t`, annulus `i`), changing slowly
from one annulus to the next. As label converges, cycle locally converges
to corresponding profile (`strip`). -/
structure Parade (n : ℕ) (k : ℋ ℕ) (D : Set (X 4)) (x : ℋ (X 4 → Frame))
    (K : Set Panel) (u : Panel → Frame) (y : ℋ (X 4 → ℤ → Panel)) : Prop where
  compact : IsCompact K
  usable (z : Panel) : z ∈ K → Usable n (u z)
  cont : Gear.ContinuousOn 1 (10 * n + 50000) u K
  labels : Ev (∀ t ∈ D, ∀ i, y t i ∈ K ∧ y t (i + k) = y t i)
  label_cont : Ev (∀ i, ContinuousOn (fun t => y t i) D)
  slow (t : ℋ (X 4)) (ht : Ev (t ∈ D)) (i : ℋ ℤ) :
    Cv (y t (i + 1) - y t i) 0
  strip (t : ℋ (X 4)) (ht : Ev (t ∈ D)) (i : ℋ ℤ) (z : Panel) (hz : z ∈ K) :
    Cv (y t i) z →
    Gear.StripLim (10 * n + 50000) (Gear.scale (2 ^ i) (x t)) (u z)

/-- Family of approximate cycles: small **total** error; frozen profiles. -/
structure Cyclic (n : ℕ) (k : ℋ ℕ) (D : Set (X 4)) (x : ℋ (X 4 → Frame)) : Prop where
  reg : Ev (∀ t ∈ D, Gear.Has k (10 * n + 50000) (x t) ∧ (x t).Allowed false lip)
  cont : Ev (Gear.ContinuousOn k (10 * n + 50000) x D)
  err (t : ℋ (X 4)) : Ev (t ∈ D) →
    Gear.o k (n + 4000) (x t).err 1
  parade : ∃ K u y, Parade n k D x K u y

/-- Cycles after correction. -/
def Closed (n : ℕ) (k : ℕ) (D : Set (X 4)) (x : X 4 → Frame) : Prop :=
  (∀ t ∈ D, Gear.Has k (n + 100) (x t) ∧ (x t).Allowed false lip ∧ (x t).err = 0) ∧
  Gear.ContinuousOn k (n + 100) x D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

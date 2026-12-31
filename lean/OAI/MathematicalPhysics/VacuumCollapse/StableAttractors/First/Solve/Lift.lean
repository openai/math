module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Atom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.EffDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear

/-!
# Local realization of low frequency atoms

Given low-frequency atom
data (`Atom.Choir`) we want a lift: a smoothing linear operator from tensor fields to Frames
(metric and commands, etc.), approximately realizing a multiple `D` of their positive
finite rank operator `proj`. Cost can be huge; error `ε` has to be small, after `D` is known.
Both quantified in operator norm, total (whole-period) Sobolev spaces. Require the estimates
on inputs satisfying the `Gear.Has` representative conditions; no symmetry hypothesis there.

Test realization at the level of **local** residuals: `Frame.response` at the base Frame
(with also a metric parameter) should give back the target in the main equation, zero
in auxiliaries, plus error small just at order zero. We want this even for variations
of the base or whole long cycles; uniformity expressed by freezing hypotheses
on sequences (see `Gear.Freeze`).

The three existence results are in `Lift` (see its module doc for a guide).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Lift

set_option autoImplicit false

open scoped FastAdditive FastGear

open Red

abbrev Op := Met →ₗ[ℝ] Frame

/-- Total Sobolev cost to high regularity, command constraints. -/
def Cost (vac : Bool) (e : ℝ) (k n : ℕ) (H : Op) (C : ℝ) : Prop :=
  ∀ f, Gear.Has k 0 f →
    (H f).Allowed vac e ∧ Gear.Bd k n (H f) (C * Mn k 0 f)

/-- Local response error for atom completion. -/
def Cert (A : Atom.Choir) (D ε : ℝ) (k : ℕ) (u : Frame) (g : Met) (H : Op) : Prop :=
  ∀ f, Gear.Has k 0 f →
    Gear.Bd k 0 (u.response g (H f) - (D • A.proj k f, 0)) (ε * Mn k 0 f)

/-- Equivariance under scaling. -/
def Equi (k : ℕ) (H : Op) : Prop :=
  ∀ f, Gear.Has k 0 f → ∀ a, 0 < a → H (Gear.scale a f) = Gear.scale a (H f)

/-- One label in parameter space per strip, periodic. -/
def Labels (K : Set Panel) (k : ℕ) (y : ℤ → Panel) : Prop :=
  ∀ i, y i ∈ K ∧ y (i+k) = y i

/-- Fixed-period response hypothesis: local exact response approximable
by smooth admissible tests. -/
structure DensePeriodic (vac : Bool) (e : ℝ) (k : ℕ) (u : Frame) (g : Met) : Prop where
  temporal : Temp u.g ∧ Temp g
  reg : Gear.Periodic k (u, g) ∧ Gear.C 5 (u, g)
  dense (f : Met) : Test k f →
    ∃ w₀ : Frame, u.response g w₀ = (f, 0) ∧
      ∃ w : ℋ Frame, Gear.Freeze 5 w w₀ ∧
        Ev (w.Allowed vac e ∧ Gear.Periodic k w ∧ Gear.C ⊤ w)

/-- Near stationary (CSS) data: one lift per period, good error for CSS
backgrounds sufficiently near. Uniform in the period. -/
structure Stationary (A : Atom.Choir) (D ε : ℝ) (n : ℕ) (u : Frame)
    (H : ℕ → Op) (C : ℝ) : Prop where
  cost (k) : 0 < k → Cost false lip k n (H k) C
  equi (k) : 0 < k → Equi k (H k)
  cert (k : ℋ ℕ) (x : ℋ Frame) (g : ℋ Met) :
    Ev (0 < k) → Ev (Temp x.g ∧ Temp g) →
    Ev (Gear.CSS (x, g)) → Gear.Freeze 5 (x, g) (u, u.g) →
    Ev (Cert A D ε k x g (H k))

/-- Fixed period, not requiring stationarity or equivariance. -/
structure Local (A : Atom.Choir) (D ε : ℝ) (vac : Bool) (e : ℝ) (k n : ℕ)
    (u : Frame) (bg : Met) (H : Op) (C : ℝ) : Prop where
  cost : Cost vac e k n H C
  cert (x : ℋ Frame) (g : ℋ Met) :
    Ev (Temp x.g ∧ Temp g) →
    Ev (Gear.Periodic k (x, g)) → Gear.Freeze 5 (x, g) (u, bg) →
    Ev (Cert A D ε k x g H)

/-- Slow cycles. The lift can depend on strip labels in a Lipschitz way
(sup distance). Cost bound for any labels; small error if labels vary slowly
and indicate stationary profiles locally approximating the background. -/
structure Loop (A : Atom.Choir) (D ε : ℝ) (n : ℕ) (K : Set Panel) (u : Panel → Frame)
    (H : ℕ → (ℤ → Panel) → Op) (C : ℝ) : Prop where
  cost (k) : 0 < k → ∀ y, Labels K k y → Cost false lip k n (H k y) C
  lip (k) : 0 < k → ∀ y, Labels K k y → ∀ y', Labels K k y' →
    ∀ d : ℝ, (∀ i, dist (y i) (y' i) ≤ d) →
    ∀ f, Gear.Has k 0 f →
      Gear.Bd k n (H k y f - H k y' f) (C * d * Mn k 0 f)
  cert (k : ℋ ℕ) (x : ℋ Frame) (g : ℋ Met) (y : ℋ (ℤ → Panel)) :
    Ev (0 < k) → Ev (Temp x.g ∧ Temp g) → Ev (Gear.Periodic k (x, g)) →
    Ev (Labels K k y) →
    (∀ i : ℋ ℤ, Cv (y (i+1) - y i) 0) →
    (∀ i : ℋ ℤ, ∀ z ∈ K, Cv (y i) z →
      Gear.Freeze 5 (Gear.scale (2^i) (x, g)) (u z, (u z).g)) →
    Ev (Cert A D ε k x g (H k y))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Lift

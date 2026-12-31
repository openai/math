module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFreq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderDefs

/-!
# Transport bounds on periodic cylinders (V E1, G2)

Conventions and specification predicates; estimates in `OpticAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Cyl

/-- Data relevant to ray transport, used at finite (not NSA scale) period.

Here `c` is the *signed* secular rate of log scale. Bounds at spatial
order j carry the factor

    exp(−c * elapsed time) * (frequency ratio) ^ (j − 1/2).

See `Wave.gain`.
-/
structure ER.Frozen.Optic (s : ER.Frozen) (g : ER.TenF) (P c lo hi : ℝ) : Prop where
  period : 0 < P
  good : ∀ x ∈ tube 1, GoodAt 4 (ER.tensor g) x
  periodic : Periodic g P
  a : COn 4 s.a (tube 1)
  lam : COn 4 s.lam (tube 1)
  f : COn 4 s.f (tube 1)
  periodic_a : Periodic s.a P
  periodic_lam : Periodic s.lam P
  periodic_f : Periodic s.f P
  log : ∃ l : X 4 → ℝ, COn 1 l (tube 1) ∧
    (∀ x ∈ tube 1, l (x + X.cons P 0) = l x + c * P) ∧
    ∀ x ∈ tube 1, ER.Raw.z (s.a x) = ER.grad4 l x
  damp : ∃ n : X 4 → ER.Norms, COn 1 n (tube 1) ∧ Periodic n P ∧
    ∀ x ∈ tube 1, s.Damped g n x
  freq : Freq (ER.tensor g) (tube 1) lo hi
  low : -1 ≤ lo
  high : hi ≤ 1

namespace ER.Frozen

/-- Interior damping and redshift in a frame of log-scale rate −1.
See `Red.reduced` etc. in OpticAPI for decay exponents. -/
structure Red (s : ER.Frozen) (g : ER.TenF) (P κ : ℝ) (r : ℕ) : Prop
    extends s.Optic g P (-1) (-κ - 0.02 * κ^2) (-κ + 0.02 * κ^2) where
  pos : 0 < κ
  small : κ < 0.001
  window : |1 / κ - r| < 1/10

/-- Exterior damping and blueshift in a frame of log-scale rate 1. -/
structure Blue (s : ER.Frozen) (g : ER.TenF) (P κ : ℝ) (r : ℕ) : Prop
    extends s.Optic g P 1 (0.001 * κ) (0.02 * κ) where
  pos : 0 < κ
  small : κ < 0.001
  window : |1 / κ - r| < 1/10

end ER.Frozen

namespace Wave

open Ray (Phase)
open scoped Matrix.Norms.Elementwise
variable {ι : Type}

/-- Criterion to apply transport bounds also to other equations
(e.g. on a full torus). -/
structure LinearEq.OpticLike [Fintype ι] (L R : LinearEq ι) : Prop where
  reg : COn 2 L (tube 1)
  prin : EqOn L.prin R.prin (tube 1)
  b : ∀ x ∈ tube 1, (L x).b = (R x).b

/-- Rays trapped in both directions. -/
def Trapped (q : X 4 → WP) (e : Bool) (a : ℝ) (z : Phase 3) : Prop :=
  z.2 ≠ 0 ∧
  (∀ t, Ode.Flows (fun r => Ray.hamil (ham q e r)) a t z) ∧
  ∀ t, (traj q e a t z).1 ∈ ball 1

/-- Weight for transport. -/
def gain (c : ℝ) (q : X 4 → WP) (e : Bool) (j a b : ℝ) (z : Phase 3) : ℝ :=
  Real.exp (-c * (b-a)) *
    (Ray.freq (traj q e a b z) / Ray.freq z) ^ (j - 1/2)

variable [Fintype ι] [DecidableEq ι]

/-- Uniform bound on forward segments of the given cylinder. -/
def GainBound (L : LinearEq ι) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ e j a b z, a ≤ b → RayStays L.prin (ball 1) a b e z →
    ‖weightedTransport L e j a b z‖ ≤ C * gain c L.prin e j a b z

/-- Uniform strict upper rate on forward segments. -/
def UpperRate (L : LinearEq ι) (j ρ : ℝ) : Prop :=
  ∃ r < ρ, ∃ C : ℝ, 0 < C ∧ ∀ e a b z, a ≤ b →
    RayStays L.prin (ball 1) a b e z →
    ‖weightedTransport L e j a b z‖ ≤ C * Real.exp (r * (b - a))

end Wave

namespace ER

open Ray (Phase)
open Wave
open scoped Matrix.Norms.Elementwise

/-- Conditions on the TT projector: image Lorenz, kills gauges,
identity on Lorenz modulo gauges. -/
structure LiftsTT (g : Ten ℝ) (ξ : X 4) (A : Matrix IdS IdS ℝ) : Prop where
  lorenz : ∀ v, Raw.symC (invTen g) ξ (A.mulVec v) = 0
  kill : ∀ v, A.mulVec (Raw.symJ g ξ v) = 0
  lift : ∀ v, Raw.symC (invTen g) ξ v = 0 → ∃ w, v - A.mulVec v = Raw.symJ g ξ w

abbrev WeakField := ℝ → Phase 3 → Matrix IdS IdS ℝ

/-- Projector field at a trapped point, splitting transport
into a weak part (TT) controlled by the gain factor in both
directions, and a fast part with extra forward decay. -/
structure SplitAt (L : LinearEq IdS) (g : TenF) (e : Bool) (P c C : ℝ)
    (A : WeakField) (a : ℝ) (z : Phase 3) : Prop where
  idem : A a z * A a z = A a z
  shift : A (a + P) z = A a z
  dil : ∀ r : ℝ, 0 < r → A a (Ray.dil r z) = A a z
  tt : LiftsTT (g (Ray.event a z)) (cov (L.prin (Ray.event a z)) e z.2) (A a z)
  transport : ∀ j b, weightedTransport L e j a b z * A a z =
    A b (traj L.prin e a b z) * weightedTransport L e j a b z
  weak : ∀ j b, ‖weightedTransport L e j a b z * A a z‖ ≤ C * gain c L.prin e j a b z
  fast : ∀ j b, a ≤ b → ‖weightedTransport L e j a b z * (1 - A a z)‖ ≤
    C * gain c L.prin e j a b z * Real.exp (-30 * (b-a))

/-- Continuous invariant splitting on trapped rays. -/
structure Split (L : LinearEq IdS) (g : TenF) (e : Bool) (P c C : ℝ)
    (A : WeakField) : Prop where
  pos : 0 < C
  cont : ContinuousOn (Function.uncurry A) {p | Trapped L.prin e p.1 p.2}
  at_trap : ∀ a z, Trapped L.prin e a z → SplitAt L g e P c C A a z

end ER

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

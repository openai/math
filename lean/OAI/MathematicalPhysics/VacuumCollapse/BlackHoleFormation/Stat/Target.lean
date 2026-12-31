module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Drive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Target angular dynamics on a disk

We build a target turn (angular map + cost function) and tolerance. We allow

* cycles (`Pattern`) made of turns within tolerance of the target
  (modulo cost offsets);
* nonstationary sequences asymptotic to such a cycle (`Follows`).

A turn map need only be defined near the closed disk. $C^j$ conventions:
ambient coordinates, sup-norms. The disk itself is Euclidean.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff

open SmoothBranching

def disk : Set (V 2) := {x | rad x ≤ 1}

/-- Regularity of a turn on the disk. -/
structure Turn.Regular (f : Turn (V 2)) (m k : ℕ∞ω) : Prop where
  smooth : ∀ x ∈ disk, ContDiffAt ℝ m f.go x
  cost : ∀ x ∈ disk, ContDiffAt ℝ k f.cost x

/-- `f` is `ε`-close to `g` on the disk: maps in $C^1$, costs in $C^0$ after
subtracting `a` from `f.cost`. -/
structure Turn.Near (f g : Turn (V 2)) (ε a : ℝ) : Prop where
  map : ∀ x ∈ disk, dist (f.go x) (g.go x) ≤ ε
  deriv : ∀ x ∈ disk, ‖fderiv ℝ f.go x - fderiv ℝ g.go x‖ ≤ ε
  cost : ∀ x ∈ disk, |(f.cost x - g.cost x) - a| ≤ ε

/-- Our requested angular return and cost. The isotopy source is smooth and
periodic, strictly inward and linear toward the outside. Its cost density
is autonomous. -/
structure Target where
  X : ℝ → V 2 → V 2
  q : V 2 → ℝ
  smoothX : ContDiff ℝ ∞ (Function.uncurry X)
  smoothq : ContDiff ℝ ∞ q
  periodicX : Function.Periodic X 1
  rate : ℝ
  rate_pos : 0 < rate
  outside : ∀ t x, 1/10 ≤ rad x → X t x = (-rate) • x ∧ q x = 0

  path : ℝ → V 2 → V 2
  smooth : ContDiff ℝ ∞ (Function.uncurry path)
  start : ∀ x, path 0 x = x
  evolves : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    HasDerivAt (fun s ↦ path s x) (X t (path t x)) t

  turn : Turn (V 2)
  endpoint : path 1 = turn.go
  integrated : ∀ x, (∫ t in (0:ℝ)..1, q (path t x)) = turn.cost x

  tol : ℝ
  tol_pos : 0 < tol

/-- Near-target at each step; just enough for the dynamical geometry. -/
structure Target.Suitable (T : Target) (d : Drive (V 2)) : Prop where
  regular : ∀ n, (d n).Regular 1 0
  near : ∀ n, ∃ a, (d n).Near T.turn T.tol a

/-- A periodically repeated cycle of turns of the required form.
Cost offsets can depend on turn. Use half-tolerance to allow later
errors in passing to an actual sequence. -/
structure Target.Pattern (T : Target) (d : Drive (V 2)) : Prop where
  periodic : ∃ k : ℕ, 0 < k ∧ Function.Periodic d k
  regular : ∀ n, (d n).Regular 2 1
  near : ∀ n, ∃ a, (d n).Near T.turn (T.tol / 2) a

/-- Actual `d` with summable errors against `c`. Here we require the costs
themselves, not just modulo constants. Allow starting partway through
the cycle. -/
structure Target.Follows (T : Target) (d c : Drive (V 2)) : Prop
    extends T.Suitable d where
  error : ∃ (offset : ℕ) (e : ℕ → ℝ), Summable e ∧
    ∀ n, (d n).Near (c (offset + n)) (e n) 0

/-- The shared geometry needed for both asymptotic statistics and physical
inradius. Partners are separated at launch but stay ε-close, with a
uniform launch separation on one common open patch. -/
structure Target.Geometry (T : Target) (Ω : Set (V 2)) : Prop where
  inward : ∀ (d : Drive (V 2)), T.Suitable d →
    ∀ n x, x ∈ disk → rad ((d n).go x) ≤ 1/2
  nonempty : Ω.Nonempty
  opened : IsOpen Ω
  subset : Ω ⊆ disk
  enters : ∀ (d : Drive (V 2)), T.Suitable d →
    {x | x ∈ disk ∧ ∀ n, d.orbit n x ∉ Ω}.Finite
  maps : ∀ (d : Drive (V 2)), T.Suitable d → ∀ n, MapsTo (d n).go Ω Ω
  partners : ∀ ε : ℝ, 0 < ε → ∃ δ, 0 < δ ∧ ∀ (d : Drive (V 2)), T.Suitable d →
    ∀ x ∈ Ω, ∃ y ∈ disk, δ < dist x y ∧ ∀ n, dist (d.orbit n x) (d.orbit n y) < ε

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

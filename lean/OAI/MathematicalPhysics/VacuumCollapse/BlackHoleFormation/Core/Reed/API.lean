module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cycles
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill.Deck

/-!
# The stationary family for VI

Compare VI, “Slow cycles of periodic solutions”: prepare
simultaneous control in the interior and dynamics on a second horizon.
Here we use CSS gas stations in a variant of `Sphere.MelodyAPI`
rather than the literal light-path or catalogue construction in VI.
As in the earlier SmoothBranching results we play a
homotopy from an exact split round anchor, ending in marked
I-geometry suitable for calibration, while keeping openings
for through-rays. But:

* Rather than pin tuning, the last part of the homotopy carries
  degeneracy-lifting controls at both poles. We aim for strict E
  geometry after a small lift.
* The controls are a germ of angular-jet adjustments, which will
  serve also to implant dynamics near the north pole.
* At zero-message stations we have playability: whenever we deploy
  this with suitable controls on trial readings (see `Bill.Playback`),
  we get strict E edge geometry and, at the end of the homotopy,
  high accuracy in using trial readings on the true edge.

The input parameters use amplitude `l` near zero; `μ=l^2` is
the strength scale in E, and the message parameter is varied near zero
*after* these have been fixed. The extra pitch control concerns
trial readings, i.e., at the radius given by the model (exactly .17
at the end). For the station construction see `play`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed

set_option autoImplicit false
noncomputable section
@[expose] public section

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Sphere SmoothBranching.World
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {j : ℕ}

structure Song (j : ℕ) where
  hall : Hall
  base : Melody
  station : Steer.Par × Message j → Seed
  C : ℝ
  coeff : Steer.Par → ℝ

namespace Song

variable (c : Song j)

def g (p : Steer.Par) := c.base.g p

def radius (p : Steer.Par) :=
  trial c.C (c.coeff p) (p.2.1 3)

structure Plays (k J n : ℕ) (p : Steer.Par) : Prop where
  base : c.base.Plays c.hall k J p
  smooth : SeedAt 1 k c.station (p, 0)
  exact : ∀ᶠ q in 𝓝 (p, 0), ExactSeed (cut 0.206) (c.station q)
  volume : p.2.1 3 ∈ Icc 0 1
  radius : c.radius p ∈ Icc 0.165 0.175
  deck : Bill.Deck J n (p.2.1 3) (p.2.2^2) (c.radius p) (ge (c.g p))
  pitch : ∀ᶠ q in 𝓝 (p, (0 : Message j)), q.1.2.1 2 = 0 → q.1.2.1 3 ∈ Icc 0.9 1 →
    Pitch (Bill.m n) n (c.radius q.1) (c.coeff q.1) (q.1.2.1 3) (q.1.2.2^2)
      q.2 (ge (c.station q).1)

def Available (k J n : ℕ) (a l : ℝ) : Prop :=
  ∀ r e, |r| < 0.1 → |e| < 0.1 → ∀ s ∈ Icc (0:ℝ) 1,
    c.Plays k J n (a, knobs r e (s, 0), l)

structure Valid (k J n : ℕ) : Prop where
  hall : c.hall.Valid
  rate : Continuous c.base.κ0
  pos : ∀ a, 0 < c.base.κ0 a
  tiny : ∀ ε, 0 < ε → ∃ a ≥ 0, c.base.κ0 a < ε
  cost : Continuous c.base.cost
  coeff : Continuous c.coeff
  continuous : Continuous c.radius
  zero (p) : c.station (p, 0) = c.base.seed p
  ample (a) : ∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0, c.Available k J n p.1 p.2

end Song

class API : Prop where
  prepare (k J n j : ℕ) (h : 10000 ≤ J) (h' : J + 5 ≤ k)
      (hp : 0 < n) (hj : Bill.z n ≤ j) (hj' : j + 10 ≤ J) :
    ∃ c : Song j, c.Valid k J n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed

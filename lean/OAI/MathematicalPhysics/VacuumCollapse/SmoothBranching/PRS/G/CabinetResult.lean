module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetShow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchFlipData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg

/-!
# The completed family and its threading

Our version of the end construction, cf. PRS V,
VI.A.2. The input family has Cartesian physical coordinates near the core.
The following two structures describe, respectively,

* the resulting *caps* and marked data at unit mass;
* the resulting physical diamond in *open* coordinates, including the
  identification with the physical part of each cap.

This separates construction of the spacetime at the ends from the
purely geometric issue of finding well-behaved global coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-! ### Two wings with marked horizontal slice -/

/-- Parents for scri geometry. Even where we don't have a regular box on
this wing, there is an alternate interior making the box regular, keeping
the very same conformal face. Moreover we can use it after unbending as
a full leg in the sense used in the news geometry. -/
structure CapWing.Backup (w : CapWing) (R : ℝ) : Prop where
  backup : ∃ (d : Data) (c : Cartan.Cap),
    Quiet.Past ∞ 1 R d c w.K w.v ∧ Quiet.Aligned 1 R c ∧
    c.Ω = w.c.Ω ∧ (∀ p ∈ w.face R, c.g =ᶠ[𝓝 p] w.c.g) ∧
    ∃ l : NP.Leg, l.Good ∞ ∧ l.K = w.area R ∧ l.v = w.v ∧ l.g = c.g ∧ l.Ω = c.Ω

/-- The pair of caps in the new units. `m` is the zoom (original mass).
Time orientation on each is outward. Future data are `data`, past data
use `flipK`. -/
structure Car (X : Type) where
  m : ℝ
  R : ℝ
  data : X → Data
  cap : Bool → X → CapWing

variable {X : Type}

structure Car.Ready [TopologicalSpace X] (a : Car X) (r : Raw X) : Prop where
  mass : 0 < a.m
  radius : 20000 < a.R
  static (x) : (a.data x).StaticEnd 1 a.R
  sound (b x) : (a.cap b x).Sound a.R
  backup (b x) : (a.cap b x).Backup a.R
  regular (b : Bool) (x) : x ∈ r.regular →
    Quiet.Past ∞ 1 a.R (if b then a.data x else (a.data x).flipK)
      (a.cap b x).c (a.cap b x).K (a.cap b x).v
  sweep (b) : CapWing.Sweep (a.cap b) a.R
  pair (b : Bool) (i j : Pair) : i b = j b →
    let w := a.cap b (r.label i)
    let w' := a.cap b (r.label j)
    w.K = w'.K ∧ w.v = w'.v ∧ w.c.Ω = w'.c.Ω ∧
      ∀ p ∈ w.face a.R, w.c.g =ᶠ[𝓝 p] w'.c.g

/-! ### Complete threading -/

structure Thread (X : Type) where
  g : X → V 4 → Mat 4 4
  psi : Bool → X → V 4 → V 4

def Thread.wing (t : Thread X) (b : Bool) (x : X) :=
  Coord.pullback (orient b) (t.g x)

def Thread.full (t : Thread X) (x : X) :=
  Lor.ofSlice (t.g x)

/-- In a common chart, smoothly compatible across the seam, temporal and
agreeing near the origin with the core. We retain the outward maps to
the physical caps; for regulars, the full chart is itself a smooth
development of the horizontal slice. -/
structure Thread.Ready [TopologicalSpace X] (t : Thread X) (a : Car X) (r : Raw X) : Prop where
  shows (b x) : (a.cap b x).Shows a.R (t.wing b x) (t.psi b x)
  psiThrough (b x) (p : V 4) : 0 ≤ p 0 → Through (t.psi b) x p
  arrives (b x) : x ∈ r.regular → (a.cap b x).Arrives a.R b (t.g x) (t.psi b x)
  sliced (x p) : p ≠ 0 ∨ x ∈ r.regular → Sliced (t.g x p)
  smooth (x p) : p ≠ 0 ∨ x ∈ r.regular → ContDiffAt ℝ ∞ (t.g x) p
  ricci (x p) : p ≠ 0 ∨ x ∈ r.regular → Coord.ricci (t.g x) p = 0
  tends (x p) : p ≠ 0 → TendsCAt ∞ (𝓝 x) t.g (t.g x) p
  near : ∀ᶠ p in 𝓝 0, ∀ x, p ≠ 0 ∨ x ∈ r.regular → t.g x p = r.g x (a.m • p)
  data (x y) : y ≠ 0 ∨ x ∈ r.regular → (t.full x).data (tx 0) y = a.data x y
  dev (x) : x ∈ r.regular → (t.full x).Dev univ (tx 0)
  vac (x) : x ∈ r.regular → (a.data x).SmoothVac

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

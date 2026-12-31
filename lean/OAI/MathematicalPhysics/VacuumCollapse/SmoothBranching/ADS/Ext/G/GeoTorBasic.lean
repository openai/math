module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# Startup of optical variables in the exterior iteration: interfaces

This file sets up basic names. See also `G.Geo.Booth` and `G.Core`.

* `Lofted`: homogeneity, also useful for later stages of the iteration
* `Testament`: the optical part of a seed
* Two choices of the data: benchmark stationary normalization
  (`Orb.Chart`), and the normalization taking account of slow
  dependence on time (`Tor.Actual`).
* `Shore`, `Far`: mixed and target bands with some extra room, used
  before the iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastInstances

variable {α V : Type}

section Rise
variable [Field α]

/-- Multiply the momentum by c. -/
def TS.rise (z : TS α) (c : α) : TS α :=
  (z.1, z.2.1, c • z.2.2)

/-- Homogeneous of degree one in the momentum. -/
def Lofted [LinearOrder α] [SMul α V] (s : Set (TS α)) (f : TS α → V) : Prop :=
  ∀ ⦃z : TS α⦄, z ∈ s → ∀ ⦃c : α⦄, 0 < c → z.rise c ∈ s →
    f (z.rise c) = c • f z

end Rise

/-- Fields specifying a normalization. Used at startup and
also for downstream control on geodesics. Note `freq` from the booth,
in addition to `face` (for generator) and `loft` (for off-torus
Hamiltonian). -/
structure Testament (α : Type) extends Booth α where
  face : TS α → α
  loft : TS α → α

def Seed.pact (s : Seed α) : Testament α :=
  ⟨s.toBooth, s.face, s.loft⟩

namespace Testament

def AR (t : Testament ℝ) : TS ℝ → ℝ := rehomR t.face

def QR (t : Testament ℝ) : TS ℝ → ℝ := cleanR t.loft

variable [Zoom]

def A (t : Testament K) : TS K → K := rehom t.face

def Q (t : Testament K) : TS K → K := clean t.loft

end Testament

/-- Stationary normalization for the pilot model. -/
class Orb.Chart [Request] [Design] [Block] where
  pact : Testament K
  /-- Projection from target to mixed coordinates. -/
  proj : TS K → TS K

/-- Normalization to use for the model of the iteration,
taking account of slow changes in the geometry. -/
class Tor.Actual [Request] [Design] [Block] where
  pact : Testament K
  /-- Projection from target to mixed coordinates. -/
  proj : TS K → TS K

namespace Booth

variable [Zoom]

/-- A wide band, in mixed coordinates. Larger e means a
smaller band. Cf. `Band`. -/
def Shore (b : Booth K) (e : K) : Set (TS K) :=
  {z | -z.2.2 0 ∈ Set.Icc (0.2 + 0.01 * e) (2.5 - 0.01 * e) ∧
    |z.2.1 2| ≤ 1.542 - 0.0001 * e ∧
    0.0575 + 0.0001 * e ≤ z.c ∧
    |z.2.1 1 + b.boost (z.2.1 2) - 3 - b.scale * z.c| ≤ (0.006 - 0.0001 * e) * b.scale ∧
    |z.2.2 1| ≤ (0.006 - 0.0001 * e) * b.scale * z.I}

/-- Like `Shore`, but centered at constant radius 3.
This is used for target coordinates. -/
def Far (b : Booth K) (e : K) : Set (TS K) :=
  {z | -z.2.2 0 ∈ Set.Icc (0.2 + 0.01 * e) (2.5 - 0.01 * e) ∧
    |z.2.1 2| ≤ 1.542 - 0.0001 * e ∧
    0.0575 + 0.0001 * e ≤ z.c ∧
    |z.2.1 1 - 3| ≤ (0.006 - 0.0001 * e) * b.scale ∧
    |z.2.2 1| ≤ (0.006 - 0.0001 * e) * b.scale * z.I}

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

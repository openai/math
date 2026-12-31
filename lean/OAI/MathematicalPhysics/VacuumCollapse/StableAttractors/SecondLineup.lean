module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading

/-!
# Beam lineup (V K, J, M, N)

Nominal rays for the prospective beam nodes are called *sights*.
A `Lineup` is such a family, with separation tested through
exit from the horizon (and including the tail limit). A `Defensible`
lineup adds the conditions for stabilization, notably achronality
protection just through exit and absence of strictly future vertex-to-vertex null
rays in the interior cylinder, even with echoes.

These are merely geometric tests on a finite list of aligned ports,
independent of any beam widths, wedge margins, etc. Separately, we formulate
some extended geometry of actual jobs (`Venue.Prepared`, `Venue.Central`).
See `Mount`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

open Kernel Veil Cyl Set Ray Filter Topology Wedge
variable {c : Source.Config}

namespace Station

variable (s : Station c)

/-- Port launch, using *aligned* coordinates. -/
def aim (p : Port) := Sky.phase s.glass p.1 (ang p.2)

/-- Crossing time. -/
def reach (p : Port) := s.airTime p.time (s.aim p)

/-- Limiting comoving position. -/
def record (p : Port) : X 3 := (s.flake p.time (s.aim p)).1

/-- Nominal ray through crossing. -/
def rimArc (p : Port) : Set Pt := p.hit s.glass '' Iic (s.reach p)

def step (n : ℤ) (x : Pt) : Pt := x + X.cons (n * s.L) 0

/-- Vertex neighborhood and its echoes clear of interior FIR channels. -/
def Quiet (x : Pt) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ d > 0, (s.par .inner).Channels ⊤
    (s.orbit.phi '' (⋃ n : ℤ, s.step n '' U))ᶜ d

/-- Sufficient tests for a single beam; bulk and tail sky-rank tests
are most conveniently made in Eulerian coordinates. -/
structure Sight (p : Port) : Prop where
  unit : p.2 ∈ shell 3
  inside : s.airGap p.1 < 0
  quiet : s.Quiet p.1
  tail : s.airLabel p.time (s.aim p) ∉ s.poles
  cross : s.airCross p.time (s.aim p) ≠ s.mark.orbit.ang 0
  rank :
    let z := s.euler p.time (s.aim p)
    ∀ t ≤ s.reach p, t ≠ p.time →
      SkyRank (fun q => (flow (s.G .inner) 0 p.time t (z.1, q)).1) z.2
  past : PastRank s.G s.H p.time (s.euler p.time (s.aim p))

variable {N : ℕ}

/-- Separation tests for a packet family at the station period.
The record separation is stated by comparing the second ray with
the actual echo of the first ray. -/
structure Lineup (p : Fin N → Port) : Prop where
  sight : ∀ i, s.Sight (p i)
  miss : ∀ i j n, ∀ x ∈ s.rimArc (p i), s.step n x ∈ s.rimArc (p j) →
    i = j ∧ n = 0
  distinct : ∀ i j (n : ℤ), s.record ((p i).shift (n * s.L)) = s.record (p j) →
    i = j ∧ n = 0

/-- Conditions for stabilized surgery with these beams. No vertex may be
reached from another by a strictly future ray. Each vertex must also
have a short protection past its own beam's crossing—absence of any
chronological connection to those nearby points further along its beam. -/
structure Defensible (p : Fin N → Port) : Prop extends s.Lineup p where
  start : ∀ i, 0 < (p i).time
  stop : ∀ i, s.reach (p i) < s.L
  times : Function.Injective (fun i => (p i).time)
  pole : ∀ i, s.airCross (p i).time (s.aim (p i)) ∉ s.poles
  protected_arc : ∀ i, ∀ᶠ t in 𝓝[>] (s.reach (p i)),
    ¬ Ch (s.G .inner) (s.orbit.phi (p i).1)
      (s.orbit.phi ((p i).hit s.glass t))
  no_link (i j : Fin N) (n : ℤ) {t : ℝ} {z : Phase 3} :
    event (p i).time z = s.orbit.phi (p i).1 → (p i).time < t →
    Segment (s.G .inner) (p i).time t z (tube 1) →
      event t (flow (s.G .inner) 0 (p i).time t z) ≠ s.step n (s.orbit.phi (p j).1)

end Station

namespace Focus.Job

def nominal (j : Job c) (i : j.Id) : Port :=
  Port.onAxis (j.beam i).a (j.beam i).o

namespace Venue

variable {j : Job c} (v : Venue j)
local notation "W" => (32*j.w)

/-- The geometry of a sound venue; plus successful lineup tests, and
the beams followed even just past actual wedge exit are in the interior
open cylinder. -/
structure Prepared : Prop extends v.Sound where
  lineup : j.root.Lineup j.nominal
  ray : ∀ i, (j.beam i).tube j.G W ⊆ interior (tube 1)

/-- With protection and timing for stabilization jobs. -/
structure Guarded : Prop extends v.Prepared, v.Seams where
  defensible : j.root.Defensible j.nominal

/-- Central beams for the standing-station stabilization. Each axis need
only extend to a central timelike line individually. The Ch conditions
are imposed in Eulerian coordinates (the alignment change is identity
at vertices). -/
structure Central (R : ℝ) : Prop extends v.Guarded where
  lobby : j.root.Lobby R
  local_core : v.cores ⊆ tube R
  ordinary : ∀ i x, x ∈ Labels (j.beam i).o W →
    j.root.Ordinary R (Port.onAxis (j.beam i).a x)
  ch : ∀ x ∈ j.vertices W, ∀ y ∈ j.vertices W, x 0 < y 0 →
    Ch (j.root.G .inner) x y
  line (i) : ∃ a, IsLine ⊤ j.root.G R a ∧
    EqOn a (j.beam i).a.path (Icc (j.tv i - W) (j.tv i + W))

end Venue
end Focus.Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

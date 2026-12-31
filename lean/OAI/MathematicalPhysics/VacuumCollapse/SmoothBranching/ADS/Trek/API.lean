module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Propagation along the leg

Cf. SB ADe, ADS (first outgoing pulse).
We advance from the exit region to the launch slab, or a little further
toward the reception problem.

* `API.quiet` : In the quiet case (full slabs), the exit produces
  a launch pulse (`Spark`), with a piece of the solution from the exit.
  The solution and pulse have the option to update the exterior (`Move`).
* `API.family` : For a continuous family of quiet exits we have a
  continuous family of launch pulses. The launch density is related
  to the signal at the exit.
* `API.advance` : With a window (including for partial slabs),
  and news calibration at exit, advance to a pulse at the layer seam,
  with comparator `B`. Keep track of rays or a null sheet.

Everything is oriented forward for construction, from one time slice
to another. Segments are in the Cartesian canvas, with the chart in
macroscopic units. The port at bottom uses core units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Ultra Align Exit Layer Ray
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Input price for an output through order `k`. -/
def cost (k : ℕ) := k + 10000

structure Segment where
  g : Rep
  K : Set (V 4)
  E : Set (V 4)

def Segment.wall (s : Segment) := Canvas.wall 1 s.g

def Segment.piece (s : Segment) : Piece := ⟨flat 4, s.wall, s.K, s.E⟩

variable [Request] [Design]

section
variable [Moment]

/-- Bottom marker: port in core units; this segment in macroscopic units. -/
def tag (p : V 4) := m • p

structure Segment.Ok (s : Segment) (k : ℕ∞ω) (bot top : Port) : Prop where
  piece_ok : s.piece.Ok k
  bottom : s.piece.Bottom k bot tag
  top_mark : s.piece.Top k top (fun x => x)

/-- Agreement needed for evaluating the field relative to the comparator. -/
def Fits (y B : Rep) : Prop :=
  ∀ p ∈ shoe, p 0 ≤ 4 * r0 → B p = y p

end

variable [Scene]

/-- Markers cross the segment with little change. The stamps prescription
is for tracking rays e.g. in the quiet case. The cut prescription is
for tracking a null sheet. -/
structure Markers (k : ℕ) (b : Band) (c : Hy Cabin) (y : Hy Rep) (s : Hy Segment) : Prop where
  stamps (r C : ℝ) (hlo : b.early + 1 < -r) (hhi : ∀ θ : sph 2, r < b.hi θ.1) :
    Ev (OnSeam (2 * c.R) 1 (cap r C) (c.port b y).S ∧
      Across s.wall s.K
        (tag ∘ seam (2 * c.R) 1) (cap r C) (seam (2 * r0) m) (cap (r + 1) (C + 1)))
  cut (f : sph 2 → ℝ) (d0 : Hy (sph 2 → ℝ))
      (hs : ∀ θ : sph 2, b.early + 1 < f θ ∧ f θ < b.hi θ.1)
      (hc : CutTends (cost k) d0 f) :
    ∃ d1 : Hy (sph 2 → ℝ), CutTends k d1 f ∧
      Ev (OnCut (2 * c.R) 1 d0 (c.port b y).S ∧
        Sail s.wall s.K k (tag ∘ seam (2 * c.R) 1) d0 (seam (2 * r0) m) d1)

/-- Density reading at launch, with an error smaller than every
power of `h`. -/
structure Density (b : Band) (c : Hy Cabin) (fill z : Hy Rep) : Prop where
  size (s : Hy ℝ) (θ : Hy (V 3)) :
    Ev (|s - r0| ≤ r0 / 10 ∧ rad θ = 1) → Launch.launchDensity z fill s θ ≲[Launch.bh] 1
  transfer (s : Hy ℝ) (θ : Hy (V 3)) (n : ℕ) :
    Ev (|s - r0| ≤ r0 / 10 ∧ rad θ = 1) → Launch.launchDensity z fill s θ - c.density b θ ≲ h ^ n

/-- Choice of continuations for the comparator problem of the layer.
Indexed by direction and moved exterior. -/
class Skies [Request] [Design] [Scene] where
  sky : Pol → Hy Rep → Hy Rep

export Skies (sky)

variable [Arenas]

/-- For any close exterior update there is a valid comparator
ahead of the front, compatible with any other such choice. -/
class SkiesAPI [Skies] : Prop where
  sky_ok (p : Pol) (y : Hy Rep) (hy : Launch.EqualClose (arena.ext (.seed p)) y) :
    Ahead (sky p y) ∧ Ev (Fits y (sky p y))
  twins (p : Pol) (y y' : Hy Rep) (hy : Launch.EqualClose (arena.ext (.seed p)) y)
      (hy' : Launch.EqualClose (arena.ext (.seed p)) y') :
    Twins (sky p y) (sky p y')

class API : Prop where
  /-- Quiet exits produce sparks, with a segment to them (allowing updates). -/
  quiet (b : Band) (c : Hy Cabin)
      (hb : b.full = true) (hc : Ready ∞ arena.seed b c) :
    ∃ z : Hy Rep, Launch.Spark arena.seed arena.fill z ∧
      Ev (∀ y : Rep, Move arena.seed y → ∃ s : Segment,
        s.Ok ∞ (c.port b y) (Launch.port (overcoat y z)))

  /-- The family version in the cap problem (without update). -/
  family {T : Type} [TopologicalSpace T] (b : Band) (A : Set T) (R : Hy ℝ)
      (c : Hy (T → Cabin)) (hne : A.Nonempty) (hc : FleetReady A arena.cap b R c) :
    ∃ z : Hy (T → Rep),
      (∀ t : Hy T, Ev (t ∈ A) →
        Launch.Spark arena.cap arena.fill (z t) ∧ Density b (c t) arena.fill (z t)) ∧
      Ev (∀ t ∈ A, TendsCOn ∞ (𝓝[A] t) z (z t) Launch.sparkSlab ∧
        ∃ s : Segment, s.Ok ∞ ((c t).port b arena.cap) (Launch.port (z t)))

  /-- Through the seam for the layer construction. -/
  advance (smooth : Bool) (k : ℕ) (p : Pol) (b : Band) (c : Hy Cabin)
      (y B : Hy Rep) (w : Window)
      (hk : 30 ≤ k)
      (hc : Ready (grade smooth (cost k)) (arena.ext (.seed p)) b c)
      (hy : Ev (Move (arena.ext (.seed p)) y ∧ Fits y B))
      (hw : w.Ok k)
      (hwin : w.hi = b.hi ∧ w.early = b.early ∧ w.gap = b.gap)
      (he : Emits (grade smooth (cost k)) b c w.news) :
    ∃ s : Hy Segment,
      Ev (s.Ok (grade smooth k) (c.port b y) (Layer.port s.g (w.seam w.gap))) ∧
      LegEnd smooth k w B s.g ∧ Markers k b c y s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

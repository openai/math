module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera.HeadlineCamera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Accord.Accord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Terminal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Slots

/-!
# From reversal to the cut

Here are the interfaces for two steps. We use them for the reference
and again for every attempted return from a pulse.

* `PassageAPI`: One common setup (`Camera.Setup`). At successful
  endpoints of reversal we have an entire alley: compactified solution
  in reversal coordinates, with pasting at launch and agreement with
  setup near the cut.
* `CutAPI`: We can take a common cut (`Desk`). For any of those
  endpoints, also changing the marking by the small-boost prescription,
  we get the candidate slice with the right charges and the prerequisites
  for agreement. This step uses charge conservation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ultra Years Camera
open scoped ContDiff Matrix Matrix.Norms.Elementwise

variable [Request] [Design]

/-! ### The reversal alley -/

/-- In the stereographic reversal chart; orient like Canvas (increasing
towards the physical past). -/
structure Alley where
  W : Wall (flat 4)
  D : Set (V 4)
  K : Set (V 4)
  E : Set (V 4)

def Alley.piece (y : Alley) : Piece := ⟨_, y.W, y.K, y.E⟩

section

variable [Moment] [Tempo]

/-- The shared setup is suitable as input to camera cut selection;
we record also some easy numerical bounds. -/
structure Prepared (a : Setup) : Prop where
  input : Input (d ^ Wave.Bb) a
  rate : a.α ∈ Icc 0.99 1.01
  long : 1000 ≤ fullT
  near : r0 ≤ 1

/-- An alley from launch through the cut, with required piece
and comparison to the shared setup. -/
structure Alley.Ok (y : Alley) (a : Setup) (z : Rep) : Prop where
  solution : y.W.Good ∞ y.D
  defining : y.W.Ω = defZ
  ok : y.piece.Ok ∞
  bottom : ∃ f, y.piece.Bottom ∞ (Launch.port z) f
  subset : y.K ⊆ y.D
  extent : slab ⊆ y.K
  seam : y.E ⊆ seamBand
  entire : reel ⊆ y.D
  crude : ∀ p ∈ reel, ‖y.W.h.mat p - bg p‖ ≤ d
  time : ∀ p ∈ reel, y.W.h.time p (tx 1 0)
  close : ∀ p ∈ slab, jnorm cost (y.W.h.mat - a.g) p ≤ err
  marked (s : ℝ) (θ : sph 2) :
    let y₀ := tx s ((a.R s)ᵀ *ᵥ θ.1)
    let y₁ := y₀ + a.shift y₀
    y.W.mark y₁ = (a.α * s, θ)
  cover (q : cyl) : q.1 ∈ Icc r0 (a.α * fullT + 4) → q ∈ y.W.dom y.D

end

class PassageAPI [Scene] [Pace] [Dial] [Fleet] [Vessel] [Launch.Decks] : Prop where
  setup : ∃ a : Hy Setup, Ev (Prepared a) ∧
    ∀ [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed],
      Ev (control.1 = 1) → Ev (∃ y : Alley, y.Ok a (Launch.launch control))

/-! ### Reaching the cut -/

structure Desk where
  a : Setup
  c : Cut

/-- Central time for changing the marking to reset at the cut. -/
def Desk.center (e : Desk) := e.a.α * e.c.t

/-- Data assigned to an exposure at this cut. -/
def Desk.data (e : Desk) (y : Exposure) := y.W.data (e.c.σ y)

section

variable [Moment] [Tempo]

/-- Launch charges. -/
abbrev tally (z : Rep) := charges ((Canvas.wall 1 z).stressIn (Canvas.edge 1)) r0

/-- Nominal launch time relative to the cut. -/
def Desk.launch (e : Desk) := e.center - r0

structure Desk.Ready (e : Desk) : Prop where
  success : e.c.Success (d ^ Wave.Bb) e.a
  time : e.launch ∈ Icc (fullT / 2) (2 * fullT)
  long : 20 ≤ e.launch

/-- The launch port (recentered as prescribed) actually appears near the
start in reversal coordinates. -/
def Seamed (y : Exposure) (z : Rep) (β : cyl → cyl) : Prop :=
  let port := Launch.port z
  ∃ f, (port.W.reverse.remark β).Copy y.W ∞ port.S f ∧ MapsTo f port.S seamBand

/-- The desk provides the desired outcome for launch `z`. -/
def Desk.Covers (e : Desk) (z : Rep) : Prop :=
  ∀ g w β, Accord.Correct g e.center w β →
  ∃ y : Exposure, y.Valid e.a e.c.t ∧
    (e.data y).charges = g.flip e.center (g.act w (tally z)) ∧
    Seamed y z β ∧
    ∃ P : Piece, P.Ok ∞ ∧ (∃ f, P.Bottom ∞ (Launch.port z) f) ∧
      Direct.Terminal (P.W.reverse.remark β) P.K (e.data y)

end

class CutAPI [Scene] [Pace] [Dial] [Fleet] [Vessel] [Launch.Decks] : Prop where
  desk : ∃ e : Hy Desk, Ev e.Ready ∧
    ∀ [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed],
      Ev (control.1 = 1) → Ev (e.Covers (Launch.launch control))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkSnap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSlotBadge

/-!
# Phases on the spot

See bchirp *The phases of a single family*, and for the geometry
of the patch coordinates see `B.Stave.Core`. Here is the full
phase prescription and sampling recipe for an ordinary pen.

A spot is a patch point with an extra time variable. At the spot:

* We can tell which lane and slot are on, if any.
* There is the badge reading: sample at a discretized slope and launch;
  use also the badge's extra angle.
* Hard phase for each species: a longitudinal, transverse and matrix
  term. The weights are adjusted for payment in a transaction.
* The `Glyph` records the readings for picking up programs.

These are snapshot formulas. They are used at the appropriate
apertures, e.g. when live. At a given physical point and clocks there
can be multiple spots on a wing, but in the application we'll have
deck compatibility in the live region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL ZoomCalc

/-- This lane can carry the label: in a solo only species zero. -/
def Staff.Takes (s : Staff) (i : s.Lane) (h : Label) : Prop :=
  s.solo i = true → ∃ n, h = Label.single 0 n

variable [Zoom]

/-- Spot coordinates:
* strip offset
* patch coordinates (launch and affine coordinate)
* mask time (including clock shift). -/
abbrev Spot := K × Coord K × K

namespace Spot

variable (q : Spot)

def z : K := q.1
def a : Coord K := q.2.1
def l : Launch K := q.a.1
def r : K := q.a.2
def t : K := q.2.2

/-- Move along the affine ruling. -/
def slide (s : K) : Spot :=
  (q.z, (q.l, s), q.t)

end Spot

namespace Snap

variable {s : Staff} (p : Snap s K) (e : Bool)

def wing : Wing K := p.stave.wing e

def hit (q : Spot) : K4 := (p.wing e).hit q.z q.a
def center (q : Spot) : K4 := (p.wing e).chart.pos q.a

def clkT (q : Spot) : K := Wing.sign e * (q.z - (p.wing e).theta q.l)
def clkM (q : Spot) : K := q.t - (p.wing e).mask p.mill.toDials.ratio q.z q.l

def face (q : Spot) : Prop := p.stave.Face e q.z q.a

/-- Badge reading, including the sampled slope, launch, offset.
The sampled slope is used for sampling transaction programs.
The phases use sampled data even in solos. -/
def badge (i : s.Lane) (q : Spot) : Badge :=
  Badge.read i p.mill.slot p.mill.off p.mill.ψ p.mill.clip (p.wing e) q.z q.l q.t

def live (i : s.Lane) (q : Spot) : Prop :=
  p.face e q ∧ (p.badge e i q).OK

/-- Spot displays `x` for these tile and mask clock shifts. -/
def fit (x : K4) (ct cm : K) (q : Spot) : Prop :=
  x = p.hit e q ∧ IntK (ct - p.clkT e q) ∧ IntK (cm - p.clkM e q)

/-- Mask footprint. -/
def maskFoot (x : K4) (ct : K) : Prop :=
  ∃ q, x = p.hit e q ∧ IntK (ct - p.clkT e q) ∧ p.face e q

/-- Hard footprint. -/
def hardFoot (i : s.Lane) (x : K4) (ct cm : K) : Prop :=
  ∃ q, p.fit e x ct cm q ∧ p.live e i q

/-- Union on the wings. -/
def maskFace (x : K4) (ct : K) : Prop :=
  ∃ e, p.maskFoot e x ct

/-- Union on the wings and lanes, for a label. -/
def hardFace (h : Label) (x : K4) (ct cm : K) : Prop :=
  ∃ e i, s.Takes i h ∧ p.hardFoot e i x ct cm

/-! ## Hard phases -/

variable (i : s.Lane)

/-- Payment matrix. This uses the sampled slope and launch point.
It doesn't involve a reading at any particular ruling time. -/
def mix (q : Spot) : Mat K :=
  let b := p.badge e i q
  let w := p.wing e
  p.mill.B • (w.p b.l0 - b.v0 • w.q b.l0) + (p.mill.paint i).D

/-- Weights after payment adjustment.
(For solos, `solve` will be zero.) -/
def weights (q : Spot) : Weights K :=
  let m := p.mill.paint i
  fun j => m.wt j + repair m.solve (p.mix e i q) j / p.mill.n

/-- Longitudinal plus transverse plus matrix term for an individual
velocity `v`. The first two terms are measured from the sample.
The screen coordinates are launch coordinates 1 and 2. -/
def travel (v : Fin 2 → K) (q : Spot) : K :=
  let w := p.wing e
  let b := p.badge e i q
  (w.u q.z q.l - w.u b.z0 b.l0) / p.mill.α ^ 2 +
    dotProduct v (fun j => q.l j.succ - b.l0 j.succ) / p.mill.α +
    contract (w.w q.z q.a) (Matrix.of fun j k => v j * v k)

/-- Phase, radians, for each species (all 24, though for solo we
only need species zero). -/
def phases (q : Spot) : Fin 24 → K :=
  fun j => p.mill.n * p.weights e i q j * p.travel e i ((p.mill.paint i).t j) q

def phase (c : Voice) (q : Spot) : K :=
  ∑ j, (c j : K) * p.phases e i q j

/-- Oscillation for a voice. -/
def copy (c : Voice) (q : Spot) : KC :=
  KC.phase (p.phase e i c q)

/-- Oscillation for the representative of a label. -/
def rep (h : Label) (q : Spot) : KC :=
  p.copy e i h.canon q

/-! ## Picking up programs -/

/-- Offset and patch coordinates for sampling a program. For a solo
these are right at the spot (in particular the affine argument then
is the actual ruling time). -/
def sample (q : Spot) : K × Coord K :=
  let b := p.badge e i q
  if s.solo i then
    (q.z, q.a)
  else
    (b.z0, (p.wing e).warp.unbend (b.l0, b.v0))

/-- Program data for use in a glyph. The flare is at the sample
point; `leg` is used only for transactions. This leaves the actual
base waveform at zero. -/
def record (q : Spot) : Glyph :=
  let a := p.sample e i q
  let b := p.badge e i q
  let w := p.wing e
  {
    base := 0
    take := (a.1, w.chart.pos a.2)
    leg := p.mill.B * w.leg (b.l0, b.v0)
    flare := (flare 1 (w.chart.light a.2)).re
    psi := b.psi
  }

end Snap

/-- Agreement of the parts recording program data. Outside the
flare no condition on where to take the program. Inside the flare we
allow different lifts of the offset. -/
structure Glyph.Matches (g h : Glyph) : Prop where
  flare : g.flare = h.flare
  leg : g.leg = h.leg
  psi : g.psi = h.psi
  offset : g.flare ≠ 0 → IntK (g.take.1 - h.take.1)
  pos : g.flare ≠ 0 → g.take.2 = h.take.2

/-! ## A match at a point

Here's one way to have enough matching between two snapshots at
a spacetime point to transfer agreements in an effective grammar.
The positions used to match needn't have the same launch coordinates;
it suffices to find suitable lifts. The `center` (zero-offset) position
matters as well as the actual point. Here we just compare pen data;
there may be other requirements, e.g. on tile character values.
-/

namespace Snap

variable {s : Staff} (p p' : Snap s K)

def Echo (x : K4) : Prop :=
  ∀ e q, p.face e q → p.hit e q = x →
    ∃ q', p'.face e q' ∧ q'.z = q.z ∧ q'.t = q.t ∧
      p'.fit e x (p.clkT e q) (p.clkM e q) q' ∧
      p'.center e q' = p.center e q ∧
      (∀ j, IntK ((p'.wing e).knit q'.l j - (p.wing e).knit q.l j)) ∧
      ∀ i, p.live e i q → p'.live e i q' ∧ ∀ c, p'.copy e i c q' = p.copy e i c q

def Twin (x : K4) : Prop :=
  p.Echo p' x ∧ p'.Echo p x

end Snap

/-! ## Calibration -/

/-- Properties of a mill for working with spots and phases.
`Pitch`, `stitch`, and the prices (in particular off frequency
indices) conform to the printing definitions.
-/
structure Mill.Badged {s : Staff} (k : Key) (r : Stave.Gear)
    (m : Mill s K) : Prop where
  b : r.b ≤ k.w 0
  pitch : r.pitch = k.w 20000
  stitch : r.stitch = k.w 45000
  ratio : r.ratio = m.toDials.ratio
  B : ExactPrice (-k.w 1000) m.B
  ψ : ExactPrice (-k.w 50000) m.ψ
  off (j) : ExactPrice (-k.w (80000 - j.val * 10000)) (m.off j)
  slot : ExactPrice (-k.w 100000) m.slot
  hc : ExactPrice (k.w 120000) m.hc
  n : ExactPrice (-k.w 200000) m.n
  α : ExactPrice (k.w 400000) m.α
  clip : ExactPrice (k.w 600000) m.clip
  t (i) : Price 0 (m.paint i).t
  wt (i) : Price 0 (m.paint i).wt
  solve (i) : Price (-k.w 101) (m.paint i).solve
  D (i) : Price (k.w 150) (m.paint i).D
  symm (i) : (m.paint i).D.IsSymm
  solo (i) : s.solo i = true → (m.paint i).solve = 0
  balance (i) : s.solo i = false → Balance (m.paint i).t (m.paint i).wt 0
  repairs (i) : s.solo i = false → Repairs (m.paint i).t (m.paint i).solve (m.paint i).optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

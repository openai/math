module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IncomingGratingOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotentialDefinition


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace ElasticDrive

/-- Free reference. The nominal area in a bank, with exterior taper if
applicable; also its value in the central region (`axisRef`); and the
free density, transported at speed q. -/
class Base where
  Yref : Bank → Ypk
  axisRef : Bank → Ypk
  m : Bank → Qpkt

/-- Moments in the core and spin banks (deviations from free-flow values). -/
abbrev Rows := Bank → Mom

/-- The engine feed corrects the equations, to account in particular for
the rest of the lanes and the cell geometry.

* `dY`, `dp` are corrections to area and pressure in each bank (in
  addition to the induced changes through the bore).
* `iY` and `iF` add to the bore area and Neumann data.
* `ip` adds to the pressure trace.

Pressure always in reduced convention (angular mean: use pressure
gradient, rescaled at high axial frequencies). -/
abbrev Feed := (Bank → Ypk × Ypk) × Skt × Skt × Skt

abbrev Feed.dY (d : Feed) (b : Bank) := (d.1 b).1
abbrev Feed.dp (d : Feed) (b : Bank) := (d.1 b).2
abbrev Feed.iY (d : Feed) := d.2.1
abbrev Feed.iF (d : Feed) := d.2.2.1
abbrev Feed.ip (d : Feed) := d.2.2.2

/-- Additional inputs to A8 solver: prescribed K pressure (raw) and grating. -/
abbrev Input := Feed × Skt × Skt

abbrev Input.feed (i : Input) : Feed := i.1
abbrev Input.Pk (i : Input) : Skt := i.2.1
abbrev Input.gr (i : Input) : Skt := i.2.2

/-- Include moments from active particles and elastic pressure contribution. -/
abbrev State := Input × Rows × Ypk

abbrev State.input (s : State) : Input := s.1
abbrev State.feed (s : State) := s.input.feed
abbrev State.Pk (s : State) := s.input.Pk
abbrev State.gr (s : State) := s.input.gr
abbrev State.rows (s : State) : Rows := s.2.1
abbrev State.elastic (s : State) : Ypk := s.2.2

end ElasticDrive

namespace FastPack

fast_stage ElasticDrive.Rows
fast_stage ElasticDrive.Feed
fast_stage ElasticDrive.Input
fast_stage ElasticDrive.State

end FastPack

namespace ElasticDrive

/-!
## Fields

The two radial integrations in the ideal model of Paper II.

* `iF` encodes Neumann data for the harmonic in the inner vacuum.
  The actual normal data (flux per unit cylinder axial and angular coordinates)
  are `red iF` (for added flow over axial U).
  This reduction matters for mean modes (angular index 0),
  for which the impedance has a low-frequency singularity. In mean
  modes `red` takes an axial derivative (renormalized). Recall
  `red (gz a) = dz a`, `red (pane a) = pane a`, `pane = I - mean`.
  For pressures it's the other way: `p` represents *reduced* pressure.
* Area changes obtained by integrating from the outer surface inwards;
  pressure changes from the bore out.
* The pressure replaces the K contribution from the vacuum (including feed)
  by `red Pk`. This discrepancy is
  the `mismatch`, to be driven to zero (at least at play level).
* Elastic contribution is already cumulative in reduced pressure units.
* `intY .core`, `uppY .core` use the unit interval; this applies to both banks!
-/

namespace State
open Packet
variable [Vacuum] (s : State)

/-- Net thickness deviation, per axial and angular coordinate. -/
def N := intY .core (s.rows .core).n + intY .core (s.rows .spin).n

/-- Net axial flux deviation, per angular coordinate (in the model's normalization). -/
def flux := intY .core (s.rows .core).j + intY .core (s.rows .spin).j

/-- Bore area deviation. -/
def diY := s.feed.iY - s.N

/-- Bore area, using units `Y = r²/2`. -/
def iY := ((1 / 2 : 𝓡) • 1 : Skt) + s.diY

/-- Encoded Neumann datum. -/
def iF :=
  s.feed.iF + gz (mean (s.flux - U • s.N)) - pane (dt s.N + U • dz s.N)

/-- Reduced pressure at bore (vacuum result with feed correction). -/
def dip := Vacuum.pressure .inner s.iY s.iF + s.feed.ip

/-- Reduced bore pressure with K contribution replaced. -/
def bore := (s.dip - kp s.dip) + red s.Pk

/-- Discrepancy due to K substitution. -/
def mismatch := s.bore - s.dip

/-- Area deviation from free reference. -/
def dY (b : Bank) :=
  s.feed.dY b -
    match b with
    | .core => liftY (intY .core (s.rows .spin).n) + uppY .core (s.rows .core).n
    | .spin => uppY .core (s.rows .spin).n

/-- Model reduced pressure. -/
def p (b : Bank) :=
  s.feed.dp b + liftY s.bore +
    match b with
    | .core => priY (s.rows .core).g
    | .spin => liftY (intY .core (s.rows .core).g) + priY (s.rows .spin).g + s.elastic

/-- Model area. -/
def Y [Base] (b : Bank) := Base.Yref b + s.dY b

end State

end ElasticDrive


section

open Set

namespace ElasticDrive


/-- Uniform tolerance of the direct Engine for feed terms. -/
abbrev tol : ℝ := Real.exp (-100)

structure Feed.Good (w : Width) (d : Feed) : Prop where
  dY : ∀ b, Packet.Good w (d.dY b)
  dp : ∀ b, Packet.Good w (d.dp b)
  iY : Packet.Good w d.iY
  iF : Packet.Good w d.iF
  ip : Packet.Good w d.ip

/-- Componentwise startup-weighted bounds. -/
structure Feed.Bounds (r : ℝ) (d : Feed) : Prop where
  dY : ∀ b, Packet.WOver (d.dY b) tWeight univ (.const r)
  dp : ∀ b, Packet.WOver (d.dp b) tWeight univ (.const r)
  iY : Packet.WOver d.iY tWeight univ (.const r)
  iF : Packet.WOver d.iF tWeight univ (.const r)
  ip : Packet.WOver d.ip tWeight univ (.const r)

/-- The Engine's feed box. -/
structure Feed.OK (w : Width) (r : ℝ) (d : Feed) : Prop where
  good : d.Good w
  bounds : d.Bounds r


/-- Bounds on mass and axial-flux reports. The plate column
includes an incoming grating contribution of order A up to tiny powers; the low and
K columns have better bounds. -/
abbrev njCost : Cost where
  lo := ‖D‖ ^ 480 * ‖A‖ / ‖K‖
  d := ‖D‖ ^ 170 * ‖A‖
  k := ‖D‖ ^ 480 * ‖A‖ / ‖K‖

/-- Bounds on the pressure increment report, in reduced convention.
In the downstream wake, we demand a rate gain when unmasked
(direct, so then narrow); here reduction gives that gain. -/
abbrev gCost (μ : Bool) (z : 𝓡) : Cost :=
  .const (‖D‖ ^ 800 * ‖A‖ * Real.exp (-0.287) * maskGain μ z)

end ElasticDrive

open ElasticDrive (Rows njCost gCost)

structure Mom.Good (w : Width) (m : Mom) : Prop where
  n : Packet.Good w m.n
  j : Packet.Good w m.j
  g : Packet.Good w m.g

open Packet (WOver mean dt)

/-- Upstream bounds. Time derivatives are needed at the slow rate
`zGain` on the low moments, for computing the pressure. For axial
flux only the angular mean is needed, but it needs a gain. -/
structure Mom.Up (z : 𝓡) (m : Mom) : Prop where
  n : WOver m.n tWeight (ZPatch z) (.const (Real.exp (-5)))
  nt : WOver (dt m.n) tWeight (ZPatch z) (.const (Real.exp (-5) * zGain z))
  ntt : WOver (dt (dt m.n)) tWeight (ZPatch z) (.const (Real.exp (-5) * zGain z ^ 2))
  j : WOver (mean m.j) tWeight (ZPatch z) (.const (Real.exp (-5) * zGain z))
  jt : WOver (dt (mean m.j)) tWeight (ZPatch z) (.const (Real.exp (-5) * zGain z ^ 2))
  g : WOver m.g tWeight (ZPatch z) (.const (Real.exp (-5) * zGain z ^ 2))

/-- The moment trial box at one bank. -/
structure Mom.Box (μ : Bool) (w : Width) (m : Mom) : Prop where
  good : m.Good w
  n : WOver m.n tWeight univ njCost
  j : WOver m.j tWeight univ njCost
  g : ∀ z, WOver m.g tWeight (ZPatch z) (gCost μ z)
  up : ∀ z, ZLeft ‖B‖ z → m.Up z

def ElasticDrive.Rows.Box (μ : Bool) (w : Width) (r : Rows) : Prop :=
  ∀ b, (r b).Box μ w

/-!
## Engine locality

For comparing two Engine states we are particularly interested in
two columns: the region through the interaction window (`front`),
and the region upstream of the core for the frozen approximation
(`precore`). When comparing moments on such a column it may be the
case that particle solutions and even the gratings differ.
-/

open Packet (Agree)

structure Mom.Match (Z : Set 𝓡) (m m' : Mom) : Prop where
  n : Agree (Column Z) m.n m'.n
  j : Agree (Column Z) m.j m'.j
  g : Agree (Column Z) m.g m'.g

namespace ElasticDrive

def Rows.Match (Z : Set 𝓡) (r r' : Rows) : Prop :=
  ∀ b, (r b).Match Z (r' b)

/-- Agreement at moment level. Does not compare gratings. -/
structure State.Match (Z : Set 𝓡) (s s' : State) : Prop where
  feed : s.feed = s'.feed
  Pk : Agree (Column Z) s.Pk s'.Pk
  rows : s.rows.Match Z s'.rows
  elastic : Agree (Column Z) s.elastic s'.elastic

/-! ## Direct solver -/

structure Input.OK (w : Width) (i : Input) : Prop where
  feed : i.feed.OK w tol
  Pk : Packet.Good w i.Pk
  kp : Packet.kp i.Pk = i.Pk
  pk_le : Packet.WOver i.Pk tWeight univ (.const (‖D‖ * ‖A‖))
  gr : Grating w i.gr
  gr_real : star i.gr = i.gr

/-- Elastic contribution to the pressure, integrated from 0 to y.
Input is the spin-bank thickness deviation. -/
class Elastic where
  response : Bool → Ypk → Ypk

variable [Elastic]

/-- Form a trial state. -/
def stateOf (μ : Bool) (i : Input) (r : Rows) : State :=
  (i, r, Elastic.response μ (r .spin).n)

structure State.Trial (μ : Bool) (w : Width) (s : State) : Prop where
  direct : Direct μ w
  input : s.input.OK w
  rows : s.rows.Box μ w
  elastic_eq : s.elastic = Elastic.response μ (s.rows .spin).n

class DirectMap where
  directSolve : Bool → Input → State

export DirectMap (directSolve)

variable [DirectMap]

structure State.Core (μ : Bool) (w : Width) (s : State) : Prop where
  trial : s.Trial μ w
  eq : directSolve μ s.input = s

open Packet (dz)

/-- Solution law. The last field identifies the plate part of the
mass displacement to better accuracy than A/K. -/
class CoreLaw : Prop where
  solve {μ w} (h : Direct μ w) {i : Input} (hi : i.OK w) :
    (directSolve μ i).input = i ∧ (directSolve μ i).Core μ w
  rig {μ w} (h : Direct μ w) :
    RigOn (directSolve μ) {i | i.OK w}
  cont {μ w} {s : State} (hs : s.Core μ w) (b : Bank) :
    Agree (Column (active μ)) (mean (dt (s.rows b).n + dz (s.rows b).j)) 0
  n_plate {μ w} {s : State} (hs : s.Core μ w) (b : Bank) :
    ‖((s.rows b).n - (if b = .core then liftY s.gr else 0)).part Label.isD‖ ≤
      ‖A‖ * Real.exp (-0.145)

/-- When two solves have the same feed and plate data, the moment
solutions agree on the precore region (even if particle densities
there can differ). For identical inputs, agreement extends through
the interaction window. -/
class CoreLocality : Prop where
  front {μ μ' w w'} {s s' : State} (hs : s.Core μ w) (hs' : s'.Core μ' w')
      (hi : s.input = s'.input) : s.Match HarmonicTransfer.front s'
  precore {μ μ' w w'} {s s' : State} (hs : s.Core μ w) (hs' : s'.Core μ' w')
      (hf : s.feed = s'.feed) (hg : s.gr.part Label.isD = s'.gr.part Label.isD) :
    s.Match HarmonicTransfer.precore s'

end ElasticDrive
end

namespace ElasticDrive

/-!
## Full wake update

Pairs of the pure (narrow) and actual (possibly wide) solutions of the
ideal engine. We always perturb a fixed reference, itself narrow, made by
direct solution without a wake mask.

The update is used to extend solutions, while agreeing on a front column
with a masked solution (needed for exact tuning and jet control).
-/

/-- Full reference solution, at zero feed and nominal goal. -/
class Reference where
  origin : State

export Reference (origin)

variable [Challenge]

/-- For the unmasked solution. First calculate the elasticity contribution
to pressure; then, using it, update the moments via the particle solver. -/
class ElasticOp where
  elastic : Duo Rows → Duo Ypk

/-- Full moment update. -/
class FullOp where
  step : Duo Input → Duo Rows → Duo Rows

variable [ElasticOp]

/-- Assemble the state pair using the elastic operation. -/
def form (i : Duo Input) (r : Duo Rows) : Duo State :=
  fun w => (i w, r w, ElasticOp.elastic r w)

end ElasticDrive
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

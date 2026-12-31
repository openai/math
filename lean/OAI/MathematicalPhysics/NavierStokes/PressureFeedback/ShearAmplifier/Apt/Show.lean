module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Recipe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Cinema
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.CertificateAndEstimatesOfRR
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Battery
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Film
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Shelf
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Modes.RealProbeHarmonics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Cell.PivotAndLabelDisplacementEquation


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set FinalInsertion NonlinearStack
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-! ## Lag inversion, through open probe apertures -/

section
open SymbolAlgebra DifferentialLayer
variable [Room] [Stage] [Gates] [InsertionBounds] [Shelf]

abbrev probeAxis : Fin 19 := 18
abbrev last := (score false).cell 16
abbrev keep := (score false).stack.compactAt 17
abbrev Osc (f : Room.world.Sym) : Prop := A.avg probeAxis f = 0

abbrev LoudState := DifferentialLayer.State Room.world.Sym
abbrev Button := LayerSplice.Knob Room.world.Sym

/-- A single absolute probe frequency. -/
def Pure (n : ℕ) (f : Room.world.Sym) : Prop :=
  ∀ t ∈ Room.world.U, ∀ x ∈ Room.world.W, ∀ θ : FinalInsertion.Ang,
    Asymptotic.Monochrome n (fun ξ => f (Room.world.here (t, x, θ + Pi.single probeAxis ξ)))

/-- Lag equation, through unseeded final-slot geometry. -/
def lag (z : LoudState) :=
  DifferentialLayer.lagZ last.b last.prim (DifferentialLayer.gram (Shelf.lead 17))
    (DifferentialLayer.beta (Shelf.lead 17)) z

/-- Oscillatory, through-probe-aperture input. -/
structure Heard (x : LoudState) (r : ℝ) : Prop where
  osc : DifferentialLayer.SPred Osc x
  through : DifferentialLayer.SPred keep x
  fee : (stock false).X.B x r

/-- Lag solution, allowing first harmonic launch tuning. -/
structure Sound (x : LoudState) (k : Button) (r : ℝ) : Prop where
  osc : KPred Osc k
  through : KPred keep k
  fee : (stock false).knob.B k r
  solved : lag k.2 = x + (k.1, 0)
  launch : k.1 = Pi.single 2 (k.1 2)
  static : A.Static (k.1 2)
  primary : Pure 1 (k.1 2)

/-- Taps are linear through their specified input domain. -/
structure Tap (P : LoudState → Prop) (G : LoudState → Button) (fee : ℝ) : Prop where
  hit {x r} : P x → Heard x r → Sound x (G x) (r + fee)
  add {x y r} : P x → Heard x r → P y → Heard y r → G (x + y) = G x + G y
  smul (a : 𝓡) {x r} : P x → Heard x r → G (a • x) = a • G x

/-- Mode by mode, inverting with uniform norm price. -/
class Beats : Prop where
  one (n : ℕ) (hn : 0 < n) :
    ∃ G, Tap (DifferentialLayer.SPred (Pure n)) G (p.B 812.56) ∧
      ∀ {x r}, DifferentialLayer.SPred (Pure n) x → Heard x r →
        KPred (Pure n) (G x) ∧ ‖G x‖ ≤ cap 812.56 * ‖x‖

def Retains (M : Mark Room.world.Sym) (G : LoudState → Button) : Prop :=
  ∀ {x r}, M.state.ok x → (∀ z, ‖z‖ < 1 → Heard (x z) r) → M.knob.ok (G ∘ x)

/-- One sounding operator for all nonzero modes. -/
class Chorus : Prop where
  all : ∃ G, Tap (fun _ => True) G (p.B 812.57) ∧
    Retains (Mark.analytic _) G ∧ Retains (Room.world.prism probeAxis) G

/-- First probe harmonic seed in Lag coordinates. -/
class Stem where
  k : Button

variable [Stem]

/-- A homogeneous solution. -/
class Grown : Prop where
  sounds : Sound 0 Stem.k (p.B 812.57)
  primary : KPred (Pure 1) Stem.k

/-- Kernel seed returned in pivot coordinates. -/
def seedButton : Button :=
  (Stem.k.1, Cell.fromLag last (Shelf.lead 16)
    ((Shelf.cup 16).v (Shelf.m 16)) Stem.k.2)

class Signed [Writer] : Prop where
  shape : Writer.shape = seedButton

end

/-! ## Cell energy through lane geometry -/

section
open Cadence Sharp Cell
open BufferedCylinder (Day Hall)

/-- Cell energy tensor, clipped at the focus. -/
def tensor (f : Focus) (s : Cell.Path) (h : Bool) (t : 𝓡) (R : GramTriple) :=
  clip f.time h t • intervalIntegral 0 1 (fun y =>
    (spot (full f).bed (s t) (battery.mode f s h t) y).tensor (s t) R)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [InsertionBounds] [Screen]

def showtime : Cell.Span := ⟨stage, onset, t1.gate nodeB, Slot.last⟩

variable [Room] [Stage] [Gates] [Marker] [Recipe] [Broadcast]
open Broadcast

/-- Cell score through any sharp chamber; applied to hypothetical
shots before comparing with actual film. On live positions the
energy tensor actually comes from these cells. -/
class Casting : Prop where
  run {j x} {q : Address} {d : Pulse} : x ∈ U j → q.Ordinary → d.OK →
    showtime.gate ≤ d.f.time - 4 * Terminal.window →
    d.f.time + 4 * Terminal.window ≤ showtime.stop →
    Focused d.f (shapeAt j x q) late →
    Run showtime d (shapeAt j x q)
  color (j) : ∀ z ∈ (flag false).S, Live z → z.1 ∈ U j →
    let q := roll 0 z
    ∀ t ∈ stage, ∀ h : Bool,
      (film z).color (if h then (duo z).plus else (duo z).minus) t =
        tensor (focus z) (shapeAt j z.1 q) h t
          ((GramTriple.mount (e j) α₂).push (traceAt j z.1 q 14 t).1)

end

/-! ## Actuator and playback -/
section

open LocalProgram Relay
variable [Room] [Stage] [Gates] [Antenna] [Broadcast]

/-- Coordinates and live set for the tapes. -/
abbrev filmSeat : SeedResponse.Seat Relay.Index where
  X := Relay.probe
  Y := 17
  live := {x | x ∈ (flag false).S ∧ Live x}

omit [Antenna] [Broadcast] in
lemma place_early (z x y) (k) (hk : Master.slot k < 16) :
    (filmSeat.place z x y).2 k = z.2 k := by
  obtain ⟨e, d⟩ := not_or.mp (Master.slot_eq_last.not.mp hk.ne)
  change Function.update (Function.update z.2 18 x) 17 y k = _
  simp [e, d]

/-- Tape with two wave amplitudes and the actuator amplitude. -/
def tape (β : Ports.Line) : SeedResponse.Tape Relay.Index where
  toSeat := filmSeat
  duo := Broadcast.duo
  plus := (flag false).S.indicator Antenna.plus
  minus := (flag false).S.indicator Antenna.minus
  actuator := (flag false).S.indicator (Antenna.drive β)

def picture (β : Ports.Line) (d : ℝ) (s : AsymptoticVector3 → Flight.Signal Relay.Index 16) :
    SeedResponse.Cinema where
  toTape := tape β
  film := Broadcast.film
  signal := s
  price := d

/-- First probe harmonic for the actuator. -/
def carrier (z : Position) : 𝓡 :=
  let m := (Broadcast.duo (filmSeat.base z)).plus.m (z.2 17)
  Modes.harmonic 1 (z.2 18) ((ShearAmplifier.gain / 2) • m)

/-- Admissibility of the carrier. -/
class Spinning : Prop where
  nice : (flag false).Nice carrier
  limit : ∀ z ∈ (flag false).S, ‖carrier z‖ ≤ cap 812.8
  compact : (flag false).Seal carrier
  mono : ∀ z ∈ (flag false).S, Asymptotic.Monochrome 1 (FinalInsertion.vary carrier z)
  gate : ∀ z ∈ (flag false).S, ∀ i a, i ≠ 16 → z ∈ (flag false).gate i a →
    carrier (z.1, z.2 + a) = carrier z

/-- Actuator knob as a launch. -/
class Actuates [Panelist] [Helm] : Prop where
  fires {β d} : Play β d → ∀ z, Panelist.knob β z = Master.ell 16 * (tape β).spark z
  vertically {β d} : Play β d → Vertical.Vertically Helm.deck (dial β d)

variable [Sponsor]

variable [Helm] [Writer] [Radio] [Chosen]

/-- Signal and kernel-film agreement. -/
class Airplay : Prop where
  matches_act {β d} : Play β d → ∃ s,
    (picture β d s).Print Helm.deck (score true) Chosen.flight ∧
      ∀ M S : Relay.Tx → AsymptoticMatrix3,
        (∀ x ∈ Helm.deck.W, ∀ t ∈ Helm.deck.span,
          S (t, x) = (picture β d s).ring Helm.deck x (fun u => M (u, x)) t) →
          Sponsor.native β M S

end

/-!
## Recording the amplification effect

Besides the film's energy identity and the seed used to write,
one needs facts linking geometry, occupation and support. And the
solution can actually be played on a larger workspace with tighter
widths: any such setup respecting the lanes.
-/

open Cadence Sharp Cell Shelf
open BufferedCylinder (Day Hall)
open scoped Matrix
open DifferentialLayer (beta)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [Room] [Stage] [Marker]

/-- Admissible replacement workspace for playback. -/
structure Rewind (w : World (Fin 19)) : Prop where
  ok : w.OK
  start : w.start = Room.world.start
  stop : showtime.stop ∈ w.U
  lanes : FinalInsertion.lanes ⊆ w.W
  times : w.U ⊆ Room.world.U
  widths : w.dirs ⊆ Room.world.dirs
  cover {old new : Relay.Pt → 𝓡} : Room.world.Nice old →
    EqOn new old (w.S ∩ Room.world.S) →
    (∀ q ∈ w.S, q.2.1 ∉ FinalInsertion.lanes → new q = 0) → w.Nice new

variable [Gates] [Shelf]

/-- Match final slot on a line. -/
structure Clasp (s : Scene) (u : Position) (t y : 𝓡) : Prop where
  wx (d) : Room.world.pathV u ((score d).wave 18) t = ShearAmplifier.probe • s.tri.kx
  wy (d) : Room.world.pathV u ((score d).wave 17) t = s.tri.ky
  pre : Room.world.pathM u (lead 16).1 t = s.F t
  axial : Room.world.pathM u (DifferentialLayer.beta (lead 16)) t *ᵥ s.tri.d = 0
  frame : Room.world.pathM u (lead 17).1 t = s.film.F t y
  post : Room.world.pathM u (DifferentialLayer.beta (lead 17)) t = s.film.B t y
  mark : Room.world.pathV u (m 16) t = (s.P y/α₂) • asymptoticUnitVec 2
  stroke : Stroke.Match Room.world.U ((cup 16).stroke (m 16) u) (s.stroke y)

open LocalProgram Broadcast
variable [WindingPlacement.Interlude] [InsertionBounds] [Screen] [Broadcast]

/-- Scene and waves across a live probe line. -/
structure Negative (s : Scene) (z : Position) : Prop where
  port : ∃ j, z.1 ∈ U j
  start : s.start = Room.world.start
  film : Broadcast.film z = s.film
  ready : s.Ready Room.world.U
  clasp (x y) : ∀ t ∈ Room.world.U, Clasp s (filmSeat.place z x y) t y
  waves : (duo z).Pair (Broadcast.film z) Room.world.U Room.world.start
    (fun t => Real.log ‖rise (Marker.focus (z.1 2)) t‖) (ShearAmplifier.cap 811.9)

variable [Antenna]

/-- Calibrated playback across lanes. -/
structure Reel (c : Position → Scene) : Prop where
  negative {z} : z ∈ (flag false).S → Live z → Negative (c z) z
  ink {β d} : Play β d → (tape β).Ink Room.world
  blank {z} : z.1 ∉ FinalInsertion.lanes → (duo z).plus.Blank Room.world.U ∧
    (duo z).minus.Blank Room.world.U ∧ (duo z).amp = 0
  fix (w) : Rewind w → ∀ src, filmSeat.Inks w src → filmSeat.EmptyAt w src →
    ∃ z, filmSeat.InkFix w z ∧
      ∀ q ∈ filmSeat.live, filmSeat.base q = q →
        (z q).Works (film q) w.U Room.world.start (duo q) (src q) SeedResponse.Studio.cost ∧
        ∀ M, RegularOn M w.U → (∀ t ∈ w.U, (M t).trace = 0) →
          (z q).Calibrated (film q) w.U Room.world.start showtime.stop (duo q) (src q)
            M ((c q).dG M) SeedResponse.Studio.cost

/-- Playing kernel film. -/
class RecordedFilm [Stem] : Prop where
  reels : ∃ c, Reel c
  nominal (β) : Stem.k.2 = (tape β).nominal Room.world

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes

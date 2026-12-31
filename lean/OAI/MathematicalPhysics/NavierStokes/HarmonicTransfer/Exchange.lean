module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TracesAtFlatCylinder
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.CylinderSelfPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Boundary
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Neck
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index

/-!
# Exchanging cylinder fields for physical collar fields

This file specifies the operators. The collar fields live on a rail
that is static in the station frame. The cylinder fields use packet
coordinates in a boosted frame. Thus a point in the collar at time
$t$ and station axial coordinate $z$ will correspond (in the core
region) to a cylinder point at time $t$ and axial coordinate $z+Ut$.

The operators are

* `echo`: through-fields to a `Common` correction (for use on both
  sides). Applied also to incident change.
* `inflate`: any raw trace pair to a collar column. Applied to
  cylinder self-field changes (`Delta`) and trial corrections
  (`Common`).

`AtRing` is the matching condition on Cauchy data at radius one.
Vacuum uniqueness in the collar lets us use it to get matching also
on actual graphs.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

namespace Schwarz

section
/-! ## Reading unit-circle Cauchy data in neck coordinates -/

variable [EmissionCurve] {s : Segment}

/-- Cylinder axial coordinate in the boosted frame. -/
abbrev boost (t x : 𝓡) : 𝓡 := EmissionCurve.z x + U * t

/-- Height of the unit-radius cylinder over reference wall, in the neck. -/
abbrev ringH (x : 𝓡) := 1 - EmissionCurve.r x

def locate (t z : 𝓡) := EmissionCurve.unz (z - U * t)

/-- Sampling point at the eye, unit ring.
Unpadded height; used only in the core. -/
def eye (t z θ : 𝓡) : Face × 𝓡 :=
  (((t, locate t z), θ), ringH (locate t z))

/-- Ring evaluation, using the local change of variables. -/
def atEye (a : Air (TrigonometricField s.skin.sky)) (t z θ : 𝓡) : Air 𝓒 :=
  a.via fun f => f (eye t z θ)

abbrev ringZone (s : Segment) (R : ℝ) := s.zone fun x => ‖bar x‖ ≤ R

/-- Air collar matched to cylinder pair in the given region. -/
def AtRing (R : ℝ) (a : Air (TrigonometricField s.skin.sky)) (q : TracePair s.tile) : Prop :=
  ∀ t ∈ s.tile.dom, ∀ x, ‖bar x‖ ≤ R → ∀ θ,
    a.φ (((t, x), θ), ringH x) = Packet.eval (t, boost t x) θ q.pot ∧
    a.v.r (((t, x), θ), ringH x) = Packet.eval (t, boost t x) θ q.flux

namespace AtRing

variable {R S : ℝ} {a b : Air (TrigonometricField s.skin.sky)} {p q : TracePair s.tile}

theorem mono (h : AtRing R a p) (le : S ≤ R) : AtRing S a p :=
  fun t ht x hx => h t ht x (hx.trans le)

theorem add (h : AtRing R a p) (h' : AtRing R b q) : AtRing R (a + b) (p + q) := by
  intro t ht x hx θ
  obtain ⟨h₁, h₂⟩ := h t ht x hx θ
  obtain ⟨h₃, h₄⟩ := h' t ht x hx θ
  exact ⟨(congrArg₂ (· + ·) h₁ h₃).trans (map_add (Packet.eval _ _) _ _).symm,
    (congrArg₂ (· + ·) h₂ h₄).trans (map_add (Packet.eval _ _) _ _).symm⟩

end AtRing

end

section

/-!
## Echoing through collar data to the cylinder

From any small through-field and its observed diagnostic at center,
form a `Common` correction for the cylinder solve, agreeing at the unit
radius. We need only the collar data for this, provided we assume also
a bound on the mean radial primitive, typically proved separately by
an axial flux identity through the bore.
-/

/-- The change vanishes during handoff. -/
def AirBlank (a : Sky) : Prop :=
  ∀ s : Segment, s.column.AirEq
    {x | x ∈ s.skin.dom ∧ Overlap x.1.1} (a s) 0

variable [EmissionCurve]

/-- Input estimates, with a bound on the mean radial primitive. -/
structure Clear (a : Sky) : Prop where
  chord : PairedChord a
  blank : AirBlank a
  vac (s : Segment) :
    s.column.Vacuum (ringZone s (scalePowerNorm 0.104)) (EmissionCurve.surface s.skin) (a s)
  pot (s : Segment) : ∀ t ∈ s.tile.dom, ∀ z, ‖z‖ ≤ scalePowerNorm 0.104 → ∀ θ,
    JetBound (s.directions (t, z)) (fun p => (atEye (a s) p.1 p.2 θ).φ) (t, z) (cost 6)
  vel (s : Segment) : ∀ t ∈ s.tile.dom, ∀ z, ‖z‖ ≤ scalePowerNorm 0.104 → ∀ θ,
    ‖(atEye (a s) t z θ).v‖ ≤ cost (-1.7)
  radial (s : Segment) : ∃ M, ∀ t ∈ s.tile.dom, ∀ z, ‖z‖ ≤ scalePowerNorm 0.104 → ∀ θ,
    JetBound (s.directions (t, z)) (fun p => (atEye (a s) p.1 p.2 θ).v.r) (t, z) M
  mean (s : Segment) : ∀ t ∈ s.tile.dom, ∀ z, ‖z‖ ≤ scalePowerNorm 0.104 →
    ‖intervalIntegral 0 z
      (fun w => intervalIntegral 0 1 fun u => (atEye (a s) t w (2 * cpi * u)).v.r)‖ ≤ cost (-1.7)

variable [Capacity]

class Echo where
  echo : Sky → Cap.Goal → Common

export Echo (echo)

variable [Echo]

class EchoAPI : Prop where
  echo_fit {a : Sky} (ha : Clear a)
      {g : Cap.Goal} (slow : ∀ l, Cap.Slow .wide (g l)) (small : ‖g‖ ≤ cost (-1.7)) :
    (echo a g).Fits (cost 6) (cost (-1.7))
  echo_tell (a : Sky) (g : Cap.Goal) : (echo a g).tell = g
  echo_ring {a : Sky} (ha : Clear a) (g : Cap.Goal) (s : Segment) :
    AtRing (scalePowerNorm 0.102) (a s) ((echo a g).pair s)
  echo_disc {a : 𝓡 → Sky} {g : 𝓡 → Cap.Goal}
      (ha : ∀ z, ‖z‖ < 1 → Clear (a z))
      (da : Disc a) (dg : Disc g) :
    Disc (fun z => echo (a z) (g z))

export EchoAPI (echo_fit echo_tell echo_ring echo_disc)

end

section
/-!
## Input from the center cylinder

Changes of the two self fields in the cylinder vacuum solve (Paper II
A16), relative to a frozen potential at handoff. Low/high split; the
high fields are supported near the core, in physical space too.

Keep their Cauchy data as packets $(P,W)$: potential and normal velocity
at radius one. The gauge has already been fixed: these are **raw**
fields even on the mean (not derivatives or primitives).
-/

variable [ExRad]

abbrev Deep (side : Side) :=
  ∀ s : Segment, TrigonometricField (s.tile.prod (PhysicalExtension.cartTile side))

abbrev Piece (side : Side) := (Trace × Trace) × Deep side

/-- Both pieces on both sides. -/
abbrev Delta := ∀ side : Side, Piece side × Piece side

namespace Piece

variable {side : Side}

abbrev pot (p : Piece side) := p.1.1
abbrev radial (p : Piece side) := p.1.2
abbrev deep (p : Piece side) := p.2

/-- Raw pair on a segment. -/
abbrev trace (p : Piece side) (s : Segment) : TracePair s.tile :=
  (p.pot s, p.radial s)

structure Fit (f : Trace) : Prop where
  real : ∀ s, star (f s) = f s
  sync : ∀ i x, x ∈ Segment.full.slab.dom → Early x.1 → f .pre i x = f .full i x
  blank : ∀ s i x, x ∈ s.slab.dom → Overlap x.1 → f s i x = 0

structure Good (p : Piece side) : Prop where
  pot : Fit p.pot
  radial : Fit p.radial
  real : ∀ s, star (p.deep s) = p.deep s
  pot_le : ∀ s, ‖p.pot s‖ ≤ cost 5
  radial_le : ∀ s, ‖p.radial s‖ ≤ cost 0.1
  red_le : ∀ s, ‖Packet.red (p.pot s)‖ ≤ cost 0.1
  patch : ∀ (s : Segment), ∀ t ∈ s.tile.dom, ∀ z,
    PhysicalExtension.Patch t z (p.pot s) (p.radial s) (fun x => p.deep s (t, x))
  harm : ∀ (s : Segment), ∀ t ∈ s.tile.dom, ∀ x ∈ (PhysicalExtension.cartTile side).dom,
    clap Set.univ (fun X => p.deep s (t, X)) x = 0

structure Low (p : Piece side) : Prop extends p.Good where
  pot_rate : ∃ M, p.pot.Small M
  radial_rate : ∃ M, p.radial.Small M
  deep_le : ∀ s, ‖p.deep s‖ ≤ cost 5

structure High (p : Piece side) : Prop extends p.Good where
  vanish : ∀ (s : Segment) i x, x ∈ s.slab.dom → scalePowerNorm 0.094 ≤ ‖x.2‖ →
    p.pot s i x = 0 ∧ p.radial s i x = 0
  compact : ∀ (s : Segment), ∀ t ∈ s.tile.dom, ∀ x ∈ (PhysicalExtension.cartTile side).dom,
    scalePowerNorm 0.094 ≤ ‖x 2‖ ∨ area x ≤ 1 / 4 ∨ 1 ≤ area x → p.deep s (t, x) = 0

end Piece

namespace Delta

abbrev low (d : Delta) (side) := (d side).1
abbrev high (d : Delta) (side) := (d side).2
abbrev total (d : Delta) (side) := d.low side + d.high side

structure Ready (d : Delta) : Prop where
  low : ∀ side, (d.low side).Low
  high : ∀ side, (d.high side).High
  rate : TrigonometricField.Rate (1, 0) (fun x => Segment.full.tFreq x.1)
    ((d.low .inner).deep .full)

end Delta

end
end Schwarz

namespace FastPack
open Schwarz
variable [ExRad] {side : Side}

fast_pair 𝓡 (Deep side)
fast_pair 𝓡 (Piece side)
fast_pair 𝓡 (Piece side × Piece side)
fast_pair 𝓡 Delta

end FastPack

/-!
## Cylinder air, including for trial data

We can always realize packet Cauchy data by a physical air collar
in the neck, even for trial data, without relying on global
solutions. This makes every intermediate cylinder solution a local
solution in the same sense of collar vacuum and mechanics as used
in the end solver.

The collar may be cut off away from the core, but remains an air
column on the whole tile with good size estimates.
-/

namespace Schwarz

class Inflator where
  inflate (s : Segment) : TracePair s.tile →L[𝓒] Air (TrigonometricField s.skin.sky)

export Inflator (inflate)

end Schwarz

variable [Schwarz.Inflator]

/-- The air collar for the feedback field. -/
def ThroughLayer.Common.air [Capacity] (c : Common) : Sky :=
  fun s => Schwarz.inflate s (c.pair s)

namespace Schwarz

section
variable [ExRad]

def Piece.air {side} (p : Piece side) : Sky :=
  fun s => inflate s (p.trace s)

/-- The air collar for the self-field change. -/
def Delta.self (d : Delta) (side : Side) : Sky :=
  (d.total side).air

/-- Both sides. -/
abbrev Delta.both (d : Delta) : Atmosphere :=
  fun s i => d.self i s

def Delta.bass (d : Delta) : Atmosphere :=
  fun s i => (d.low i).air s

def Delta.highs (d : Delta) : Atmosphere :=
  fun s i => (d.high i).air s

theorem Delta.split (d : Delta) (s) : d.both s = d.bass s + d.highs s :=
  funext fun i => map_add (inflate s) ((d.low i).trace s) ((d.high i).trace s)

end

variable [EmissionCurve]

/-- Requirements for center air changes, harmonic in the core. -/
structure Winds (a : Sky) (φ v : ℝ) : Prop where
  chord : PairedChord a
  blank : AirBlank a
  vac (s : Segment) : s.column.Vacuum (s.zone Core) s.surface (a s)
  pot (s) : ‖(a s).φ‖ ≤ φ
  vel (s) : ‖(a s).v‖ ≤ v

abbrev yaw : ℝ := ‖K‖⁻¹
abbrev beats (s : Segment) (t) := (s.tFreq t)⁻¹
abbrev run (s : Segment) (t z) := (s.zFreq t z)⁻¹

open Classical in
def stride (s : Segment) (t x) :=
  if Core x then run s t (boost t x) else (s.farFreq t x)⁻¹

abbrev ball (X : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ X}
abbrev arc (s : Segment) (t x) := (ball (beats s t) ×ˢ ball (stride s t x)) ×ˢ ball yaw

abbrev slant (s : Segment) (x : Face) :=
  arc s x.1.1 x.1.2 ×ˢ Column.heightTile.cap

def Fine {s : Segment} (a : s.Sky) (x : Face) (M : ℝ) : Prop :=
  Airwise (fun (f : TrigonometricField s.skin.sky) => ∀ h ∈
    Column.heightTile.dom, JetBound (slant s x) f (x, h) M) a

class InflateAPI : Prop where
  inflate_vac (s) (p : TracePair (Segment.tile s)) :
    s.column.Vacuum (s.zone Core) (EmissionCurve.surface s.skin) (inflate s p)
  inflate_ring (s) (p : TracePair (Segment.tile s)) :
    AtRing (scalePowerNorm 0.105) (inflate s p) p
  inflate_graph {s : Segment} (p : TracePair s.tile) {y r : ExteriorPotential.Sheet s.tile}
      (hy : ‖y - ExteriorPotential.half‖ ≤ Column.reach)
      {t x h : 𝓡} (ht : t ∈ s.tile.dom) (hx : Core x) (hh : ‖h‖ < Column.reach)
      (θ : 𝓡)
      (ey : Packet.eval (t, boost t x) θ y = ((EmissionCurve.r x + h : 𝓡) : 𝓒) ^ 2 / 2)
      (er : Packet.eval (t, boost t x) θ r = (EmissionCurve.r x + h : 𝓡)) :
    (inflate s p).via (fun f => f (((t, x), θ), h)) =
      (p.atY y r).via (Packet.eval (t, boost t x) θ)
  self_winds [ExRad] {d : Delta} (hd : d.Ready) (side) : Winds (d.self side) (cost 5) (cost 0.2)
  common_winds [Capacity] {c : Common} (hc : c.Valid) : Winds c.air (cost 7) (cost (-1.5))
  piece_winds [ExRad] {side} {p : Piece side} : p.Good → Winds p.air (cost 5) (cost 0.2)
  fine_low [ExRad] {side} {p : Piece side} : p.Low → ∀ (s : Segment), ∀ x ∈ s.zone Core,
    Fine (p.air s) x (cost 5)
  high_zero [ExRad] {side} {p : Piece side} : p.High → ∀ (s : Segment),
    s.column.AirEq (s.zone Far) (p.air s) 0

export InflateAPI (inflate_vac inflate_ring inflate_graph self_winds common_winds
    piece_winds fine_low high_zero)

end Schwarz
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

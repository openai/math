module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapCollar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigExtract
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PotentialsOfIncidentPortFields
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Time
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Tile

/-!
# Air fields of an incident potential on the reference rail

The constructor is used only where the potential yields fields at the
appropriate rates. Coordinates as in `Incident.veil`, i.e. terminal units,
lab frame.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Incident

open Analysis.AsymptoticField Slot Set FiberEquations
open scoped Matrix FastCol FastPack

section
variable [Scale] [EmissionCurve]

/-- Physical sample, in cylindrical components. -/
def sample (φ : 𝓡 → AsymptoticVector3 → 𝓡) (t x a h : 𝓡) : Air 𝓒 :=
  let p := EmissionCurve.chart ![x, a, h]
  (Air.cyl a (φ t p) (cgrad univ (φ t) p)).via (fun r => (r : 𝓒))

variable [Params] {d : ℕ}

/-- Coordinates on the air tile: `face` (time, meridian, angle, height)
or `transposed` (swap angle and height). -/
abbrev Sheet := ((𝓡 × 𝓡) × 𝓡) × 𝓡

/-- Linear layout of rail coordinates. -/
structure Row where
  t : Sheet →L[𝓡] 𝓡
  x : Sheet →L[𝓡] 𝓡
  a : Sheet →L[𝓡] 𝓡
  h : Sheet →L[𝓡] 𝓡

def face : Row :=
  ⟨Frame.t, Frame.z, (ContinuousLinearMap.snd ..).comp (.fst ..), .snd ..⟩

def transposed : Row :=
  ⟨Frame.t, Frame.z, .snd .., (ContinuousLinearMap.snd ..).comp (.fst ..)⟩

/-- One component of the physical sample, in these coordinates. -/
def Row.read (r : Row) (m : Profile d) (i : Air.Key) (p : Sheet) : 𝓒 :=
  i.get (sample m.φ (r.t p) (r.x p) (r.a p) (r.h p))

def fields (b : Tile Sheet) (r : Row) (m : Profile d) : Air (TrigonometricField b) :=
  let g i := TrigonometricField.build b (r.read m i)
  (g .pot, g .r, g .z, g .a)

section Physical
variable (b : Tile ((𝓡 × 𝓡) × 𝓡)) (m : Profile d)

/-- Incident potential on the air column (field representation). -/
def air : Air (TrigonometricField b.sky) :=
  fields b.sky face m

/-- Air data correctly records the incident field as a vacuum column. -/
structure Good : Prop where
  real : star (air b m) = air b m
  periodic : (air b m).All (TrigonometricField.ZPeriodic EmissionCurve.per)
  trig : (air b m).All (TrigonometricField.Trig ((0, 1), 0))
  eval {t x a h} : (((t, x), a), h) ∈ b.sky.dom →
    (air b m).via (fun f => f (((t, x), a), h)) = sample m.φ t x a h
  vacuum :
    (Column.fld b Frame.et Frame.ez (0, 1)).Vacuum b.dom (EmissionCurve.surface b) (air b m)

theorem Good.angular {b m} (h : Good (d := d) b m) :
    (air b m).All (TrigonometricField.Periodic ((0, 2 * cpi), 0)) := by
  have e : ((0, 2 * cpi), 0) = (2 * cpi) • (((0, 1), 0) : Sheet) := by simp
  rw [e]
  exact Air.Key.all_of_get fun i _ hp hp' =>
    (i.all h.trig).periodic hp hp' (by simpa using wave_periodic 0)

end Physical

section Packet
variable (b : Tile (𝓡 × 𝓡)) (m : Profile d)

/-- Incident potential on the air column (packet representation). -/
def airP : Air (Packet b.sky) :=
  (fields (b.sky.prod Tile.angular) transposed m).via TrigonometricField.extractAngular

/-- Air data correctly records the incident field, packet version. -/
structure GoodP : Prop where
  real : star (airP b m) = airP b m
  periodic : (airP b m).All (Packet.ZPeriodic EmissionCurve.per)
  angular : (airP b m).All Packet.Angular
  eval {t x h} : ((t, x), h) ∈ b.sky.dom → ∀ a,
    (airP b m).via (Packet.eval ((t, x), h) a) = sample m.φ t x a h
  vacuum :
    (Column.pkt b Frame.et Frame.ez).Vacuum b.dom (EmissionCurve.wall b) (airP b m)

end Packet
end

open Match
open scoped Matrix.Norms.Elementwise

/-! ## Long flight (regular return port) -/

section
variable [Scale] [Params] [FarApart]

def FlightJet (A : ℝ) (f : Packet CylinderEvolution.win.slab.sky) : Prop :=
  ∀ i p, p ∈ CylinderEvolution.win.slab.sky.dom →
    JetBound ({d | ‖d‖ ≤ ‖p.1.1‖ / ‖B‖} ×ˢ {h | ‖h‖ ≤ Column.reach}) (f i) p A

variable [EmissionCurve] {d : ℕ}

/-- Air column contribution from regular return port. -/
def _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.Slow.longAir
    (y : Slow d) : Air (Packet CylinderEvolution.win.slab.sky) :=
  airP CylinderEvolution.win.slab (slow y)

/-- Certification for the long solver. The gain in the velocity estimate
comes from paying an inverse ambient radius for each derivative. -/
structure Flight (y : Slow d) : Prop extends GoodP CylinderEvolution.win.slab (slow y) where
  pot : FlightJet (scalePowerNorm (-2.25)) y.longAir.φ
  vel : y.longAir.v.All (FlightJet (scalePowerNorm (-3.25)))
  blank : y.longAir.All fun f => ∀ i p,
    p ∈ CylinderEvolution.win.slab.sky.dom → p.1.1 ≤ CylinderEvolution.overlap → f i p = 0

class LongLaw : Prop where
  flight {d : ℕ} {y : Slow d} : y.OK → Flight y
  disc {d : ℕ} : RigOn Slow.longAir {y : Slow d | y.OK}

end

/-! ## Extra incident in the impulse window -/

variable [Scale] [Params] [EmissionCurve]

/-- Extra incident on the air column. -/
def _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.Kick.wind {d} (y : Kick d) :=
  air Impulse.wide (gust y)

def kickDirs (t : 𝓡) : Set (((𝓡 × 𝓡) × 𝓡) × 𝓡) :=
  {v | ‖v.1.1.1‖ ≤ (Impulse.rate t)⁻¹ ∧ ‖v.1.1.2‖ ≤ 1 ∧ ‖v.1.2‖ ≤ 1 ∧ ‖v.2‖ ≤ 1}

/-- Certification for the impulse solver. Includes estimates with
sharp time widths at each point. -/
structure KickGood {d} (y : Kick d) : Prop extends Good Impulse.wide (gust y) where
  jet : y.wind.All fun f : TrigonometricField Impulse.wide.sky => ∀ p ∈ Impulse.wide.sky.dom,
    JetBound (kickDirs p.1.1.1) f p extraAmp
  zero {p} : p ∈ Impulse.wide.sky.dom → p.1.1.1 ≤ Impulse.start →
    y.wind.via (fun f => f p) = 0

class KickLaw : Prop where
  good {d} {y : Kick d} : y.OK → KickGood y
  disc {d} : RigOn Kick.wind {y : Kick d | y.OK}
  zero {d} : (0 : Kick d).wind = 0

end HarmonicTransfer.Incident

end

end OAI.MathematicalPhysics.NavierStokes

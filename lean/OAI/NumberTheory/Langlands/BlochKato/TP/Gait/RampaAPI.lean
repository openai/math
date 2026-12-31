module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Bearing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Performs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Shapes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Width
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Read
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Power

/-!
# Gait API

Compactness, assay, and the
bearing between Arch and raw cohomological equations. `Gait.API`
also exports forest, era, palette and digitization to avoid
redundant activations downstream.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Desk

section

variable (d : Desk K) {A : Aura K} {R : Rates K} {ℓ : LieQuotient K}
  {S : Finset (Place ℚ)} {I : Batch}
  (bat : Battery A R ℓ S I)
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] (rot : Rotor K p J)

/-- The raw zoom API at a desk and battery. -/
structure Chart : Prop where
  station : Station A.panel d (bat.fleet.roll rot) bat.spin
  framed : d.Framed (A.dust I).X
  assay : d.Assay (bat.fleet.roll rot)
  adjusts : d.Adjusts (bat.fleet.roll rot)
  shapes : d.Shapes (bat.fleet.roll rot)
  bends : d.Bends (bat.fleet.roll rot)

end

variable (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  {W : D.Swivel dye} {R : Rates K} {I : Batch} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] (rot : Rotor K p J)

/-- The Gait API from one cascade configuration. -/
structure Journey : Prop extends d.Chart bat rot where
  performs : d.Performs B T U bat rot
  bearing : d.Bearing B T U bat rot

end Desk

/-- Main predicate of Gait. Carries:
* Some upstream APIs (convenience).
* Gear compactness in T's target point's sense.
* Chart for recovery equations on the raw side, i.e. in H¹.
* Journey, interfacing the raw equations to Gear: combines Chart,
  Performs (vertex laws), Bearing (Gear ⇒ raw equation in the High
  regime; raw equation ⇒ Gear in the Probe regime; via emits).

Seeds include an explicit battery for Chart/Journey; for Journey the
aura comes from the composite zoom given by T,U. -/
structure API (R : Rates K) : Prop where
  forest : Fabric.ForestTheorem
  glyph : Pixel.GlyphAPI K
  era : Pixel.EraAPI K
  palette : PaletteAPI K
  performing {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
      (T : TanShift D.E) (U : Zoom T.target) (W : D.Swivel dye)
      (h : (W.aura (T.zoom U)).Shines R) :
    B.Performing T U W R h
  compact (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
      (T : TanShift D.E) {J : Type} [Fintype J] (r : Echo.Radar K J)
      (x y : ℕ) (l : Label K) (k : ℕ) :
    T.target.Compact (d.Gear dye B.bass T r x y l k)
  chart {d : Desk K} {A : Aura K} {ℓ S I} {p : ℕ} [Fact p.Prime]
      {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J} :
    Sailing rot ℓ → d.Plays A.D S → ∀ bat : Battery A R ℓ S I, d.Chart bat rot
  journey {d : Desk K} {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {ℓ S I}
      {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J} :
    Charged R W ℓ S → Sailing rot ℓ → d.Plays D S →
    ∀ (B : Braid D dye) (T : TanShift D.E) (U : Zoom T.target)
      (bat : Battery (W.aura (T.zoom U)) R ℓ S I),
      d.Journey B T U bat rot

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Engine
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station.Arrival
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station.Adjust
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station.Switch
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance

/-!
# Driving with a battery

Assembly of the desk-level API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open scoped Echo.High

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Fabric.ForestTheorem] [PaletteAPI K]
  {R : Rates K} {ℓ : LieQuotient K} {S : Finset (Place ℚ)} {I : Batch} {d : Desk K}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J}

theorem chart (wing : Wing.API K)
    {A : Aura K} (sa : Sailing rot ℓ) (pl : d.Plays A.D S)
    (bat : Battery A R ℓ S I) : d.Chart bat rot := by
  classical
  obtain rfl := pl.seats
  have use := (bat.a.toShines.boarded I.troupeBatch).X_use
  have e : d.b = A.panel.b := pl.b
  have rig : REC.Rig A.panel d.S (bat.fleet.roll rot) bat.spin :=
    ⟨pl.openWindow.imp fun _ h => (Finset.mem_erase.mp h).symm,
      A.panel_ok, use, bat.works.league sa.sound sa.lesser, bat.works.snip⟩
  have st : Station A.panel d (bat.fleet.roll rot) bat.spin :=
    ⟨rig, pl.toValid, e.symm, fun ne _ _ dr => wing.paid pl.toValid ne dr use⟩
  exact ⟨st, ⟨pl.toValid, A.panel.P, by rw [e]; exact use.loom.toAligned⟩,
    st.assay, st.adjusts, st.shapes, st.bends⟩

variable [ContactMarginal K] [PrimeDistribution K] [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}

theorem journey (wing : Wing.API K) (echo : Echo.EchoAPI) (glyph : Pixel.GlyphAPI K)
    (sa : Sailing rot ℓ) (pl : d.Plays D S)
    (B : Braid D dye) (T : TanShift D.E) (U : Zoom T.target)
    (bat : Battery (W.aura (T.zoom U)) R ℓ S I)
    (dp : B.Performing T U W R bat.a.toShines)
    (ground : ∀ m [NeZero m], Mesh.Ground B T m)
    (performs : Station (W.aura (T.zoom U)).panel d (bat.fleet.roll rot) bat.spin →
      d.Performs B T U bat rot) :
    d.Journey B T U bat rot := by
  obtain rfl := pl.seats
  have c := chart wing sa (A := W.aura _) pl bat
  have rated : Echo.Rated (rot.radar R d.S) ℓ :=
    ⟨inferInstanceAs R.Valid, bat.taxed, glyph.letter sa.sound sa.lesser⟩
  exact ⟨c, performs c.station,
    d.bearing B T U bat rot echo wing pl.toValid pl.b.symm rated c.framed dp ground⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait

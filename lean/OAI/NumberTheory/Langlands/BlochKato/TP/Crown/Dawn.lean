module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Court
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Orbiter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A1Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExhibitAPI.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.CallAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.LighthouseTheorem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PlayChord

/-!
# Dawn

The launch inputs lead to a Court and agreement of lights. This is
the choice on which all later choices rest.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP Local Launch Armor

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {d : Type} [Fintype d]

structure Zenith (R : Rates K) (χ : Chime K d)
    (A : Aura K) (e : Court A.S) : Prop where
  lights : Lights R χ A
  sound : A.Sound R
  bells : ∃ (g : A.D.Gnomon e.G) (m : A.L.Meridian g),
    g.Balanced A.dye ∧ m.Chord e.C

variable (K) in
structure Morning : Prop where
  receipt : Pixel.ReceiptAPI K
  sound : SoundAPI
  exhibit : ExhibitAPI
  strength : A1Law
  spray : HaveSpray
  call : CallAPI
  choir : Local.Choir
  lighthouse : LighthouseTheorem

variable [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid]

theorem Morning.atDawn (kits : Morning K) {χ : Chime K d} {A : Aura K} (lights : Lights R χ A)
    (rings : ∃ (G : ℕ → Globe) (g : A.D.Gnomon G), (∀ i, (G i).Works) ∧ g.Balanced A.dye) :
    ∃ e, Zenith R χ A e := by
  have := kits.exhibit
  have := kits.strength
  have := kits.spray
  have := kits.call
  obtain ⟨G, g, works, balanced⟩ := rings
  have sound := kits.sound K R A lights.stage
  have ready : A.S.Ready := sound.bright.ready
  have chord U : (A.S.F U).Chord := (ready.weft U).chord kits.receipt
  have strong := A1Law.strong kits.receipt ready
  obtain ⟨B, aff, il, sky, checked, bench⟩ := ExhibitAPI.exhibits R ready
  obtain ⟨m, C, ring⟩ := CallAPI.call R lights.stage.fixture ready.toPrimed g
  have sync : Sync A.fixed C := fun i M x ↦ ⟨m.run i M x, (ring i M x).symm⟩
  obtain ⟨L, reachable⟩ := kits.choir.chamber A.fixed C ready.toPrimed
    lights.stage.fixture.decorated.reveals works sync
  have lit := kits.lighthouse kits.receipt A.S ready L reachable
  let e : Court A.S :=
    ⟨ready, chord, strong, B, aff, il, sky, checked, bench, G, works, C, L, reachable, lit⟩
  exact ⟨e, lights, sound, g, m, balanced, ring⟩

theorem Morning.dawn (kits : Morning K) {χ : Chime K d} (orb : Orbiter R χ) :
    ∃ A e, Zenith R χ A e := by
  obtain ⟨A, lights, rings⟩ := orb
  exact ⟨A, kits.atDawn lights rings⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown

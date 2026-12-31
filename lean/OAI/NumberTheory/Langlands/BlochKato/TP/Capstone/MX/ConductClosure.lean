module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Conduct
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Transport
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.CascadeClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.CrossingClosure

/-!
# Activation: `Conduct`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false
open Studio Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
  {src : Rotor K p I} {rot : Rotor K p J}

theorem conduct (pw : Powered R) (ch : Charged R W ℓ S)
    (sx : Sailing src ℓ) (sy : Sailing rot ℓ) (B : Braid D dye) (T : TanShift D.E) :
    Conduct B T R S src.X rot.X := by
  intro M inter d pl
  refine transport (service pw ch sx pl B T) (service pw ch sy pl B T) ?_
  intro e _
  obtain ⟨Ω⟩ := pw.zoom (epochIndex := e) T.target
  obtain ⟨bat⟩ := pw.battery (A := W.aura (T.zoom Ω))
    ⟨ch.fixture,ch.ok⟩ ch.face ch.taxed Concerto.theater
  refine ⟨Ω,_,_,?_,flowing ch sx pl B T Ω bat,flowing ch sy pl B T Ω bat⟩
  intro x y l k dr
  obtain ⟨ne,go⟩ := (Orchestra.drive_iff _ _).mp dr
  exact (Palace.crossing R).carries _ bat ch pl sx sy inter ne go

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

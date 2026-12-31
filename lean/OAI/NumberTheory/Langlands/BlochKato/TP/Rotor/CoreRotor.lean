module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Radar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Running the rectangular assays with a Rotor
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Rotor

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime] {J : Type}

abbrev radar (rot : Rotor K p J) (R : Rates K) (S : Finset (Place ℚ)) :
    Gait.Echo.Radar K J :=
  ⟨R, S, rot.X⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Rotor

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.VISAK.Visa
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Cargo

import OAI.NumberTheory.Langlands.BlochKato.TP.Packed
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Freight

/-!
# Cargo for AV

Assembly file.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Code

theorem cargo_visak
    [Division] [TorsionData] [Phases]
    {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
    [Fintype d]
    (R : Rates K) [R.Valid] (χ : Chime K d) :
    Launch.Cargo R χ VISAK := by
  intro _ _ _ w W B s
  exact ⟨Launch.cargo_tec R χ w W B s, Launch.cargo_scalarGood R χ w W B s⟩

end OAI.NumberTheory.Langlands.BlochKato.TP

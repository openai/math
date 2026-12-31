module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.HasEnergy.Energy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rates

/-!
## Compatibility: a null-continuous seam energy giving the catalog rates
on every compact positive seam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def Packets.Feasible (P : Packets K) (R : Rates K) : Prop :=
  ∃ e, P.HasEnergy e ∧ ∀ (p : Seam K) hp hb, e p = R.energy (p.profile hp hb)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

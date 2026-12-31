module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Provisions
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Anniversary
public import OAI.NumberTheory.Langlands.BlochKato.Order

/-!
# Reaching the arithmetic inequality

Here use the comparison through actual analytic solutions,
without needing an earlier conclusion of equality from an
adiabatic comparison.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio Scale Crown

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PeriodRings] [LocalWDData]

theorem Provisions.lowerRat {R : Rates K} {H : HilbRep (TimeGroup K)}
    (prov : Provisions R H) (squeeze : Anniversary R) :
    LowerRat := by
  let := Epoch.standard
  intro p _ V ι g s wt
  rcases le_total (V.ordL ι ∅) (V.hSelmer ∅) with done | upper
  · exact done
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h, ⟨_, air⟩, hdr⟩ := prov.find ι V g s wt upper
  rw [h.analytic, h.earned (squeeze.earned prov.toPowered air hdr h)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo

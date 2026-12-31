module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Work
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Veil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Thermal

/-!
The incidence credential from Mikado, as needed for calibration.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Marquetry Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable (T : Zoom A.E) (Y : Yard A p I)

def Opened (w : VPlace) (d t t' : ℝ≥0) (le : t ≤ t') : Prop :=
  Mikado.Unveiled T (height p) ((Y.q d).mill w t t' le)
    (Crown.kiln T (Y.q d) w t t' le)

def Visible (w : VPlace) : Prop :=
  ∀ᶠ d in atTop, ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
    Opened T Y w d t t' le

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

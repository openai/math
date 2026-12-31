module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carriage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Little

/-!
# The Y package used with the World axioms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d]
variable [Division] [TorsionData] [Quartic] [Package]

abbrev Assembly (R : Rates K) (χ : Chime K d) (w : Widths)
    (W : World (Chart.little K) w χ.weight) :=
  Carriage R (Chart.little K) w W.B W.E

end OAI.NumberTheory.Langlands.BlochKato.TP.Y

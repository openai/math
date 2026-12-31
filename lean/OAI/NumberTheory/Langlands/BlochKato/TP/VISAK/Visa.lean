module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.ScalarGood.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid

/-!
# Additional inputs for the visibility argument
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Extra conditions on a site with braid, used to achieve visibility.

The first is for flight estimates and the second to be used along
with scions in the cube estimates. -/
structure VISAK (D : Cadre K) (dye : D.Pigment) (B : Braid D dye) : Prop where
  tec : Peel.Tec D dye
  scalar : D.ScalarGood B.sm

end OAI.NumberTheory.Langlands.BlochKato.TP

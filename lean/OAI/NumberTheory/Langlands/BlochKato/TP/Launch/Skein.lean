module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Timber
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Pad ED ED.Code Cap

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {α : Type} [Fintype α]

variable [Division] [TorsionData] [Phases] [Quartic] [Package]

structure Skein (R : Rates K) (χ : Chime K α) (w : Widths)
    (W : World (Chart.little K) w χ.weight)
    (B : Braid (W.B.cadre W.E w) ((W.B.cadre W.E w).weave (W.B.dye W.E w))) : Prop where
  timber : Timber R χ w W
  ibex : (W.B.cadre W.E w).Ibex (W.B.dye W.E w) (W.B.resin W.E w)
  creek : (W.B.cadre W.E w).Creek (W.B.dye W.E w)
  ok : ((W.B.cadre W.E w).weave (W.B.dye W.E w)).OK
  face : ((W.B.cadre W.E w).weave (W.B.dye W.E w)).Face R
  sm_eq : B.sm = W.B.resin W.E w
  scions : (W.B.cadre W.E w).Scions ((W.B.cadre W.E w).weave (W.B.dye W.E w)) B.sm

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch

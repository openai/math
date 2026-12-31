module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreLower
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.PreludeFleet
import OAI.NumberTheory.Langlands.BlochKato.TP.TateOK
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.VanishingClosure
import OAI.NumberTheory.Langlands.BlochKato.LocalZeroClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.GeometricConsequences
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure
import OAI.NumberTheory.Langlands.GeoProof

/-! Shared arithmetic inputs to the comparisons. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Funds

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  geoAPI weightPurity nonnegativeVanishing localZero

public theorem fleet : SquadronSupply := by
  have := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.consequences.companions
  have := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.consequences.models
  intro p _ ι
  exact squadron_supply ι

public theorem ocean : WingOcean := by
  exact wing_ocean

public theorem dyadic : TateOK 2 := by
  exact tateOK _

end OAI.NumberTheory.Langlands.BlochKato.TP.Funds

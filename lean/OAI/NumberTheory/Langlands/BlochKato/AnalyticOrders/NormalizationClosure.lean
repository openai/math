module

public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Final.PureClosure
import OAI.NumberTheory.Langlands.HeckeLFunctions.EnoughSpectra.EnoughSpectraClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationProof

/-!
# Supply analytic order formulas

-/

public section

open scoped OAI.NumberTheory.Langlands.Period.Canonical OAI.NumberTheory.Langlands.LocalWD.Canonical

namespace OAI.NumberTheory.Langlands.BlochKato

open FundamentalCurve GaloisReciprocity HeckeLFunctions

attribute [local instance]
  HaveTower.proved _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine backbone reciprocitySpine EnoughSpectra.proved

theorem AnalyticOrders.proved : AnalyticOrders := by
  obtain ⟨B,hB⟩ := HaveBase.valid
  obtain ⟨T,hT⟩ := HaveTower.valid B
  let := Final.pureAnalytic T
  exact AnalyticOrders.supply

end OAI.NumberTheory.Langlands.BlochKato

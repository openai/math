module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.TwistForm
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure

import OAI.NumberTheory.Langlands.BlochKato.Poly.Parity
import all OAI.NumberTheory.Langlands.BlochKato.Poly.Peel
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CentralClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.Base.Coherent

/-! # Parity (secondary output of common model argument) -/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open GlobalLanglandsGroup

open scoped Period.Canonical LocalWD.Canonical
open scoped ED.Standard
attribute [local instance]
  geoAPI AnalyticOrders.proved spine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine

/-- Parity in art:stationary. -/
public theorem parity_symmetric
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}
    (g : X.Geometric) (w : X.HasWeight ι (-1)) (s : Polarizable X (cycloPow F p 1) 1) :
    Even (X.ordL ι ∅) := by
  obtain ⟨B,_,T,_⟩ := Closure.existsTower
  have := T.centralMultiplicity
  exact all_even (simpleParity T.K T.harmonic) g w s

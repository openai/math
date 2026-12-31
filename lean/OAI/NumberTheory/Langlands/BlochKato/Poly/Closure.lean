module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Common
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure

import OAI.NumberTheory.Langlands.BlochKato.Poly.Proof
import OAI.NumberTheory.Langlands.BlochKato.Poly.Parity
import OAI.NumberTheory.Langlands.BlochKato.Poly.HClosure
import OAI.NumberTheory.Langlands.BlochKato.OrdersOfVanishing
import OAI.NumberTheory.Langlands.BlochKato.EquivariantFormula
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CentralClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.WD.WDEuler

/-!
# Common model theorem

Arithmetic part of art:common.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open GlobalLanglandsGroup
open scoped Period.Canonical LocalWD.Canonical
open scoped ED.Standard

attribute [local instance]
  geoAPI AnalyticOrders.proved
  spine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.reciprocitySpine

public theorem commonTheorem : CommonTheorem := by
  obtain ⟨B,_,T,_⟩ := Closure.existsTower
  have := T.centralMultiplicity
  have h : SimpleParity := simpleParity T.K T.harmonic
  refine @proveCommon _ _ _ _ ?_ central (fun g => (artinBasics g).admissible)
    (parity_of_simple h) hasseTheorem
  intro F _ _ p _ X g
  exact g.eventually_good.mono fun _ hv =>
    (g.wd_unramified hv).eulerRoots.trans (g.wd_roots_frob_inv hv)

end OAI.NumberTheory.Langlands.BlochKato.Poly

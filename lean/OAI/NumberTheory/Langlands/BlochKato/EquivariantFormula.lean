module

public import OAI.NumberTheory.Langlands.BlochKato.ArtinOrder
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.NumberTheory.Langlands.BlochKato.OrdersOfVanishing
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure
import OAI.NumberTheory.Langlands.Period.Canonical.DualityClosure

/-!
# Equivariant orders

Paper 9 bk:artin. As for scalar formulas,
also need the results stating well-definedness.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance] geoAPI AnalyticOrders.proved

public theorem artinBasics : ArtinBasics := by
  exact ArtinBasics.proof

public theorem upper_virtual : VirtualWith (· ≤ ·) := by
  exact upper_mixed.virtual

public theorem upper_genuine : GenuineWith (· ≤ ·) := by
  exact upper_central.genuine

public theorem artinOrder : ArtinOrder := by
  exact ArtinOrder.mk' (AllOrdersWith.virtual allOrders) (CentralWith.genuine central)

public theorem artinInteger : ArtinInteger := by
  exact ArtinInteger.of_virtual artinOrder.tower_virtual

end OAI.NumberTheory.Langlands.BlochKato

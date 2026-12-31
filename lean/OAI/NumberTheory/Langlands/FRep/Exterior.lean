module

public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Polynomial
import OAI.NumberTheory.Langlands.FRep.Det

/-!
# Exterior powers and determinant
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {F : Type} [Field F] [NumberField F] {v : FinPlace F}
  {k : Type} [Field k] {p : ℕ} [Fact p.Prime]

section
variable {X : FRep k (AbsGal K)}

lemma Unramified.exterior (h : X.Unramified) (n : ℕ) : (X.exterior n).Unramified :=
  h.tensorGenerated (.exterior .self n)

end

section
variable {X : FRep k (AbsGal F)}

lemma UnramifiedAt.exterior (h : X.UnramifiedAt v) (n : ℕ) : (X.exterior n).UnramifiedAt v :=
  h.tensorGenerated (.exterior .self n)

end

section
variable {X : FRep k (AbsGal F)}

lemma FinitelyRamified.exterior (h : X.FinitelyRamified) (n : ℕ) : (X.exterior n).FinitelyRamified :=
  h.tensorGenerated (.exterior .self n)

end

section
variable {X : FRep (QpBar p) (AbsGal F)}

lemma Good.exterior (h : X.Good v) (n : ℕ) : (X.exterior n).Good v :=
  h.tensorGenerated (.exterior .self n)

end

variable [PeriodRings]

section
variable [GeoLocalClosure K p] {X : FRep (QpBar p) (AbsGal K)}

lemma LocalGeometric.exterior (h : X.LocalGeometric) (n : ℕ) : (X.exterior n).LocalGeometric :=
  h.tensorGenerated (.exterior .self n)

lemma LocalGeometric.det (h : X.LocalGeometric) : (line X.det).LocalGeometric :=
  h.tensorGenerated (.det .self)

end

section
variable [GeoAPI] {X : FRep (QpBar p) (AbsGal F)}

lemma Geometric.exterior (h : X.Geometric) (n : ℕ) : (X.exterior n).Geometric :=
  h.tensorGenerated (.exterior .self n)

lemma Geometric.det (h : X.Geometric) : (line X.det).Geometric :=
  h.tensorGenerated (.det .self)

end

lemma LocalGeometric.localHT_det [GeoLocalAPI K p] {X : FRep (QpBar p) (AbsGal K)}
    (h : X.LocalGeometric) (τ : PEmbedding p K) :
    (line X.det).localHT τ = {(X.localHT τ).sum} := by
  rw [← X.exterior_dim.localHT, h.localHT_exterior, ← h.localHT_card τ,
      Multiset.powersetCard_self, Multiset.map_singleton]

omit [PeriodRings] in
lemma loc_exterior (X : FRep k (AbsGal F)) (n : ℕ) (v : FinPlace F) :
    (X.exterior n).loc v = (X.loc v).exterior n := rfl

variable [GeoAPI] {X : FRep (QpBar p) (AbsGal F)}

lemma Geometric.ht_exterior (h : X.Geometric) (n : ℕ) (τ : F →+* QpBar p) :
    (X.exterior n).ht τ = ((X.ht τ).powersetCard n).map Multiset.sum := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, ht_local, loc_exterior, (h.loc v).localHT_exterior]

lemma Geometric.ht_det (h : X.Geometric) (τ : F →+* QpBar p) :
    (line X.det).ht τ = {(X.ht τ).sum} := by
  rw [← X.exterior_dim.ht, h.ht_exterior, ← h.ht_card τ,
      Multiset.powersetCard_self, Multiset.map_singleton]

end OAI.NumberTheory.Langlands.FRep

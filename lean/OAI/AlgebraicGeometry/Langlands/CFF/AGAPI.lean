module

public import OAI.AlgebraicGeometry.Langlands.CFF.Valuation
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.DimensionDefs

/-! # Bridge to perfected quasi-projective schemes -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X : Space k}

structure PQPNetFacts (X : Space k) : Prop where
  uniq : ValuativeUniqueness (toPt X)
  proper : UniversallyClosed (toPt X) → ValuativeExistence (toPt X)
  rational (a : X (baseAlg k)) : dimCl (point a ⊥) = 0
  spreads (D : FunctionField k) : Spreads D X
  generic {K : Type} [Field K] [Algebra k K] (a : X (CommAlgCat.of k K)) :
    dimCl (point a ⊥) = 1 →
    ∃ (D : FunctionField k) (gen : X D.Gen) (f : D.Gen ⟶ CommAlgCat.of k K),
      X.map f gen = a

/-- Bridge to perfected quasi-projective schemes. -/
class PQPNetAPI : Prop where
  facts {k : Type} [Field k] [IsAlgClosed k] {X : Space k} :
    PerfectQP X → PQPNetFacts X

namespace PQPNetFacts

theorem net (h : PQPNetFacts X) (hp : UniversallyClosed (toPt X))
    (gen : X D.Gen) : ∃ x : Net D X, x.gen = gen :=
  (h.spreads _).net h.uniq (h.proper hp) _

variable {K : Type} [Field K] [Algebra k K]
local notation "K'" => CommAlgCat.of k K

theorem factor (h : PQPNetFacts X) (hp : UniversallyClosed (toPt X))
    (a : X K') (ha : dimCl (point a ⊥) = 1) :
    ∃ (D : FunctionField k) (x : Net D X) (f : D.Gen ⟶ K'), ¬ x.Const ∧
      X.map f x.gen = a := by
  obtain ⟨D',gen,f,rfl⟩ := h.generic a ha
  obtain ⟨x,rfl⟩ := h.net hp gen
  exact ⟨D',x,f, fun ⟨b,hb⟩ => by
    rw [← hb,← X.map_comp, fromBase_comp,point_map,
      Subsingleton.elim (primeMap _ _) ⊥, h.rational] at ha
    exact zero_ne_one ha, rfl⟩

variable {V : CommAlgCat.{0} k} [IsDomain V] [ValuationRing V] [Algebra V K]
  [IsScalarTower k V K] [IsFractionRing V K]
local notation "j" => toGeneric V K

theorem valued (h : PQPNetFacts X) (hp : UniversallyClosed (toPt X))
    (y : X V) (hy : dimCl (point (X.map j y) ⊥) = 1) :
    ∃ (D : FunctionField k) (x : Net D X) (f : D.Gen ⟶ K'), ¬ x.Const ∧
      X.map f x.gen = X.map j y ∧ (
        (∃ g : D.Gen ⟶ V, g ≫ j = f ∧ X.map g x.gen = y) ∨
        (∃ (w : D.Places) (g : D.Loc w ⟶ V), g ≫ j = D.locGen w ≫ f ∧
          IsLocalHom g.hom ∧ X.map g (x.loc w) = y)) := by
  obtain ⟨_,x,f,hn,e⟩ := h.factor hp _ hy
  exact ⟨_,x,f,hn,e,x.valued h.uniq f y e⟩

end PQPNetFacts

end OAI.AlgebraicGeometry.Langlands.CFF

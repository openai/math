module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Rep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HodgeTrace
public import OAI.NumberTheory.Langlands.FRep.HTTrace

/-!
# Hodge–Tate comparison for traces (interface)

Pullback by a finite-order automorphism.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open CategoryTheory

class GlobalHodge [Cohomology] [FiniteDimensionality] [HodgeTrace] [PeriodRings] : Prop where
  comparison {F : Type} [Field F] [NumberField F] (X : Var F)
    (l : ℕ) [Fact l.Prime] (i : ℕ) (g : End X.obj) (hg : IsOfFinOrder g)
    (τ : F →+* QpBar l) (a : ℤ) :
    (X.rep l i).htTrace τ (Var.repMap l i g) (-a) = τ (grTrace X i a g)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

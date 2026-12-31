module

public import OAI.NumberTheory.Langlands.LineExpr
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique

/-!
# Lifting from an arithmetic generated with named line forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {ι : Type} {C : Ac.{0}} {R S : Arith}

/-- Scaling of degree on rational expression cuts. -/
def LineExpr.Scales (F : AF C R.B) (G : AF C S.B)
    (h : F.cutPP.Hom G.cutPP) (l : ι → R.UnitForm) (l' : ι → S.UnitForm) (a : ℝ) : Prop :=
  ∀ ⦃X⦄ (e : LineExpr ι X) (p : (F.bundle X).Cut), (e.eval F l).d p ≠ ⊥ →
    (e.eval G l').d (h p) = ((a * ((e.eval F l).d p).toReal : ℝ) : EReal)

class LineLiftAPI : Prop where
  lift {ι : Type} {C : Ac.{0}} [Tensor C] {R S : Arith}
      (F : TFun C R.B) (G : TFun C S.B)
      (h : (R.wireOver F).Hom (S.wireOver G))
      (l : ι → R.UnitForm) (l' : ι → S.UnitForm) {a : ℝ} :
    F.ExprGenerates l →
    LineExpr.Scales F.toAF G.toAF h l l' a →
    (R.wireOver F).ten.Compat (S.wireOver G).ten h →
    ∃ m : BasedTMap F G, m.Realizes h ∧ (∀ i, m.unitForm (l i) = l' i) ∧ m.Affine a 0
  iso {ι : Type} {C : Ac.{0}} [Tensor C] {R S : Arith}
      {F : TFun C R.B} {G : TFun C S.B} (l : ι → R.UnitForm)
      (m n : BasedTMap F G) :
    F.ExprGenerates l →
    (∀ ⦃X⦄ (p : (F.bundle X).Cut), m.cut p = n.cut p) →
    (∀ i, m.unitForm (l i) = n.unitForm (l i)) →
    Nonempty (m.Iso n)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

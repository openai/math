module

public import OAI.NumberTheory.Langlands.TFun.TIso

/-!
# Projection formulas on additive functors

Similar to ActionA.ModFun for actions induced by tensor functors.
This structure uses explicit tensor equations and is indexed by
the underlying additive functor.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {A C D : Ac} [Tensor A] [Tensor C] [Tensor D]

structure Projection (i : TFun A C) (j : TFun A D) (F : AF C D) where
  move : ∀ X a, IsoA (F X ⊗ₒ j a) (F (X ⊗ₒ i a))
  natural : ∀ {X Y a b} (f : Mor X Y) (g : Mor a b),
    F.map f ⊗ₐ j.map g ≫ₐ (move Y b).hom = (move X a).hom ≫ₐ F.map (f ⊗ₐ i.map g)
  assoc : ∀ X a b,
    (move X a).hom ▷ₐ j b ≫ₐ (move (X ⊗ₒ i a) b).hom ≫ₐ
      F.map ((tAssoc _ _ _).hom ≫ₐ X ◁ₐ (i.mul a b).hom) =
    (tAssoc _ _ _).hom ≫ₐ F X ◁ₐ (j.mul a b).hom ≫ₐ (move X (a ⊗ₒ b)).hom
  unit : ∀ X,
    (move X (tUnit A)).hom ≫ₐ F.map (X ◁ₐ i.unit.inv ≫ₐ (tRUnit _).hom) =
      F X ◁ₐ j.unit.inv ≫ₐ (tRUnit _).hom

namespace Projection

variable {i : TFun A C} {j : TFun A D} {F G : AF C D}

def Compatible (P : Projection i j F) (R : Projection i j G) (t : AT F G) : Prop :=
  ∀ X a, t.app X ▷ₐ j a ≫ₐ (R.move X a).hom = (P.move X a).hom ≫ₐ t.app (X ⊗ₒ i a)

variable {B C' D' : Ac} [Tensor B] [Tensor C'] [Tensor D']
  {i' : TFun B C'} {j' : TFun B D'} {F' : AF C' D'}
  {H : TFun A B} {S : TFun C C'} {T : TFun D D'}

/-- Compatibility over comparisons on all three categories. -/
def CompatibleBase (P : Projection i j F) (P' : Projection i' j' F')
    (u : TI (i.seq S) (H.seq i')) (v : TI (j.seq T) (H.seq j'))
    (t : AT (F.seq T.toAF) (S.toAF.seq F')) : Prop :=
  ∀ X a,
    (T.mul (F X) (j a)).hom ≫ₐ T.map (P.move X a).hom ≫ₐ t.app _ ≫ₐ
      F'.map ((S.mul X (i a)).inv ≫ₐ S X ◁ₐ (u.app a).hom) =
    t.app X ⊗ₐ (v.app a).hom ≫ₐ (P'.move (S X) (H a)).hom

end Projection
end OAI.CategoryTheory.Langlands

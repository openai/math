module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Omission


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas

open FaceBig HomologicalComplex

variable {I M : Type} [LinearOrder I]
variable {C : Type*} [Category* C] [Abelian C]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

namespace Divide

variable (X : Sketch I M C) {R : Finset I ⥤ C} (i : R ⟶ X.V)

/-- Divided sketch. Retains the marking source. -/
@[instance_reducible]
def down : Sketch I M C where
  V := cokernel i
  base := X.base
  mark m z := X.mark m z ≫ (cokernel.π i).app _
  level m j k h := by
    simp only [Category.assoc, ← NatTrans.naturality]
    rw [← Category.assoc, X.level _ _ _ h, Category.assoc]

def quotient : X.Over (down X i) (𝟭 C) where
  v := cokernel.π i
  b := 𝟙 _
  square _ _ := (Category.id_comp _).symm

variable [Finite M] [HasProducts.{0} C] (s : Set I)

/-- Inclusion from the residue subcomplex. -/
def low : co s R ⟶ X.chain s :=
  (functor s).map i ≫ (X.marked s).incl

def high : X.chain s ⟶ (down X i).chain s :=
  (quotient X i).chain (Set.Subset.refl s)

lemma high_incl :
    (X.marked s).incl ≫ high X i s =
      (functor s).map (cokernel.π i) ≫ ((down X i).marked s).incl := by
  refine ((quotient X i).chain_incl (Set.Subset.refl s)).trans ?_
  erw [over_id (Set.Subset.refl s) (cokernel.π i), res_id, Category.id_comp]

lemma high_zero : ((high X i s).f 0 : X.pad ⟶ X.pad) = 𝟙 _ :=
  X.shrink_zero (Set.Subset.refl s)

lemma low_res {t : Set I} (l : t ⊆ s) :
    res R l ≫ low X i t = low X i s ≫ X.shrink l := by
  erw [low, low, Category.assoc, X.shrink_incl, res_naturality_assoc]

lemma high_res {t : Set I} (l : t ⊆ s) :
    X.shrink l ≫ high X i t = high X i s ≫ (down X i).shrink l :=
  (X.shrink_chain (quotient X i) l (Set.Subset.refl t)).trans
    (X.chain_shrink (quotient X i) (Set.Subset.refl s) l).symm

variable [AB4StarOfSize.{0} C] [Mono i]

lemma ses_mark : IsSES (low X i s) (high X i s) := by
  refine mark_kernel _ _ (ses s _ _ fun _ => (IsSES.cokernel i).app _)
    _ (high_incl X i s) ?_
  change IsIso ((high X i s).f 0 : X.pad ⟶ X.pad)
  rw [high_zero]
  exact inferInstanceAs (IsIso (𝟙 X.pad))

lemma ladder {t : Set I} (l : t ⊆ s) :
    (ses_mark X i s).les.ComplexLadder (ses_mark X i t).les
      (res R l) (X.shrink l) ((down X i).shrink l) :=
  (ses_mark X i s).ladder _ _ _ _ (low_res ..) (high_res ..)

/-- If a summand in the final cohomology from residues is detected
by a projection invisible from an enlargement, the summand stays
monic in marked cohomology. -/
theorem survives {A : Set I} (x : Cofaces (cokernel i) A)
    {J K : Finset I} (l : J ⊆ K) (h : ↑K ⊆ A)
    {L : C} (f : L ⟶ (FaceBig.co (J : Set I) R).homology (J.card : ℤ))
    (p : (FaceBig.co (J : Set I) R).homology (J.card : ℤ) ⟶ L)
    (split : f ≫ p = 𝟙 _)
    (kill : homologyMap (res R (Finset.coe_subset.mpr l)) J.card ≫ p = 0) :
    Mono (f ≫ homologyMap (low X i J) J.card) := by
  let a := Finset.coe_subset.mpr l
  let m := (J.card : ℤ) - 1
  have hm : m + 1 = J.card := by omega
  -- The degree m classes mapping by ∂ lift to K.
  have := (x.short (down X i) l h m (by omega)).2 (by omega)
  have key : (ses_mark X i J).les.δ' m _ hm ≫ p = 0 := by
    rw [← cancel_epi (homologyMap ((down X i).shrink a) m),
      (ladder X i K a).comm₃'_assoc, kill, comp_zero, comp_zero]
  refine Preadditive.mono_of_cancel_zero _ fun y z => ?_
  have e : (y ≫ f) ≫ p = 0 :=
    ((ses_mark X i J).les.exact₁' m _ hm).comp_eq_zero (by rwa [Category.assoc]) key
  rwa [Category.assoc, split, Category.comp_id] at e

end Divide

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer

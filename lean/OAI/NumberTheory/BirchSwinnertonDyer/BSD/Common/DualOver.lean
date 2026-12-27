module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver

/-!
# Dual of a geometric homomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {K L M : Type} [Field K] [Field L] [Field M]
variable {A B C D : AV K}

namespace AV

variable {i : K →+* L}

/-- Relative dual of a geometric homomorphism. -/
def dualOver (f : A.toGS.bc i ⟶ B.toGS.bc i) : B.dual.toGS.bc i ⟶ A.dual.toGS.bc i :=
  (B.dualBC i).hom ≫ dualHom (A := A.bc i) (B := B.bc i) f ≫ (A.dualBC i).inv

lemma dualOver_isAdjoint (f : A.toGS.bc i ⟶ B.toGS.bc i) :
    (A.poincare.bc i).IsAdjoint (B.poincare.bc i) f (dualOver f) :=
  ((A.dualBC_inv_isAdjoint i).trans (dualHom_isAdjoint (A := A.bc i) (B := B.bc i) f)).trans
    (B.dualBC_isAdjoint i)

lemma dualOver_eq (f : A.toGS.bc i ⟶ B.toGS.bc i)
    {g : B.dual.toGS.bc i ⟶ A.dual.toGS.bc i}
    (h : (A.poincare.bc i).IsAdjoint (B.poincare.bc i) f g) : dualOver f = g :=
  Biext.Universal.unique (A.poincare_isDuality.bc i).1 (C := B.bc i) (D := B.dual.bc i)
    (dualOver_isAdjoint f) h

@[simp] lemma dualOver_id (A : AV K) :
    dualOver (𝟙 (A.toGS.bc i)) = 𝟙 _ :=
  dualOver_eq _ (.refl _)

@[simp] lemma dualOver_comp (f : A.toGS.bc i ⟶ B.toGS.bc i)
    (g : B.toGS.bc i ⟶ C.toGS.bc i) :
    dualOver (f ≫ g) = dualOver g ≫ dualOver f :=
  dualOver_eq _ ((dualOver_isAdjoint f).trans (dualOver_isAdjoint g))

@[simp] lemma dualOver_bc (f : A.Hom B) (i : K →+* L) :
    dualOver (f.bc i) = (dualHom f).bc i :=
  dualOver_eq _ ((dualHom_isAdjoint f).bc i)

@[simp] lemma dualOver_baseChange [Algebra K L] (f : A.Hom B) :
    dualOver (f.baseChange L) = (dualHom f).baseChange L :=
  dualOver_bc f _

@[simp] lemma dualOver_zero :
    dualOver (0 : A.toGS.bc i ⟶ B.toGS.bc i) = 0 := by simp [dualOver]

@[simp] lemma dualOver_add (f g : A.toGS.bc i ⟶ B.toGS.bc i) :
    dualOver (f+g) = dualOver f + dualOver g := by
  unfold dualOver
  rw [dualHom_add, Preadditive.add_comp, Preadditive.comp_add]

@[simp] lemma dualOver_neg (f : A.toGS.bc i ⟶ B.toGS.bc i) :
    dualOver (-f) = -dualOver f := by
  unfold dualOver
  rw [dualHom_neg, Preadditive.neg_comp, Preadditive.comp_neg]

@[simp] lemma dualOver_sub (f g : A.toGS.bc i ⟶ B.toGS.bc i) :
    dualOver (f-g) = dualOver f - dualOver g := by
  unfold dualOver
  rw [dualHom_sub, Preadditive.sub_comp, Preadditive.comp_sub]

@[simp] lemma dualOver_sum {ι : Type*} (s : Finset ι) (f : ι → (A.toGS.bc i ⟶ B.toGS.bc i)) :
    dualOver (∑ j ∈ s, f j) = ∑ j ∈ s, dualOver (f j) := by
  unfold dualOver
  rw [dualHom_sum, Preadditive.sum_comp, Preadditive.comp_sum]

@[simp] lemma dualOver_bcMap (f : A.toGS.bc i ⟶ B.toGS.bc i) (j : L →+* M)
    {k : K →+* M} (h : j.comp i = k) :
    dualOver (f.bcMap j h) = (dualOver f).bcMap j h := by
  subst k
  exact dualOver_eq _ ((dualOver_isAdjoint f).bc j)

variable [Algebra K L] [Algebra K M]

@[simp] lemma dualOver_mapOver (f : A.HomOver B.toGS L) (j : L →ₐ[K] M) :
    dualOver (f.mapOver j) = (dualOver f).mapOver j := dualOver_bcMap _ _ _

@[simp] lemma dualOver_gal (f : A.HomOver B.toGS L) (σ : L ≃ₐ[K] L) :
    dualOver (f.gal σ) = (dualOver f).gal σ := dualOver_bcMap _ _ _

end AV

open AV

namespace Biext

lemma isAdjoint_iff_dualOver (P : Biext A.toGS B.toGS) (Q : Biext C.toGS D.toGS)
    {i : K →+* L} (u : A.toGS.bc i ⟶ C.toGS.bc i) (v : D.toGS.bc i ⟶ B.toGS.bc i) :
    (P.bc i).IsAdjoint (Q.bc i) u v ↔ v ≫ P.linear.bc i = Q.linear.bc i ≫ dualOver u := by
  rw [isAdjoint_iff_linear (A := A.bc i) (B := B.bc i) (C := C.bc i) (D := D.bc i), linear_bc, linear_bc,
    dualOver, Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv, Category.assoc, Category.assoc]

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

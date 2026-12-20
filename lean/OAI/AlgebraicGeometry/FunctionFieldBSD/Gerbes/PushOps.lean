module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Push
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sum

/-!
# Push: projection and direct sums
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

open Function
open scoped Kronecker

namespace Matrix.IsRes

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
  {i j k l : Type*} [Fintype j] {F : Matrix i j S}

lemma one_kronecker (h : F.IsRes f) (k : Type*) [Fintype k] [DecidableEq k] :
    ((1 : Matrix k k S) ⊗ₖ F).IsRes f := by
  have e (v) (a : k) (b : i) :
      (((1 : Matrix k k S) ⊗ₖ F) *ᵥ (f ∘ v)) (a,b) =
        (F *ᵥ (f ∘ (fun z ↦ v (a,z)))) b := by
    simp [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  unfold IsRes
  convert (Equiv.curry k i S).symm.bijective.comp
    ((Bijective.piMap (fun _ ↦ h.bijective)).comp (Equiv.curry k j R).bijective) using 1
  exact funext fun v ↦ funext fun z ↦ e v z.1 z.2

lemma submatrix [Fintype l] (h : F.IsRes f) (u : k ≃ i) (v : l ≃ j) :
    (F.submatrix u v).IsRes f := by
  unfold IsRes
  simp_rw [submatrix_mulVec_equiv]
  exact (u.symm.arrowCongr (.refl S)).bijective.comp
    (h.bijective.comp (v.arrowCongr (.refl R)).bijective)

lemma kronecker_one (h : F.IsRes f) (k : Type*) [Fintype k] [DecidableEq k] :
    (F ⊗ₖ (1 : Matrix k k S)).IsRes f := by
  convert (h.one_kronecker k).submatrix (Equiv.prodComm i k) (Equiv.prodComm j k) using 1
  exact Matrix.ext fun _ _ ↦ mul_comm _ _

lemma fromBlocks [Fintype l] {G : Matrix k l S} (h : F.IsRes f) (g : G.IsRes f) :
    (Matrix.fromBlocks F 0 0 G).IsRes f := by
  unfold IsRes
  simp only [fromBlocks_mulVec,zero_mulVec,zero_add,add_zero]
  exact (Equiv.sumArrowEquivProdArrow i k S).symm.bijective.comp
    ((h.bijective.prodMap g.bijective).comp (Equiv.sumArrowEquivProdArrow j l R).bijective)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ι → Type} [∀ a, Fintype (n a)]
  {H : ∀ a, Matrix (m a) (n a) S}

lemma blockDiagonal' (h : ∀ a, (H a).IsRes f) : (blockDiagonal' H).IsRes f := by
  unfold IsRes
  convert (Equiv.piCurry (fun a (_ : m a) ↦ S)).symm.bijective.comp
    ((Bijective.piMap (fun a ↦ (h a).bijective)).comp
      (Equiv.piCurry (fun a (_ : n a) ↦ R)).bijective) using 1
  funext s ⟨a,x⟩
  exact blockDiagonal'_mulVec_apply ..

end Matrix.IsRes

namespace AlgebraicGeometry.Scheme.TB
open Matrix

variable {X Y Z : Scheme.{0}}
  {i j k l D : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [Fintype D]
  {f : X ⟶ Y} {A : X.TB i} {B : Y.TB j} {F : Matrix i j X.R0}
  {b : D → X.R0}

namespace IsPush

lemma tensor_left (h : B.IsPush f A F) (C : Y.TB k) :
    (C.tensor B).IsPush f ((C.pull f).tensor A) (1 ⊗ₖ F) :=
  ⟨by rw [pull_tensor]; exact (hom_id _).tensor h.hom, h.res.one_kronecker k⟩

lemma tensor_right (h : B.IsPush f A F) (C : Y.TB k) :
    (B.tensor C).IsPush f (A.tensor (C.pull f)) (F ⊗ₖ 1) :=
  ⟨by rw [pull_tensor]; exact h.hom.tensor (hom_id _), h.res.kronecker_one k⟩

lemma sum (h : B.IsPush f A F) {A' : X.TB k} {B' : Y.TB l} {G} (h' : B'.IsPush f A' G) :
    (B.sum B').IsPush f (A.sum A') (fromBlocks F 0 0 G) := by
  refine ⟨?_,h.res.fromBlocks h'.res⟩
  rw [pull_sum,hom_fromBlocks]
  exact ⟨h.hom,hom_zero ..,hom_zero ..,h'.hom⟩

lemma reindex (h : B.IsPush f A F) (e : j ≃ k) :
    (B.reindex e).IsPush f A (F.submatrix id e.symm) := by
  refine ⟨?_,h.res.submatrix (.refl _) e.symm⟩
  rw [pull_reindex,hom_reindex_left]
  simpa [Matrix.submatrix_submatrix] using h.hom

lemma dsum {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ι → Type}
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [∀ a, Fintype (n a)] [∀ a, DecidableEq (n a)]
    {U : ∀ a, X.TB (m a)} {V : ∀ a, Y.TB (n a)} {G : ∀ a, Matrix (m a) (n a) X.R0}
    (h : ∀ a, (V a).IsPush f (U a) (G a)) :
    (TB.dsum V).IsPush f (TB.dsum U) (blockDiagonal' G) := by
  refine ⟨?_,Matrix.IsRes.blockDiagonal' (fun a ↦ (h a).res)⟩
  rw [pull_dsum,hom_dsum]
  exact fun a ↦ (h a).hom

end IsPush

variable [IsFinite f] [EtIntegralBC.{0}] [EtIntegralBC.{1}] [DecidableEq D]

lemma push_tensor_right (A : X.TB i) (hb : f.r0.Based b) (C : Y.TB k) :
    (A.tensor (C.pull f)).push f b =
      ((A.push f b).tensor C).reindex (Equiv.prodAssoc ..) := by
  apply (isPush _ hb).unique
  convert ((A.isPush hb).tensor_right C).reindex (Equiv.prodAssoc ..) using 1
  ext ⟨a,x⟩ ⟨d,r,y⟩
  by_cases h : x = y <;> simp [pushMat,h]

lemma Isomorphic.push {A' : X.TB k} (h : A.Isomorphic A') (hb : f.r0.Based b) :
    (A.push f b).Isomorphic (A'.push f b) :=
  (A.isPush hb).isomorphic_of_isomorphic (A'.isPush hb) h

end AlgebraicGeometry.Scheme.TB

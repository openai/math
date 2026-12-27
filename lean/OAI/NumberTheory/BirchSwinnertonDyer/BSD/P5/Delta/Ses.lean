module
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.FamilySplit

/-!
# Finite bunches of kernels and the cellular complex

Exactness and passage to cohomology. In the situation of
opening more primes, the new kernels only contribute in degree 2,
and there is no H¹ on the closed side; thus all connecting
homomorphisms are zero.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Preadditive _root_.HomologicalComplex HomologicalComplex SharedCat

variable {ι : Type} [Fintype ι] {C : Type*} [Category* C] [Abelian C]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
section
variable {X : ι → C} {Y Z : C} {f : ∀ i, X i ⟶ Y} {g : Y ⟶ Z}

private lemma FamilySplit.ses (h : FamilySplit f g) : IsSES (biproduct.desc f) g := by
  classical
  obtain ⟨r,s,t⟩ := h.laws
  have w : biproduct.desc f ≫ g = 0 := by
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc_assoc,t.zero,comp_zero]
  refine (ShortComplex.Splitting.shortExact (S := ShortComplex.mk _ _ w)
    ⟨biproduct.lift r,s,?_,t.sect,?_⟩).ses
  · dsimp only
    apply biproduct.hom_ext'
    intro i
    rw [biproduct.ι_desc_assoc,Category.comp_id]
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc,biproduct.lift_π,biproduct.ι_π]
    split
    · subst j; exact t.self i
    · exact t.other ‹_›
  · dsimp only
    rw [biproduct.lift_desc]
    exact t.total

public lemma ses_map_iff {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    [F.Additive] :
    IsSES (F.map (biproduct.desc f)) (F.map g) ↔
    IsSES (biproduct.desc (fun i => F.map (f i))) (F.map g) := by
  have e : (F.mapBiproduct X).inv ≫ F.map (biproduct.desc f) =
      biproduct.desc (fun i => F.map (f i)) := by
    apply biproduct.hom_ext'
    intro i
    rw [Functor.mapBiproduct_inv]
    erw [biproduct.ι_desc_assoc,
      ← F.map_comp,biproduct.ι_desc,biproduct.ι_desc]
  rw [← e]
  exact ⟨fun h => h.of_iso (F.mapBiproduct X) (.refl _) (.refl _)
      (by erw [Iso.hom_inv_id_assoc]; simp) (by simp),
    fun h => h.of_iso (F.mapBiproduct X).symm (.refl _) (.refl _)
      (by rw [Iso.refl_hom,Category.comp_id]; rfl) (by simp)⟩

public lemma rebaseSes (h : IsSES (biproduct.desc f) g)
    {X' : ι → C} {Y' Z' : C} {f' : ∀ i, X' i ⟶ Y'} {g' : Y' ⟶ Z'}
    (a : ∀ i, X i ≅ X' i) (b : Y ≅ Y') (c : Z ≅ Z')
    (hf : ∀ i, (a i).hom ≫ f' i = f i ≫ b.hom)
    (hg : b.hom ≫ g' = g ≫ c.hom) :
    IsSES (biproduct.desc f') g' := by
  refine h.of_iso (biproduct.mapIso a) b c ?_ hg
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.mapIso_hom,biproduct.ι_map_assoc,biproduct.ι_desc,hf,
    biproduct.ι_desc_assoc]

private lemma zero_sum (h : ∀ i, IsZero (X i)) : IsZero (⨁ X) :=
  (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext' _ _ (fun i => (h i).eq_of_src ..))

end

section
variable {X : ι → CochainComplex C ℤ} {Y Z : CochainComplex C ℤ}
    {f : ∀ i, X i ⟶ Y} {g : Y ⟶ Z}

public lemma readSes (h : IsSES (biproduct.desc f) g)
    (localZero : ∀ i j, j ≠ 2 → IsZero ((X i).homology j))
    (closedZero : IsZero (Z.homology 1)) (n) :
    IsSES (biproduct.desc (fun i => homologyMap (f i) n)) (homologyMap g n) := by
  have null (i j : ℤ) (a : i + 1 = j) : h.δ' i j a = 0 := by
    by_cases e : j = 2
    · obtain rfl : i = 1 := by omega
      exact closedZero.eq_of_src ..
    · exact ((zero_sum (fun k => localZero k j e)).of_iso
        ((homologyFunctor C (.up ℤ) j).mapBiproduct X)).eq_of_tgt ..
  exact (ses_map_iff (homologyFunctor C (.up ℤ) n)).mp
    ⟨h.exact₂ n,(h.exact₁' (n-1) n (by omega)).mono_iff.mpr (null ..),
      (h.exact₃ n).epi_iff.mpr (null ..)⟩

private lemma cochainSes
    (h : ∀ n, FamilySplit (fun i => (f i).f n) (g.f n)) :
    IsSES (biproduct.desc f) g :=
  .of_f (fun n => (ses_map_iff (eval C (.up ℤ) n)).mpr (h n).ses)

end

variable {J : Type*} [Preorder J] (c : Cell J) [c.HasCochain C]
variable {X : ι → J ⥤ C} {Y Z : J ⥤ C} {f : ∀ i, X i ⟶ Y} {g : Y ⟶ Z}

public lemma cellSes (h : ∀ j, FamilySplit (fun i => (f i).app j) (g.app j)) :
    IsSES (biproduct.desc (fun i => c.cochainMap (f i))) (c.cochainMap g) := by
  apply cochainSes
  intro n
  choose r s k using fun j => (h j).laws
  refine FamilyLaws.split
    (r := fun i => c.lift (X i) n (fun j _ => c.π Y n j ≫ r j i))
    (s := c.lift Y n (fun j _ => c.π Z n j ≫ s j))
    ⟨fun i => ?_,fun i => ?_,fun e => ?_,?_,?_⟩ <;> refine c.π_ext _ (fun j hj => ?_)
  · rw [Category.assoc,c.cochainMap_π,c.cochainMap_π_assoc,(k j).zero,comp_zero,zero_comp]
  · rw [Category.assoc,c.lift_π _ _ j hj,c.cochainMap_π_assoc,(k j).self,
      Category.comp_id,Category.id_comp]
  · rw [Category.assoc,c.lift_π _ _ j hj,c.cochainMap_π_assoc,(k j).other e,comp_zero,zero_comp]
  · rw [Category.assoc,c.cochainMap_π,c.lift_π_assoc _ _ j hj,Category.assoc,
      (k j).sect,Category.comp_id,Category.id_comp]
  · simp only [add_comp,sum_comp,Category.assoc,c.cochainMap_π,c.cochainMap_π_assoc,
      c.lift_π_assoc _ _ j hj,c.lift_π _ _ j hj]
    rw [← comp_sum,← comp_add,(k j).total,Category.comp_id,Category.id_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

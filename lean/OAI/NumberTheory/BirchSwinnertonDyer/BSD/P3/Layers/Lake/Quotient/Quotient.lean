module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.InvertLoop
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open _root_.CochainComplex CochainComplex mappingFiber
open scoped ZeroObject

namespace Lake.Quotient

variable {D : Type*} [Category* D] [Abelian D]
  {X Y V : CochainComplex D ℤ} (f : X ⟶ Y) (i : V ⟶ loop Y)

abbrev src : V⟦(1:ℤ)⟧ ⟶ Y := i⟦(1:ℤ)⟧' ≫ unLoop Y

abbrev q : Y ⟶ cokernel (src i) := cokernel.π _

lemma loc_ses [Mono i] : IsSES i (loopMap (q i)) := by
  rw [← isSES_map_iff (CategoryTheory.shiftFunctor _ (1:ℤ))]
  apply (IsSES.cokernel (src i)).of_iso (Iso.refl _) (asIso (unLoop Y)).symm
    (asIso (unLoop _)).symm
  · simp [src]
  · simp only [Iso.symm_hom, asIso_inv]
    rw [← cancel_mono (unLoop _), Category.assoc, Category.assoc,
      unLoop_natural, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]

abbrev lift : mappingFiber f ⟶ mappingFiber (f ≫ q i) :=
  map _ _ (𝟙 _) _ (Category.id_comp _)

variable (k : V ⟶ mappingFiber f) (hk : k = i ≫ ι f)

abbrev sel (k : V ⟶ mappingFiber f) := (mappingFiber k)⟦(1:ℤ)⟧

include hk in
lemma ses_lift [Mono i] : IsSES k (lift f i) := by
  subst k
  apply IsSES.nine_mid (IsSES.id_zero V) (ses f) (ses (f ≫ q i)) (loc_ses i)
    (IsSES.zero_id X)
  · rw [Category.assoc, lift, ← loopMap_ι, ← Category.assoc, (loc_ses i).zero, zero_comp]
  · exact Category.id_comp _
  · rw [zero_comp, Category.assoc, (ses f).zero, comp_zero]
  · exact (loopMap_ι ..).symm
  · exact (map_π ..).symm

variable {f k}

/-- The quasi-isomorphism to the fiber over the quotient. -/
def cmp [Mono i] : sel f k ⟶ mappingFiber (f ≫ q i) :=
  (cokernelMap _ _ (ses_lift _ _ _ hk).zero)⟦(1:ℤ)⟧' ≫ unLoop _

instance [Mono i] : QuasiIso (cmp i hk) := by
  have := quasiIso_cokernelMap _ _ (ses_lift _ _ _ hk)
  unfold cmp
  infer_instance

variable (z : k ≫ π f = 0)

include hk in
lemma zero : k ≫ π f = 0 := by
  rw [hk, Category.assoc, (ses f).zero, comp_zero]

/-- Projection to the global complex. -/
def see : sel f k ⟶ X :=
  (cokernelMap _ _ z)⟦(1:ℤ)⟧' ≫ unLoop _

@[reassoc]
lemma natural {X' Y' V' : CochainComplex D ℤ} {f' : X' ⟶ Y'}
    {k' : V' ⟶ mappingFiber f'} (z' : k' ≫ π f' = 0)
    (a : V ⟶ V') (b : mappingFiber f ⟶ mappingFiber f') (c : X ⟶ X')
    (h : a ≫ k' = k ≫ b) (g : b ≫ π f' = π f ≫ c) :
    (map k k' a b h)⟦(1:ℤ)⟧' ≫ see z' = see z ≫ c := by
  rw [see, see, ← Category.assoc, ← Functor.map_comp,
    cokernelMap_natural _ _ z _ _ _ _ _ _ _ g, Functor.map_comp,
    Category.assoc, unLoop_natural, Category.assoc]

variable [Mono i]

lemma see_eq : see z = cmp i hk ≫ π _ := by
  rw [cmp, see, Category.assoc, ← unLoop_natural, ← Category.assoc,
    ← Functor.map_comp]
  simp only [cokernelMap, loopMap, ← map_comp, lift, map_π, Category.comp_id]

lemma loc_vanish (e : Epi (homologyMap i 1)) (m : Mono (homologyMap i 2)) :
    IsZero ((cokernel (src i)).homology 0) := by
  rw [(asIso (loopH _ 0 1 rfl)).isZero_iff, ((loc_ses i).exact₃' 1 2 rfl).isZero_iff]
  exact ⟨((loc_ses i).exact₂ _).epi_iff.mp e, ((loc_ses i).exact₁' _ _ _).mono_iff.mp m⟩

include hk in
lemma mono (e : Epi (homologyMap i 1)) (m : Mono (homologyMap i 2)) :
    Mono (homologyMap (see z) 1) := by
  rw [see_eq i hk, homologyMap_comp]
  have := (exact₁' (f ≫ q i) 0 1 rfl).mono_iff.mpr ((loc_vanish i e m).eq_of_src _ _)
  infer_instance

include hk in
lemma exact : ExactPair (homologyMap (see z) 1)
    ((homologyMap f 1 ≫ loopH Y 1 2 rfl) ≫ homologyMap (loopMap (q i)) 2) := by
  rw [see_eq i hk, homologyMap_comp, exactPair_epi_comp_iff,
    Category.assoc, ← loopH_natural, ← Category.assoc, exactPair_comp_mono_iff,
    ← homologyMap_comp]
  exact exact₂ _ _

lemma cover (hv : IsZero (V.homology 3)) :
    Epi (homologyMap (loopMap (q i)) 2) :=
  ((loc_ses i).exact₃' 2 3 rfl).epi_iff.mpr (hv.eq_of_tgt _ _)

end Lake.Quotient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

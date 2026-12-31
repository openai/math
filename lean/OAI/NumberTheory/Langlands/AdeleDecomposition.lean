module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.RestrictedProduct.Split

/-!
# Finite and archimedean parts
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

variable (K)

/-- The finite adeles. -/
abbrev FiniteAdele := Πʳ v : FinPlace K, [v.Comp, v.toPlace.ring]

/-- The archimedean adeles. -/
abbrev ArchAdele := ∀ v : InfinitePlace K, v.Comp

/-- The finite ideles. -/
abbrev FiniteIdele := (FiniteAdele K)ˣ

/-- The archimedean ideles. -/
abbrev ArchIdele := ∀ v : InfinitePlace K, v.Compˣ

namespace FiniteAdele

instance : Fact (∀ v : FinPlace K, IsOpen (v.toPlace.ring : Set v.Comp)) :=
  ⟨fun v => v.toPlace.isOpen_ring⟩

instance : WeaklyLocallyCompactSpace (FiniteAdele K) :=
  RestrictedProduct.weaklyLocallyCompactSpace_of_cofinite
    (fun v => v.toPlace.isOpen_ring)
    (Place.eventually_iff_finite.mp Place.eventually_isCompact_ring)

/-- Diagonal. -/
@[expose] def diag : K →+* FiniteAdele K where
  toFun x := ⟨fun v => algebraMap K v.Comp x,
    Place.eventually_iff_finite.mp (Place.eventually_algebraMap_mem_ring x)⟩
  map_zero' := DFunLike.ext _ _ fun v => map_zero (algebraMap K v.Comp)
  map_one' := DFunLike.ext _ _ fun v => map_one (algebraMap K v.Comp)
  map_add' x y := DFunLike.ext _ _ fun v => map_add (algebraMap K v.Comp) x y
  map_mul' x y := DFunLike.ext _ _ fun v => map_mul (algebraMap K v.Comp) x y

instance : Algebra K (FiniteAdele K) := (diag K).toAlgebra

@[simp] theorem algebraMap_apply (x : K) (v : FinPlace K) :
    algebraMap K (FiniteAdele K) x v = algebraMap K v.Comp x := by rfl

end FiniteAdele

namespace Adele

/-- Split into finite and archimedean parts. -/
def parts : Adele K ≃A[K] FiniteAdele K × ArchAdele K where
  __ := (RestrictedProduct.splitSum Place.equivSum.symm Place.isOpen_ring).trans
    ((Homeomorph.refl _).prodCongr RestrictedProduct.finiteHomeo)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Finite part. -/
def finPart : Adele K →A[K] FiniteAdele K :=
  (ContinuousAlgHom.fst _ _ _).comp (parts K).toContinuousAlgHom

/-- Archimedean part. -/
def archPart : Adele K →A[K] ArchAdele K :=
  (ContinuousAlgHom.snd _ _ _).comp (parts K).toContinuousAlgHom

@[simp] theorem finPart_apply (x : Adele K) (v : FinPlace K) :
    finPart K x v = x v.toPlace := by rfl

@[simp] theorem archPart_apply (x : Adele K) (v : InfinitePlace K) :
    archPart K x v = x v.toPlace := by rfl

@[simp] theorem parts_fst (x : Adele K) : (parts K x).1 = finPart K x := by rfl

@[simp] theorem parts_snd (x : Adele K) : (parts K x).2 = archPart K x := by rfl

@[simp] theorem finPart_parts_symm (x : FiniteAdele K × ArchAdele K) :
    finPart K ((parts K).symm x) = x.1 :=
  congrArg Prod.fst ((parts K).apply_symm_apply x)

@[simp] theorem archPart_parts_symm (x : FiniteAdele K × ArchAdele K) :
    archPart K ((parts K).symm x) = x.2 :=
  congrArg Prod.snd ((parts K).apply_symm_apply x)

@[simp] theorem parts_symm_finite (x : FiniteAdele K × ArchAdele K) (v : FinPlace K) :
    (parts K).symm x v.toPlace = x.1 v := by
  rw [← finPart_apply, finPart_parts_symm]

@[simp] theorem parts_symm_infinite (x : FiniteAdele K × ArchAdele K) (v : InfinitePlace K) :
    (parts K).symm x v.toPlace = x.2 v := by
  rw [← archPart_apply, archPart_parts_symm]

theorem isOpenQuotientMap_finPart : IsOpenQuotientMap (finPart K) :=
  isOpenQuotientMap_fst.comp (parts K).toHomeomorph.isOpenQuotientMap

theorem isOpenQuotientMap_archPart : IsOpenQuotientMap (archPart K) :=
  isOpenQuotientMap_snd.comp (parts K).toHomeomorph.isOpenQuotientMap

end Adele

/-- Finite ideles as a restricted product. -/
def FiniteIdele.equiv : FiniteIdele K ≃ₜ* Πʳ v : FinPlace K, [v.Compˣ, v.toPlace.ringUnits] :=
  RestrictedProduct.unitsHomeo (fun v => v.toPlace.isOpen_ring)

@[simp] theorem FiniteIdele.equiv_apply (x : FiniteIdele K) (v : FinPlace K) :
    FiniteIdele.equiv K x v = x v := by rfl

@[simp] theorem FiniteIdele.equiv_symm_apply (x : _) (v : FinPlace K) :
    (FiniteIdele.equiv K).symm x v = x v := by rfl

namespace Idele

/-- Split into finite and archimedean parts. -/
def parts : Idele K ≃ₜ* FiniteIdele K × ArchIdele K where
  __ := ((equiv K).toHomeomorph.trans
    (RestrictedProduct.splitSum Place.equivSum.symm Place.isOpen_ringUnits)).trans
      ((FiniteIdele.equiv K).symm.toHomeomorph.prodCongr RestrictedProduct.finiteHomeo)
  map_mul' _ _ := rfl

/-- Finite part. -/
def finPart : Idele K →ₜ* FiniteIdele K :=
  (ContinuousMonoidHom.fst (FiniteIdele K) (ArchIdele K)).comp (parts K)

/-- Archimedean part. -/
def archPart : Idele K →ₜ* ArchIdele K :=
  (ContinuousMonoidHom.snd (FiniteIdele K) (ArchIdele K)).comp (parts K)

@[simp] theorem finPart_apply (x : Idele K) (v : FinPlace K) :
    finPart K x v = x v.toPlace := by rfl

@[simp] theorem archPart_apply (x : Idele K) (v : InfinitePlace K) :
    archPart K x v = x v.toPlace := by rfl

@[simp] theorem parts_fst (x : Idele K) : (parts K x).1 = finPart K x := by rfl

@[simp] theorem parts_snd (x : Idele K) : (parts K x).2 = archPart K x := by rfl

@[simp] theorem finPart_parts_symm (x : FiniteIdele K × ArchIdele K) :
    finPart K ((parts K).symm x) = x.1 :=
  congrArg Prod.fst ((parts K).apply_symm_apply x)

@[simp] theorem archPart_parts_symm (x : FiniteIdele K × ArchIdele K) :
    archPart K ((parts K).symm x) = x.2 :=
  congrArg Prod.snd ((parts K).apply_symm_apply x)

@[simp] theorem parts_symm_finite (x : FiniteIdele K × ArchIdele K) (v : FinPlace K) :
    (parts K).symm x v.toPlace = x.1 v := by
  rw [← finPart_apply, finPart_parts_symm]

@[simp] theorem parts_symm_infinite (x : FiniteIdele K × ArchIdele K) (v : InfinitePlace K) :
    (parts K).symm x v.toPlace = x.2 v := by
  rw [← archPart_apply, archPart_parts_symm]

theorem isOpenQuotientMap_finPart : IsOpenQuotientMap (finPart K) :=
  isOpenQuotientMap_fst.comp (parts K).toHomeomorph.isOpenQuotientMap

theorem isOpenQuotientMap_archPart : IsOpenQuotientMap (archPart K) :=
  isOpenQuotientMap_snd.comp (parts K).toHomeomorph.isOpenQuotientMap

/-- Extend finite ideles trivially at infinity. -/
def ofFinite : FiniteIdele K →ₜ* Idele K where
  toFun x := (parts K).symm (x, 1)
  map_one' := map_one (parts K).symm
  map_mul' x y := by simp [← map_mul]
  continuous_toFun := (parts K).symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- Extend archimedean ideles trivially at finite places. -/
def ofArch : ArchIdele K →ₜ* Idele K where
  toFun x := (parts K).symm (1, x)
  map_one' := map_one (parts K).symm
  map_mul' x y := by simp [← map_mul]
  continuous_toFun := (parts K).symm.continuous.comp (continuous_const.prodMk continuous_id)

@[simp] theorem parts_ofFinite (x : FiniteIdele K) : parts K (ofFinite K x) = (x, 1) :=
  (parts K).apply_symm_apply _

@[simp] theorem parts_ofArch (x : ArchIdele K) : parts K (ofArch K x) = (1, x) :=
  (parts K).apply_symm_apply _

@[simp] theorem finPart_ofFinite (x : FiniteIdele K) : finPart K (ofFinite K x) = x :=
  congrArg Prod.fst (parts_ofFinite K x)

@[simp] theorem archPart_ofFinite (x : FiniteIdele K) : archPart K (ofFinite K x) = 1 :=
  congrArg Prod.snd (parts_ofFinite K x)

@[simp] theorem finPart_ofArch (x : ArchIdele K) : finPart K (ofArch K x) = 1 :=
  congrArg Prod.fst (parts_ofArch K x)

@[simp] theorem archPart_ofArch (x : ArchIdele K) : archPart K (ofArch K x) = x :=
  congrArg Prod.snd (parts_ofArch K x)

@[simp] theorem ofFinite_finite (x : FiniteIdele K) (v : FinPlace K) :
    ofFinite K x v.toPlace = x v := parts_symm_finite ..

@[simp] theorem ofFinite_infinite (x : FiniteIdele K) (v : InfinitePlace K) :
    ofFinite K x v.toPlace = 1 := parts_symm_infinite ..

@[simp] theorem ofArch_finite (x : ArchIdele K) (v : FinPlace K) :
    ofArch K x v.toPlace = 1 := parts_symm_finite ..

@[simp] theorem ofArch_infinite (x : ArchIdele K) (v : InfinitePlace K) :
    ofArch K x v.toPlace = x v := parts_symm_infinite ..

theorem parts_symm_apply (x : FiniteIdele K × ArchIdele K) :
    (parts K).symm x = ofFinite K x.1 * ofArch K x.2 := by
  apply (parts K).injective
  simp

theorem ofFinite_mul_ofArch (x : Idele K) :
    ofFinite K (finPart K x) * ofArch K (archPart K x) = x :=
  (parts_symm_apply K (parts K x)).symm.trans ((parts K).symm_apply_apply x)

end Idele

end OAI.NumberTheory.Langlands

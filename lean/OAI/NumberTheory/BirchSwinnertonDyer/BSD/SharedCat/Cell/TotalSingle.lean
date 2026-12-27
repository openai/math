module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# Cellular total, single complexes and shifts

* `Cell.totalShift`: shift in the diagram vs shift of total.
* `Cell.totalSingle₀`: total of objects in degree zero is cellular cochains.
* `Cell.totalSingle`: variant in any degree, with corresponding shift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

open HomologicalComplex Preadditive

variable {I : Type*} [Preorder I] (c : Cell I)
  {C : Type*} [Category* C] [Preadditive C] [HasLimitsOfShape (Discrete I) C]

/-- Objectwise shift. -/
abbrev shifted (X : ChDiagram I C) (k : ℤ) : ChDiagram I C where
  obj i := (X.obj i)⟦k⟧
  map f := (X.map f)⟦k⟧'
  map_id i := (X ⋙ CategoryTheory.shiftFunctor _ k).map_id i
  map_comp f g := (X ⋙ CategoryTheory.shiftFunctor _ k).map_comp f g

abbrev shiftedMap {X Y : ChDiagram I C} (a : X ⟶ Y) (k : ℤ) :
    shifted X k ⟶ shifted Y k where
  app i := (a.app i)⟦k⟧'
  naturality _ _ f := (Functor.whiskerRight a (CategoryTheory.shiftFunctor _ k)).naturality f

namespace TotalShift
variable (X : ChDiagram I C) (k : ℤ)

def s (i : I) : ℤ := ((c.deg i * k).negOnePow : ℤ)

lemma s_sq (i) : s c k i * s c k i = 1 := by
  rw [s, ← Units.val_mul, Int.units_mul_self, Units.val_one]

lemma s_step {i j} (h : c.inc i j ≠ 0) :
    s c k j * (k.negOnePow : ℤ) = s c k i := by
  rw [s, ← c.step h, add_mul, one_mul, Int.negOnePow_add,
    ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one, s]

abbrev proj (n q) (i) : (c.total (shifted X k)).X n ⟶ (X.obj i).X (q+k) :=
  c.totalπ (shifted X k) n q i

def term (n) : (c.total X).X (n+k) ⟶ (c.total (shifted X k)).X n :=
  c.totalLift _ n fun q i _ => s c k i • c.totalπ X (n+k) (q+k) i

lemma term_π (n q i) :
    term c X k n ≫ proj c X k n q i = s c k i • c.totalπ X (n+k) (q+k) i := by
  by_cases h : n - c.deg i = q
  · unfold term
    exact totalLift_totalπ _ _ _ _ _ h
  erw [proj, totalπ_zero _ _ h, totalπ_zero _ _ (by omega), comp_zero, smul_zero]

def termInv (n) : (c.total (shifted X k)).X n ⟶ (c.total X).X (n+k) :=
  c.totalLift X (n+k) fun r i _ => s c k i •
    (proj c X k n (r-k) i ≫ eqToHom (congrArg _ (sub_add_cancel r k)))

lemma termInv_π (n q i) (h : n+k - c.deg i = q+k) :
    termInv c X k n ≫ c.totalπ X (n+k) (q+k) i = s c k i • proj c X k n q i := by
  rw [termInv, totalLift_totalπ _ _ _ _ _ h]
  congr 1
  suffices ∀ r (e : r+k=q+k) (er : r=q),
      proj c X k n r i ≫ eqToHom (congrArg _ e) = proj c X k n q i from
    this _ (by omega) (by omega)
  rintro r e rfl
  exact Category.comp_id _

def iso (n) : (c.total X).X (n+k) ≅ (c.total (shifted X k)).X n where
  hom := term c X k n
  inv := termInv c X k n
  hom_inv_id := by
    apply totalπ_ext; intro r i hi
    obtain ⟨q,rfl⟩ : ∃ q, q+k=r := ⟨_,sub_add_cancel r k⟩
    rw [Category.assoc, Category.id_comp, termInv_π _ _ _ _ _ _ hi, comp_zsmul,
      term_π, ← mul_smul, s_sq, one_smul]
  inv_hom_id := by
    apply totalπ_ext; intro q i hi
    rw [Category.assoc, Category.id_comp]
    change _ ≫ _ ≫ proj c X k n q i = proj c X k n q i
    rw [term_π, comp_zsmul, termInv_π _ _ _ _ _ _ (by omega), ← mul_smul, s_sq, one_smul]

lemma d_totalπ_aux (n m p q i) (hn : n+1=m) (hp : p+1=q) :
    (c.total X).d n m ≫ c.totalπ X m q i =
    c.δRow X q (c.totalπ X n q) i +
      ((c.deg i).negOnePow : ℤ) • (c.totalπ X n p i ≫ (X.obj i).d p q) := by
  subst m
  obtain rfl : p=q-1 := by omega
  exact c.d_totalπ ..

lemma d_proj (n q i) :
    (c.total (shifted X k)).d n (n+1) ≫ proj c X k (n+1) q i =
    c.δRow X (q+k) (proj c X k n q) i +
    ((c.deg i).negOnePow : ℤ) • (proj c X k n (q-1) i ≫
      ((k.negOnePow : ℤ) • (X.obj i).d (q-1+k) (q+k))) :=
  c.d_totalπ (shifted X k) n q i

lemma comm (n) :
    term c X k n ≫ (c.total (shifted X k)).d n (n+1) =
    ((k.negOnePow : ℤ) • (c.total X).d (n+k) (n+1+k)) ≫ term c X k (n+1) := by
  apply totalπ_ext; intro q i _
  change _ ≫ proj c X k (n+1) q i = _ ≫ proj c X k (n+1) q i
  rw [Category.assoc, Category.assoc, d_proj, term_π,
    comp_zsmul _ _ (s c k i), zsmul_comp,
    d_totalπ_aux _ _ _ _ (q-1+k) _ _ (by omega) (by omega),
    ← mul_smul, smul_add, comp_add]
  congr 1
  · rw [comp_δRow]
    unfold δRow
    erw [← δ_zsmul]
    apply δ_congr; intro j hj
    rw [term_π, s_step c k hj]
  · rw [comp_zsmul, ← Category.assoc, term_π, zsmul_comp, comp_zsmul,
      ← mul_smul (s c k i), smul_comm]

lemma naturality {X Y : ChDiagram I C} (a : X ⟶ Y) (n) :
    (c.totalMap a).f (n+k) ≫ term c Y k n =
    term c X k n ≫ (c.totalMap (shiftedMap a k)).f n := by
  apply totalπ_ext; intro q i _
  rw [Category.assoc, Category.assoc, totalMap_totalπ, ← Category.assoc (term ..)]
  erw [term_π c Y k n q i, term_π c X k n q i, comp_zsmul, totalMap_totalπ, zsmul_comp]
  rfl

end TotalShift

def totalShift (X : ChDiagram I C) (k : ℤ) :
    (c.total X)⟦k⟧ ≅ c.total (shifted X k) :=
  HomologicalComplex.Hom.isoOfComponents (TotalShift.iso c X k) (by
    rintro n _ rfl; exact TotalShift.comm c X k n)

@[reassoc] lemma totalShift_totalπ (X : ChDiagram I C) (k n q i) :
    (c.totalShift X k).hom.f n ≫ c.totalπ (shifted X k) n q i =
    ((c.deg i * k).negOnePow : ℤ) • c.totalπ X (n+k) (q+k) i :=
  TotalShift.term_π ..

@[reassoc] lemma totalShift_naturality {X Y : ChDiagram I C} (a : X ⟶ Y) (k) :
    (c.totalMap a)⟦k⟧' ≫ (c.totalShift Y k).hom =
    (c.totalShift X k).hom ≫ c.totalMap (shiftedMap a k) := by
  ext n; exact TotalShift.naturality c k a n

variable [c.HasCochain C] [HasZeroObject C]

namespace TotalSingle
open ComplexShape

variable (X : I ⥤ C)

abbrev single₀ : ChDiagram I C := X ⋙ single C _ 0

def proj (n i) : (c.total (single₀ X)).X n ⟶ X.obj i :=
  c.totalπ _ n 0 i ≫ (singleObjXSelf (up ℤ) 0 (X.obj i)).hom

omit [c.HasCochain C] in
lemma d_proj (n i) :
    (c.total (single₀ X)).d n (n+1) ≫ proj c X (n+1) i =
    c.δ X (proj c X n) i := by
  have : ((single₀ X).obj i).d (0-1) 0 = 0 := single_obj_d ..
  rw [proj, ← Category.assoc, d_totalπ, Δ, this, comp_zero, smul_zero, add_zero]
  exact c.δ_naturality _
    (Functor.whiskerLeft X (singleCompEvalIsoSelf C (up ℤ) 0).hom) i

def term (n) : (c.total (single₀ X)).X n ⟶ (c.cochain X).X n :=
  c.lift X n fun i _ => proj c X n i

lemma term_π (n i) :
    term c X n ≫ c.π X n i = proj c X n i := by
  by_cases h : c.deg i = n
  · rw [term, lift_π _ _ _ _ h]
  rw [π_zero _ _ h, proj, totalπ_zero _ _ (by omega), comp_zero, zero_comp]

def termInv (n) : (c.cochain X).X n ⟶ (c.total (single₀ X)).X n :=
  c.totalLift _ n fun q i _ =>
    if h : q = 0 then h.symm ▸
      (c.π X n i ≫ (singleObjXSelf (up ℤ) 0 (X.obj i)).inv)
    else 0

lemma termInv_proj (n i) :
    termInv c X n ≫ proj c X n i = c.π X n i := by
  by_cases h : c.deg i = n
  · rw [proj, ← Category.assoc, termInv, totalLift_totalπ _ _ _ _ _ (by omega),
      _root_.dite_eq_left rfl]
    exact (Category.assoc ..).trans (by rw [Iso.inv_hom_id, Category.comp_id])
  rw [π_zero _ _ h, proj, totalπ_zero _ _ (by omega), zero_comp, comp_zero]

instance (n) : IsIso (term c X n) :=
  ⟨termInv c X n, by
    apply totalπ_ext; intro q i _
    by_cases h : q = 0
    · rw [h]
      rw [Category.id_comp]
      have : (term c X n ≫ termInv c X n) ≫ proj c X n i =
          proj c X n i := by rw [Category.assoc, termInv_proj, term_π]
      rw [proj, ← Category.assoc] at this
      exact (cancel_mono _).mp this
    · exact (show IsZero (((single₀ X).obj i).X q) from isZero_single_obj_X _ _ _ _ h).eq_of_tgt ..,
   by
    apply π_ext; intro i _
    rw [Category.assoc, Category.id_comp, term_π, termInv_proj]⟩

end TotalSingle

def totalSingle₀ (X : I ⥤ C) : c.total (X ⋙ single C _ 0) ≅ c.cochain X :=
  HomologicalComplex.Hom.isoOfComponents (fun n => asIso (TotalSingle.term c X n)) (by
    rintro n _ rfl
    apply π_ext; intro i _
    simp only [asIso_hom]
    rw [Category.assoc, Category.assoc, d_π, comp_δ, TotalSingle.term_π, TotalSingle.d_proj]
    simp only [TotalSingle.term_π])

@[reassoc] lemma totalSingle₀_π (X : I ⥤ C) (n i) :
    (c.totalSingle₀ X).hom.f n ≫ c.π X n i =
    c.totalπ _ n 0 i ≫ (singleObjXSelf _ _ (X.obj i)).hom :=
  TotalSingle.term_π c X n i

@[reassoc] lemma totalSingle₀_naturality {X Y : I ⥤ C} (a : X ⟶ Y) :
    c.totalMap (Functor.whiskerRight a (single C _ 0)) ≫ (c.totalSingle₀ Y).hom =
    (c.totalSingle₀ X).hom ≫ c.cochainMap a := by
  ext n
  apply π_ext; intro i _
  rw [comp_f, comp_f, Category.assoc, Category.assoc, cochainMap_π, totalSingle₀_π,
    totalSingle₀_π_assoc, totalMap_totalπ_assoc]
  exact congrArg (_ ≫ ·) ((singleCompEvalIsoSelf C (ComplexShape.up ℤ) 0).hom.naturality (a.app i))

open Functor

omit [c.HasCochain C] [HasZeroObject C] in
def totalShiftNat (k : ℤ) :
    c.totalFunctor (C := C) ⋙ shiftFunctor _ k ≅
    (whiskeringRight I _ _).obj (shiftFunctor _ k) ⋙ c.totalFunctor :=
  NatIso.ofComponents (fun X => c.totalShift X k)
    (fun a => c.totalShift_naturality a k)

def totalSingle₀Nat :
    (whiskeringRight I _ _).obj (single C _ 0) ⋙ c.totalFunctor ≅ c.cochainFunctor :=
  NatIso.ofComponents (fun X => c.totalSingle₀ X) (fun a => c.totalSingle₀_naturality a)

def totalSingleNat (k : ℤ) :
    (whiskeringRight I _ _).obj (single C _ k) ⋙ c.totalFunctor ≅
    c.cochainFunctor ⋙ shiftFunctor _ (-k) :=
  let e : single C _ k ≅ single C _ 0 ⋙ shiftFunctor (CochainComplex C ℤ) (-k) :=
    ((CochainComplex.singleFunctors C).shiftIso (-k) k 0 (by omega)).symm
  isoWhiskerRight ((whiskeringRight I _ _).mapIso e) c.totalFunctor ≪≫
    isoWhiskerLeft ((whiskeringRight I _ _).obj (single C _ 0))
      (c.totalShiftNat (-k)).symm ≪≫
    isoWhiskerRight c.totalSingle₀Nat (shiftFunctor (CochainComplex C ℤ) (-k))

def totalSingle (X : I ⥤ C) (k : ℤ) :
    c.total (X ⋙ single C _ k) ≅ (c.cochain X)⟦-k⟧ :=
  (c.totalSingleNat k).app X

@[reassoc] lemma totalSingle_naturality {X Y : I ⥤ C} (a : X ⟶ Y) (k : ℤ) :
    c.totalMap (Functor.whiskerRight a (single C _ k)) ≫ (c.totalSingle Y k).hom =
    (c.totalSingle X k).hom ≫ (c.cochainMap a)⟦-k⟧' :=
  (c.totalSingleNat k).hom.naturality a

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

import OAI.CategoryTheory.DG.ActiveImage
import OAI.CategoryTheory.DG.AlgebraLocalization
import OAI.CategoryTheory.DG.ModuleLocalization

/-!
We compose localizations by taking unions of denominators and construct localizations of tensor
products.
-/

/-! Localizing at a union of two sets. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false
open Limits

variable {A B C : DG.DGCat} {S T : Denominators A}

theorem invertsClasses_union (f : A ⟶ B) :
    InvertsClasses (S ∪ T) f ↔ InvertsClasses S f ∧ InvertsClasses T f :=
  ⟨fun h => ⟨fun _ hs => h _ (.inl hs), fun _ ht => h _ (.inr ht)⟩,
    fun h _ e => Or.elim e (h.1 _) (h.2 _)⟩

variable [Relative DG.DGCat] [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
variable [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]

theorem invertsDerived_union (d : DerivedHom A B) :
    InvertsDerived (S ∪ T) d ↔ InvertsDerived S d ∧ InvertsDerived T d := by
  obtain ⟨r, rfl⟩ := (dgCat_stable B).roof d
  simp_rw [RightRoof.inverts_iff, invertsClasses_union]

theorem Localizes.union_iff {f : A ⟶ B} (hf : Localizes S (ho f))
    (e : DerivedHom B C) :
    Localizes (S ∪ T) (ho f ≫ e) ↔ Localizes (T.image f) e := by
  have inv {Z} (g : DerivedHom B Z) :
      InvertsDerived (S ∪ T) (ho f ≫ g) ↔ InvertsDerived (T.image f) g := by
    rw [invertsDerived_union, and_iff_right (hf.inverts.post g), invertsDerived_comp]
  constructor
  · intro h
    exact {
      inverts := (inv _).mp h.inverts
      epi := by have := h.epi; exact epi_of_epi (ho f) e
      lifts := fun hg => by
        obtain ⟨k, hk⟩ := h.lifts ((inv _).mpr hg)
        exact ⟨k, hf.hom_ext ((assoc ..).symm.trans hk)⟩
    }
  · intro h
    exact {
      inverts := (inv _).mpr h.inverts
      epi := by have := hf.epi; have := h.epi; infer_instance
      lifts := fun hg => by
        obtain ⟨k, rfl⟩ := hf.lifts ((invertsDerived_union _).mp hg).1
        obtain ⟨l, rfl⟩ := h.lifts ((inv _).mp hg)
        exact ⟨l, assoc ..⟩
    }

end

end OAI.CategoryTheory.DG

/-! Tensoring localization maps. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits _root_.OAI.CategoryTheory.DG.DGCat
set_option backward.isDefEq.respectTransparency false

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

namespace Localizes

variable {A B C D : DG.DGCat} {S : Denominators A} {T : Denominators C}
    {f : A ⟶ B} {g : C ⟶ D} {I : Type*} {x : I → C.Obj}

omit [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization] in
private theorem fills_id (C : DG.DGCat) : SplitGenerates (𝟙 C) :=
  ((DGCat.weakEq_morita _).mp (WeakEq.id C)).2

theorem whiskerRight (hf : Localizes S (ho f)) (gen : C.bundled.Generates x) :
    Localizes (⋃ i, S.image (rightPt A (x i))) (ho (f ▷ C)) := by
  refine .of_family (fun _ => hf) (fun i => BeckChevalley.rightPt f (x i)) ?_ ?_
  · refine Morita.BundledCategory.generates_iff.mpr ?_
    rintro ⟨a, c⟩
    refine (gen.builtFrom c).map (quasiFunctor (leftPt a C)) ?_
    rintro _ ⟨i, rfl⟩
    exact .of ⟨⟨i, a⟩, rfl⟩
  · rw [← tensorHom_id]
    exact hf.fills.tensor (fills_id C)

theorem whiskerLeft (hf : Localizes S (ho f)) (gen : C.bundled.Generates x) :
    Localizes (⋃ i, S.image (leftPt (x i) A)) (ho (C ◁ f)) := by
  refine .of_family (fun _ => hf) (fun i => BeckChevalley.leftPt (x i) f) ?_ ?_
  · refine Morita.BundledCategory.generates_iff.mpr ?_
    rintro ⟨c, a⟩
    refine (gen.builtFrom c).map (quasiFunctor (rightPt C a)) ?_
    rintro _ ⟨i, rfl⟩
    exact .of ⟨⟨i, a⟩, rfl⟩
  · rw [← id_tensorHom]
    exact (fills_id C).tensor hf.fills

theorem tensor_family {J : Type*} {y : J → A.Obj}
    (hf : Localizes S (ho f)) (hg : Localizes T (ho g))
    (gx : C.bundled.Generates x) (gy : A.bundled.Generates y) :
    Localizes ((⋃ i, S.image (rightPt A (x i))) ∪ (⋃ j, T.image (leftPt (y j) C)))
      (ho (f ⊗ₘ g)) := by
  rw [tensorHom_def, ho_comp, (hf.whiskerRight gx).union_iff]
  have e : Denominators.image (f ▷ C) (⋃ j, T.image (leftPt (y j) C)) =
      (⋃ j, T.image (leftPt (f.obj (y j)) C)) := by
    rw [Denominators.image, Set.image_iUnion]
    congr; funext j
    rw [← tensorHom_id]
    change ((T.image (leftPt (y j) C)).image (f ⊗ₘ 𝟙 C)) = _
    rw [← Denominators.image_comp, leftPt_tensor, id_comp]
  rw [e]
  exact hg.whiskerLeft (gy.transOp (quasiFunctor f) hf.fills)

theorem tensor_ho
    (hf : Localizes S (ho f)) (hg : Localizes T (ho g)) :
    Localizes (S.tensor T) (ho (f ⊗ₘ g)) :=
  hf.tensor_family hg (x := fun c => c) (y := fun a => a) (fills_id C) (fills_id A)

end Localizes

theorem pureLoc_morita : TensorLocalizations where
  tensor := Localizes.tensor_ho

end

end OAI.CategoryTheory.DG

/-! Tensor product for algebra localizations. We use the binary isomorphism of the single-object
inclusion. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

open Limits
set_option backward.isDefEq.respectTransparency false

variable {A B C D : Morita.DGAlgebra} {S : AlgebraDenominators A} {T : AlgebraDenominators B}

/-- Pure denominators on algebras. -/
def AlgebraDenominators.pair (S : AlgebraDenominators A) (T : AlgebraDenominators B) :
    AlgebraDenominators (A ⊗ B) :=
  (S.tensor T).image (Morita.DGAlgebra.binary A B).hom

variable [HasCofFactorization DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat] [CofCategory DG.DGCat]
  [LeftProper DG.DGCat] [HasDGLocalization]

private theorem pair_ho (f : A ⟶ C) (g : B ⟶ D)
    (hf : LocalizesAlg S (ho f)) (hg : LocalizesAlg T (ho g)) :
    LocalizesAlg (S.pair T) (ho (f ⊗ₘ g)) := by
  have := (WeakEq.iso (Morita.DGAlgebra.binary A B).hom).isIso
  have := (WeakEq.iso (Morita.DGAlgebra.binary C D).hom).isIso
  rw [localizesAlg_ho] at hf hg ⊢
  rw [AlgebraDenominators.pair, ← localizes_comp_of_iso, ← ho_comp]
  exact (ho_comp (Morita.DGAlgebra.asCategory.map f ⊗ₘ Morita.DGAlgebra.asCategory.map g)
    (Morita.DGAlgebra.binary C D).hom).symm ▸ (hf.tensor_ho hg).post (ho (Morita.DGAlgebra.binary C D).hom)

theorem LocalizesAlg.tensor {d : DerivedHom A C} {e : DerivedHom B D}
    (hd : LocalizesAlg S d) (he : LocalizesAlg T e) :
    LocalizesAlg (S.pair T) (DerivedHom.tensor d e) := by
  obtain ⟨_, f, hf⟩ := S.exists_localizes
  obtain ⟨_, g, hg⟩ := T.exists_localizes

  obtain ⟨u, rfl⟩ := (hf.lifts hd.inverts).exists
  obtain ⟨v, rfl⟩ := (hg.lifts he.inverts).exists
  have := hf.isIso_of_fac hd rfl
  have := hg.isIso_of_fac he rfl
  have := DerivedHom.tensor_isIso u v
  rw [DerivedHom.tensor_comp, DerivedHom.tensor_ho]
  exact (pair_ho f g hf hg).post _

end

end OAI.CategoryTheory.DG

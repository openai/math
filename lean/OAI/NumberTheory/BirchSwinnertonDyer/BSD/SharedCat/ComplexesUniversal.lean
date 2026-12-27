module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Amplitude
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y A B : C}

namespace Probe

variable (d : X ⟶ A)

open Preadditive

def obj (Y : C) : AddCommGrpCat := .of ((X ⟶ Y) ⧸ (leftComp Y d).range)

def π' {Y : C} : (X ⟶ Y) →+ obj d Y :=
  QuotientAddGroup.mk' (leftComp Y d).range

lemma surj (x : obj d Y) : ∃ f, π' d f = x := QuotientAddGroup.mk'_surjective _ x

def map (f : Y ⟶ B) : obj d Y ⟶ obj d B :=
  AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (rightComp X f) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a ≫ f,(Category.assoc ..).symm⟩))

lemma map_π' (f : Y ⟶ B) (a) : map d f (π' d a) = π' d (a ≫ f) := rfl

/-- The additive tester attached to d. -/
def tester : C ⥤ AddCommGrpCat where
  obj := obj d
  map := map d
  map_id Y := by
    ext x
    obtain ⟨a,rfl⟩ := surj d x
    simp [map_π']
  map_comp f g := by
    ext x
    obtain ⟨a,rfl⟩ := surj d x
    simp [map_π']

instance : (tester d).Additive where
  map_add {Y B} f g := by
    change map d (f+g) = map d f + map d g
    ext x
    obtain ⟨a,rfl⟩ := surj d x
    simp [map_π',comp_add]

/-- Class of a morphism. -/
def π {Y : C} : (X ⟶ Y) →+ (tester d).obj Y := π' d

lemma surjective : Function.Surjective (π d (Y := Y)) := surj d

lemma zero_iff (a : X ⟶ Y) : π d a = 0 ↔ ∃ b, d ≫ b = a :=
  QuotientAddGroup.eq_zero_iff a

lemma map_π (f : Y ⟶ B) (a) : (tester d).map f (π d a) = π d (a ≫ f) := rfl

lemma map_id_z : (tester d).map d (π d (𝟙 X)) = 0 := by
  rw [map_π,Category.id_comp,zero_iff]
  exact ⟨𝟙 _,Category.comp_id _⟩

lemma weakNull (f : X ⟶ Y) (e : B ⟶ Y)
    (h : ∃ y, (tester d).map e y = (tester d).map f (π d (𝟙 X))) :
    WeakNull f d e := by
  obtain ⟨y,h⟩ := h
  obtain ⟨a,rfl⟩ := surjective d y
  rw [map_π,map_π,Category.id_comp] at h
  obtain ⟨b,hb⟩ := (zero_iff d (f - a ≫ e)).mp (by rw [map_sub,h,sub_self])
  exact ⟨a,b,by rw [hb,add_sub_cancel]⟩

end Probe

lemma weakNull_iff_test (f : X ⟶ Y) (d : X ⟶ A) (e : B ⟶ Y) :
    WeakNull f d e ↔
      ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] (x : F.obj X), F.map d x = 0 →
        ∃ y, F.map e y = F.map f x := by
  constructor
  · rintro ⟨a,b,rfl⟩ F _ x hx
    exact ⟨F.map a x, by simp [hx]⟩
  · intro h
    exact Probe.weakNull _ _ _ (h _ _ (Probe.map_id_z d))

lemma absExact_iff_test (S : ShortComplex C) :
    AbsExact S.f S.g ↔
      ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], (S.map F).Exact := by
  have h (F : C ⥤ AddCommGrpCat.{v}) [F.Additive] :
      (S.map F).Exact ↔ ∀ x, F.map S.g x = 0 → ∃ y, F.map S.f y = x :=
    ShortComplex.ab_exact_iff _
  simp only [h]
  have e : AbsExact S.f S.g ↔ WeakNull (𝟙 _) S.g S.f :=
    ⟨fun h => h.weak,fun h => ⟨S.zero,h⟩⟩
  rw [e,weakNull_iff_test]
  simp

lemma isSplitMono_iff_test (f : X ⟶ Y) :
    IsSplitMono f ↔ ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Mono (F.map f) := by
  constructor
  · intro _ F _; infer_instance
  intro h
  apply (AbsExact.left_zero_iff (X := X)).mp
  let S := ShortComplex.mk (0 : X ⟶ X) f zero_comp
  exact (absExact_iff_test S).mpr fun F _ =>
    ((S.map F).exact_iff_mono (F.map_zero _ _)).mpr (h F)

lemma isSplitEpi_iff_test (f : X ⟶ Y) :
    IsSplitEpi f ↔ ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Epi (F.map f) := by
  constructor
  · intro _ F _; infer_instance
  intro h
  apply (AbsExact.right_zero_iff (Z := Y)).mp
  let S := ShortComplex.mk f (0 : Y ⟶ Y) comp_zero
  exact (absExact_iff_test S).mpr fun F _ =>
    ((S.map F).exact_iff_epi (F.map_zero _ _)).mpr (h F)

lemma exists_of_homologyMap_zero_ab {K L : CochainComplex AddCommGrpCat.{v} ℤ}
    (f : K ⟶ L) (n) (h : homologyMap f n = 0)
    (x : K.X n) (hx : K.d n (n+1) x = 0) :
    ∃ y, L.d (n-1) n y = f.f n x := by
  obtain ⟨z,rfl⟩ : ∃ z, K.iCycles n z = x := by
    let S := ShortComplex.mk _ _ (K.iCycles_d n (n+1))
    exact S.ab_exact_iff.mp (S.exact_of_f_is_kernel (K.cyclesIsKernel n (n+1) (by simp))) x hx
  let S := ShortComplex.mk _ _ (L.d_pOpcycles (n-1) n)
  refine S.ab_exact_iff.mp (S.exact_of_g_is_cokernel
    (L.opcyclesIsCokernel (n-1) n (by simp))) _ ?_
  exact ConcreteCategory.congr_hom ((homologyMap_zero_iff n f).mp h) z

variable {K L : CochainComplex C ℤ}

lemma weakNullAt_iff_test (f : K ⟶ L) (n : ℤ) :
    WeakNullAt f n ↔
      ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive],
        homologyMap ((F.mapHomologicalComplex _).map f) n = 0 := by
  refine ⟨fun h F _ => (h.map F).homologyMap_eq_zero, fun h => ?_⟩
  exact (weakNull_iff_test ..).mpr fun F _ x hx =>
    exists_of_homologyMap_zero_ab _ _ (h F) x hx

lemma absoluteExactAt_iff_test (K : CochainComplex C ℤ) (n : ℤ) :
    AbsoluteExactAt K n ↔
      ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive],
        ((F.mapHomologicalComplex _).obj K).ExactAt n := by
  rw [← WeakNullAt.id_iff,weakNullAt_iff_test]
  refine forall_congr' fun F => forall_congr' fun _ => ?_
  rw [(F.mapHomologicalComplex _).map_id K,homologyMap_id,exactAt_iff_isZero_homology,IsZero.iff_id_eq_zero]

lemma contractible_iff_test (K : CochainComplex C ℤ) :
    Nonempty (Homotopy (𝟙 K) 0) ↔
      ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], ((F.mapHomologicalComplex _).obj K).Acyclic := by
  rw [contractible_iff_absoluteExactAt]
  simp only [absoluteExactAt_iff_test]
  exact ⟨fun h F _ n => h n F, fun h n F _ => h F n⟩

variable [IsIdempotentComplete C]

lemma amplitude_iff_test (K : CochainComplex C ℤ) (s : Set ℤ) :
    Amplitude K s ↔
      ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive],
        ∀ n ∉ s, ((F.mapHomologicalComplex _).obj K).ExactAt n := by
  rw [amplitude_iff]
  simp only [absoluteExactAt_iff_test]
  exact ⟨fun h F _ n hn => h n hn F, fun h n hn F _ => h F n hn⟩

lemma amplitude_Ici_iff_test (K : CochainComplex C ℤ) (a : ℤ) :
    Amplitude K (Set.Ici a) ↔ ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive],
      CochainComplex.IsGE ((F.mapHomologicalComplex _).obj K) a := by
  simp only [amplitude_iff_test,Set.mem_Ici,not_le,CochainComplex.isGE_iff]

lemma amplitude_Iic_iff_test (K : CochainComplex C ℤ) (a : ℤ) :
    Amplitude K (Set.Iic a) ↔ ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive],
      CochainComplex.IsLE ((F.mapHomologicalComplex _).obj K) a := by
  simp only [amplitude_iff_test,Set.mem_Iic,not_le,CochainComplex.isLE_iff]

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer

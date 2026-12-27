module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraDefs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Opposite
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Rank ultralimits: fractions
-/

@[expose] public section

noncomputable section

universe w v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.Functor.SubobjectSurjective
open _root_.CategoryTheory _root_.CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {X : C}

lemma op [PreservesFiniteColimits F] (h : F.SubobjectSurjective) :
    F.op.SubobjectSurjective := by
  intro Y T
  obtain ⟨S, hS⟩ := h _ T.unopp
  refine ⟨S.opp, ?_⟩
  rw [← Subobject.opp_fmap_of_rightExact, hS]
  exact T.opp_unopp

variable {J : Sort*} [Finite J] {Y : J → C}

/-- Finite family, common denominator on the source. -/
lemma exists_roof_family [PreservesFiniteLimits F] (h : F.SubobjectSurjective)
    (f : ∀ j, F.obj X ⟶ F.obj (Y j)) :
    ∃ (Z : C) (s : Z ⟶ X) (g : ∀ j, Z ⟶ Y j), IsIso (F.map s) ∧
      ∀ j, F.map s ≫ f j = F.map (g j) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  suffices ∀ t : Finset (Fin n), ∃ (Z : C) (s : Z ⟶ X), IsIso (F.map s) ∧
      ∀ j, e j ∈ t → ∃ g, F.map s ≫ f j = F.map g by
    obtain ⟨Z, s, hs, hf⟩ := this Finset.univ
    choose g hg using fun j => hf j (Finset.mem_univ _)
    exact ⟨Z, s, g, hs, hg⟩
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨X, 𝟙 _, inferInstance, by simp⟩
  | insert i t _ ih =>
    obtain ⟨j, rfl⟩ := e.surjective i
    obtain ⟨Z, s, hs, hf⟩ := ih
    obtain ⟨Z', s', g, hs', hg⟩ := h.exists_roof (F.map s ≫ f j)
    refine ⟨Z', s' ≫ s, ?_⟩
    rw [F.map_comp]
    refine ⟨inferInstance, fun k hk => ?_⟩
    rw [Category.assoc]
    rcases Finset.mem_insert.mp hk with eq | hk
    · obtain rfl := e.injective eq
      exact ⟨g, hg⟩
    · obtain ⟨g', hg'⟩ := hf k hk
      exact ⟨s' ≫ g', by rw [hg', F.map_comp]⟩

/-- Finite family, common denominator on the target. -/
lemma exists_coroof_family [PreservesFiniteColimits F] (h : F.SubobjectSurjective)
    (f : ∀ j, F.obj (Y j) ⟶ F.obj X) :
    ∃ (Z : C) (s : X ⟶ Z) (g : ∀ j, Y j ⟶ Z), IsIso (F.map s) ∧
      ∀ j, f j ≫ F.map s = F.map (g j) := by
  have := preservesFiniteLimits_op F
  obtain ⟨Z, s, g, hs, hg⟩ := h.op.exists_roof_family fun j => (f j).op
  exact ⟨Z.unop, s.unop, fun j => (g j).unop,
    inferInstanceAs (IsIso (F.op.map s).unop), fun j => Quiver.Hom.op_inj (hg j)⟩

end CategoryTheory.Functor.SubobjectSurjective

namespace CategoryTheory.Functor
open _root_.CategoryTheory _root_.CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) {X : C} {J : Sort*} [Finite J] {Y : J → C}

/-- Equalize finitely many pairs identified in the target by passing to
a subobject of full image. -/
lemma exists_mono_family [PreservesFiniteLimits F]
    (f g : ∀ j, X ⟶ Y j) (h : ∀ j, F.map (f j) = F.map (g j)) :
    ∃ (Z : C) (s : Z ⟶ X), Mono s ∧ IsIso (F.map s) ∧ ∀ j, s ≫ f j = s ≫ g j := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let S := Finset.univ.inf fun i => kernelSubobject (f (e.symm i) - g (e.symm i))
  refine ⟨_, S.arrow, inferInstance, ?_, fun j => ?_⟩
  · have := F.additive_of_preserves_binary_products
    rw [isIso_iff_mono_and_epi]
    refine ⟨inferInstance, Subobject.image_eq_top_iff.mp ?_⟩
    change S.fmap F = ⊤
    simp [S, Subobject.fmap_finset_inf, Subobject.fmap_kernel, h]
  · obtain ⟨i, rfl⟩ := e.symm.surjective j
    rw [← sub_eq_zero, ← Preadditive.comp_sub, ← Subobject.le_kernel_iff]
    exact Finset.inf_le (Finset.mem_univ _)

/-- Dual to `exists_mono_family`. -/
lemma exists_epi_family [PreservesFiniteColimits F]
    (f g : ∀ j, Y j ⟶ X) (h : ∀ j, F.map (f j) = F.map (g j)) :
    ∃ (Z : C) (s : X ⟶ Z), Epi s ∧ IsIso (F.map s) ∧ ∀ j, f j ≫ s = g j ≫ s := by
  have := preservesFiniteLimits_op F
  obtain ⟨Z, s, m, hs, he⟩ := F.op.exists_mono_family
    (fun j => (f j).op) (fun j => (g j).op) (fun j => Quiver.Hom.unop_inj (h j))
  exact ⟨_, s.unop, inferInstance, inferInstanceAs (IsIso (F.op.map s).unop),
    fun j => Quiver.Hom.op_inj (he j)⟩

end CategoryTheory.Functor

namespace BSD.SharedCat.Ultra

open _root_.CategoryTheory CategoryTheory Limits

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)
variable {J : Sort*} [Finite J]

lemma exists_roof_family {X : U.UL} {Y : J → U.UL}
    (f : ∀ j, X ⟶ (Y j)) :
    ∃ (Z : U.UL) (s : ∀ i, Z.rep i ⟶ X.rep i)
      (g : ∀ j i, Z.rep i ⟶ (Y j).rep i),
      IsIso (U.arrow Z X s) ∧
      ∀ j, U.arrow Z X s ≫ f j = U.arrow Z (Y j) (g j) := by
  obtain ⟨Z, s, g, h⟩ := U.Q_subobjectSurjective.exists_roof_family
    (X := X.family) (Y := fun j => (Y j).family) f
  exact ⟨U.Q.obj Z, s.hom, fun j => (g j).hom, h⟩

lemma exists_roof {X : U.UL} {Y : U.UL}
    (f : X ⟶ Y) :
    ∃ (Z : U.UL) (s : ∀ i, Z.rep i ⟶ X.rep i)
      (g : ∀ i, Z.rep i ⟶ Y.rep i),
      IsIso (U.arrow Z X s) ∧
      U.arrow Z X s ≫ f = U.arrow Z Y g := by
  obtain ⟨Z, s, g, hs, hg⟩ := U.exists_roof_family (fun _ : Unit => f)
  exact ⟨Z, s, g (), hs, hg ()⟩

lemma exists_mono_family (X : U.UL) (Y : J → U.UL)
    (f g : ∀ j i, X.rep i ⟶ (Y j).rep i)
    (h : ∀ j, U.arrow X (Y j) (f j) = U.arrow X (Y j) (g j)) :
    ∃ (Z : U.UL) (s : ∀ i, Z.rep i ⟶ X.rep i), (∀ i, Mono (s i)) ∧
      IsIso (U.arrow Z X s) ∧ ∀ j i, s i ≫ f j i = s i ≫ g j i := by
  obtain ⟨Z, s, m, hs, he⟩ := U.Q.exists_mono_family
    (X := X.family) (Y := fun j => (Y j).family) (fun j => ⟨f j⟩) (fun j => ⟨g j⟩) h
  refine ⟨U.Q.obj Z, s.hom, (Pi.mono_iff s.hom).mp ((U.Bounded.mono_hom_iff s).mpr m), hs, ?_⟩
  intro j i
  exact congrFun (congrArg (fun z => z.hom) (he j)) i

lemma exists_coroof_family {X : U.UL} {Y : J → U.UL}
    (f : ∀ j, (Y j) ⟶ X) :
    ∃ (Z : U.UL) (s : ∀ i, X.rep i ⟶ Z.rep i)
      (g : ∀ j i, (Y j).rep i ⟶ Z.rep i),
      IsIso (U.arrow X Z s) ∧
      ∀ j, f j ≫ U.arrow X Z s = U.arrow (Y j) Z (g j) := by
  obtain ⟨Z, s, g, h⟩ := U.Q_subobjectSurjective.exists_coroof_family
    (X := X.family) (Y := fun j => (Y j).family) f
  exact ⟨U.Q.obj Z, s.hom, fun j => (g j).hom, h⟩

lemma exists_coroof {X : U.UL} {Y : U.UL}
    (f : Y ⟶ X) :
    ∃ (Z : U.UL) (s : ∀ i, X.rep i ⟶ Z.rep i)
      (g : ∀ i, Y.rep i ⟶ Z.rep i),
      IsIso (U.arrow X Z s) ∧
      f ≫ U.arrow X Z s = U.arrow Y Z g := by
  obtain ⟨Z, s, g, hs, hg⟩ := U.exists_coroof_family (fun _ : Unit => f)
  exact ⟨Z, s, g (), hs, hg ()⟩

lemma exists_epi_family (X : U.UL) (Y : J → U.UL)
    (f g : ∀ j i, (Y j).rep i ⟶ X.rep i)
    (h : ∀ j, U.arrow (Y j) X (f j) = U.arrow (Y j) X (g j)) :
    ∃ (Z : U.UL) (s : ∀ i, X.rep i ⟶ Z.rep i), (∀ i, Epi (s i)) ∧
      IsIso (U.arrow X Z s) ∧ ∀ j i, f j i ≫ s i = g j i ≫ s i := by
  obtain ⟨Z, s, m, hs, he⟩ := U.Q.exists_epi_family
    (X := X.family) (Y := fun j => (Y j).family) (fun j => ⟨f j⟩) (fun j => ⟨g j⟩) h
  refine ⟨U.Q.obj Z, s.hom, (Pi.epi_iff s.hom).mp ((U.Bounded.epi_hom_iff s).mpr m), hs, ?_⟩
  intro j i
  exact congrFun (congrArg (fun z => z.hom) (he j)) i

lemma exists_raw_roof_family {X : U.Raw} {Y : J → U.Raw}
    (f : ∀ j, X ⟶ (Y j)) :
    ∃ (Z : U.Raw) (s : ∀ i, Z.rep i ⟶ X.rep i)
      (g : ∀ j i, Z.rep i ⟶ (Y j).rep i),
      IsIso (U.rawArrow Z X s) ∧
      ∀ j, U.rawArrow Z X s ≫ f j = U.rawArrow Z (Y j) (g j) := by
  obtain ⟨Z, s, g, h⟩ := U.rawQ_subobjectSurjective.exists_roof_family
    (X := X.rep) (Y := fun j => (Y j).rep) f
  exact ⟨U.rawQ.obj Z, s, g, h⟩

lemma exists_raw_roof {X : U.Raw} {Y : U.Raw}
    (f : X ⟶ Y) :
    ∃ (Z : U.Raw) (s : ∀ i, Z.rep i ⟶ X.rep i)
      (g : ∀ i, Z.rep i ⟶ Y.rep i),
      IsIso (U.rawArrow Z X s) ∧
      U.rawArrow Z X s ≫ f = U.rawArrow Z Y g := by
  obtain ⟨Z, s, g, hs, hg⟩ := U.exists_raw_roof_family (fun _ : Unit => f)
  exact ⟨Z, s, g (), hs, hg ()⟩

lemma exists_raw_mono_family (X : U.Raw) (Y : J → U.Raw)
    (f g : ∀ j i, X.rep i ⟶ (Y j).rep i)
    (h : ∀ j, U.rawArrow X (Y j) (f j) = U.rawArrow X (Y j) (g j)) :
    ∃ (Z : U.Raw) (s : ∀ i, Z.rep i ⟶ X.rep i), (∀ i, Mono (s i)) ∧
      IsIso (U.rawArrow Z X s) ∧ ∀ j i, s i ≫ f j i = s i ≫ g j i := by
  obtain ⟨Z, s, m, hs, he⟩ := U.rawQ.exists_mono_family
    (X := X.rep) (Y := fun j => (Y j).rep) f g h
  refine ⟨U.rawQ.obj Z, s, (Pi.mono_iff s).mp m, hs, ?_⟩
  intro j i
  exact congrFun (he j) i

lemma exists_raw_coroof_family {X : U.Raw} {Y : J → U.Raw}
    (f : ∀ j, (Y j) ⟶ X) :
    ∃ (Z : U.Raw) (s : ∀ i, X.rep i ⟶ Z.rep i)
      (g : ∀ j i, (Y j).rep i ⟶ Z.rep i),
      IsIso (U.rawArrow X Z s) ∧
      ∀ j, f j ≫ U.rawArrow X Z s = U.rawArrow (Y j) Z (g j) := by
  obtain ⟨Z, s, g, h⟩ := U.rawQ_subobjectSurjective.exists_coroof_family
    (X := X.rep) (Y := fun j => (Y j).rep) f
  exact ⟨U.rawQ.obj Z, s, g, h⟩

lemma exists_raw_coroof {X : U.Raw} {Y : U.Raw}
    (f : Y ⟶ X) :
    ∃ (Z : U.Raw) (s : ∀ i, X.rep i ⟶ Z.rep i)
      (g : ∀ i, Y.rep i ⟶ Z.rep i),
      IsIso (U.rawArrow X Z s) ∧
      f ≫ U.rawArrow X Z s = U.rawArrow Y Z g := by
  obtain ⟨Z, s, g, hs, hg⟩ := U.exists_raw_coroof_family (fun _ : Unit => f)
  exact ⟨Z, s, g (), hs, hg ()⟩

lemma exists_raw_epi_family (X : U.Raw) (Y : J → U.Raw)
    (f g : ∀ j i, (Y j).rep i ⟶ X.rep i)
    (h : ∀ j, U.rawArrow (Y j) X (f j) = U.rawArrow (Y j) X (g j)) :
    ∃ (Z : U.Raw) (s : ∀ i, X.rep i ⟶ Z.rep i), (∀ i, Epi (s i)) ∧
      IsIso (U.rawArrow X Z s) ∧ ∀ j i, f j i ≫ s i = g j i ≫ s i := by
  obtain ⟨Z, s, m, hs, he⟩ := U.rawQ.exists_epi_family
    (X := X.rep) (Y := fun j => (Y j).rep) f g h
  refine ⟨U.rawQ.obj Z, s, (Pi.epi_iff s).mp m, hs, ?_⟩
  intro j i
  exact congrFun (he j) i

end BSD.SharedCat.Ultra

end OAI.NumberTheory.BirchSwinnertonDyer

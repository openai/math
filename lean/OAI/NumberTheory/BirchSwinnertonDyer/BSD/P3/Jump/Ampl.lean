module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete

/-! # A fixed length ultrapower for secondary calculations

This file provides an interface to OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra, for use on
constant object sequences. We keep the category opaque.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Topology Filter _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Jump
open SharedCat

universe v u

namespace Ampl

variable (C : Type u) [Category.{v} C] [Abelian C] [Length C]


structure Package where
  Cat : Type u
  [category : Category.{max u v} Cat]
  [ab : Abelian Cat]
  [length : Length Cat]
  [complete : Length.Complete Cat]

  obj : C → Cat
  hom {X Y} : (ℕ → (X ⟶ Y)) → (obj X ⟶ obj Y)
  cut {X} : (ℕ → Subobject X) → Subobject (obj X)
  hom_id (X) : hom (fun _ => 𝟙 X) = 𝟙 _
  hom_add {X Y} (f g : ℕ → (X ⟶ Y)) : hom (f + g) = hom f + hom g
  hom_comp {X Y Z} (f : ℕ → (X ⟶ Y)) (g : ℕ → (Y ⟶ Z)) :
    hom (fun i => f i ≫ g i) = hom f ≫ hom g
  hom_congr {X Y} {f g : ℕ → (X ⟶ Y)} : f =ᶠ[atTop] g → hom f = hom g

  cut_le {X} {S T : ℕ → Subobject X} :
    (∀ᶠ i in atTop, S i ≤ T i) → cut S ≤ cut T
  size_eq {X d} (S : ℕ → Subobject X) (h : Tendsto (fun i => size (S i)) atTop (𝓝 d)) :
    size (cut S) = d
  size_le {X d} (S : ℕ → Subobject X) {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 d))
      (hs : ∀ᶠ i in atTop, size (S i) ≤ f i) : size (cut S) ≤ d

  cut_inf {X} (S T : ℕ → Subobject X) :
    cut (fun i => S i ⊓ T i) = cut S ⊓ cut T
  cut_sup {X} (S T : ℕ → Subobject X) :
    cut (fun i => S i ⊔ T i) = cut S ⊔ cut T
  cut_push {X Y} (f : ℕ → (X ⟶ Y)) (S : ℕ → Subobject X) :
    cut (fun i => (S i).push (f i)) = (cut S).push (hom f)
  cut_image {X Y} (f : ℕ → (X ⟶ Y)) :
    cut (fun i => imageSubobject (f i)) = imageSubobject (hom f)
  cut_kernel {X Y} (f : ℕ → (X ⟶ Y)) :
    cut (fun i => kernelSubobject (f i)) = kernelSubobject (hom f)
  cut_top (X) : cut (fun _ => ⊤) = (⊤ : Subobject (obj X))

attribute [instance] Package.category Package.ab Package.length Package.complete


private theorem exists_package : Nonempty (Package C) := by
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (v : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let U := Ultra.std (fun _ => C) v
  have : CountablyIncomplete U.u := .of_le_atTop hv
  let obj (X : C) : U.UL := ⟨fun _ => X, Ultra.std_bounded (Eventually.of_forall fun _ => le_rfl)⟩
  exact ⟨{
    Cat := U.UL
    obj := obj
    hom := fun {X Y} => U.arrow (obj X) (obj Y)
    cut := fun {X} => U.cut (obj X)
    hom_id := fun X => U.arrow_id (obj X)
    hom_add := fun {X Y} f g => U.arrow_add (obj X) (obj Y) f g
    hom_comp := fun {X Y Z} f g => (U.arrow_comp_arrow (obj X) (obj Y) (obj Z) f g).symm
    hom_congr := fun {X Y _ _} h => U.arrow_congr (obj X) (obj Y) (hv h)
    cut_le := fun {X _ _} h => U.cut_le (obj X) (hv h)
    size_eq := fun {X _} S h => tendsto_nhds_unique (Ultra.std_tendsto_size (obj X) S) (h.mono_left hv)
    size_le := fun {X _} S _ h hs =>
      le_of_tendsto_of_tendsto (Ultra.std_tendsto_size (obj X) S) (h.mono_left hv) (hv hs)
    cut_inf := fun {X} => U.cut_inf (obj X)
    cut_sup := fun {X} => U.cut_sup (obj X)
    cut_push := fun {X Y} => U.cut_push (obj X) (obj Y)
    cut_image := fun {X Y} => U.cut_image (obj X) (obj Y)
    cut_kernel := fun {X Y} => U.cut_kernel (obj X) (obj Y)
    cut_top := fun X => U.cut_top (obj X)
  }⟩


end Ampl

variable {C : Type*} [Category* C] [Abelian C] [Length C]

opaque amp : Ampl.Package C := Classical.choice (Ampl.exists_package C)

namespace Ampl.Package

variable (P : Package C) {X Y Z : C}

lemma cut_congr {S T : ℕ → Subobject X} (h : S =ᶠ[atTop] T) : P.cut S = P.cut T :=
  le_antisymm (P.cut_le (h.mono fun _ e => e.le)) (P.cut_le (h.mono fun _ e => e.ge))

@[simp] lemma len_obj (X) : len (P.obj X) = len X := by
  rw [← size_top, ← P.cut_top]
  exact P.size_eq _ (by simp)

lemma cut_bot (X) : P.cut (fun _ => ⊥) = (⊥ : Subobject (P.obj X)) :=
  size_eq_zero.mp (P.size_eq _ (by simp))

lemma cut_iInf [Length.Complete C] {ι : Type*} [Finite ι] (S : ℕ → ι → Subobject X) :
    P.cut (fun n => ⨅ i, S n i) = ⨅ i, P.cut (fun n => S n i) := by
  classical
  have := Fintype.ofFinite ι
  simp only [← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction with
  | empty => simp [P.cut_top]
  | @insert i s _ ih => simp [P.cut_inf, ih]

lemma hom_zero : P.hom (fun _ => (0 : X ⟶ Y)) = 0 := by
  have h := P.hom_add (0 : ℕ → (X ⟶ Y)) 0
  simpa using! h

def through : (ℕ → End X) →+* End (P.obj X) where
  toFun := P.hom
  map_zero' := P.hom_zero
  map_add' := P.hom_add
  map_one' := P.hom_id _
  map_mul' _ _ := P.hom_comp _ _

def const (X) : End X →+* End (P.obj X) :=
  P.through.comp (Pi.constRingHom ℕ _)

open scoped RankMetric

lemma rk_hom (f : X ⟶ Y) : rk (P.hom (fun _ => f)) = rk f := by
  change size (imageSubobject (P.hom (fun _ => f))) = _
  rw [← P.cut_image]
  exact P.size_eq _ tendsto_const_nhds



lemma isometry_const (X) : Isometry (P.const X) := by
  refine isometry_iff_dist_eq.mpr fun f g => ?_
  change rk (P.const X f - P.const X g : End _) = rk (f - g : End _)
  rw [← map_sub]
  exact P.rk_hom _


lemma through_congr {f g : ℕ → End X} (h : f =ᶠ[atTop] g) :
    P.through f = P.through g :=
  P.hom_congr h

lemma through_comm {f g : ℕ → End X} (h : ∀ᶠ n in atTop, Commute (f n) (g n)) :
    Commute (P.through f) (P.through g) := by
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul]
  exact P.through_congr h

lemma cut_push_le {f : ℕ → (X ⟶ Y)} {S : ℕ → Subobject X} {T : ℕ → Subobject Y}
    (h : ∀ᶠ n in atTop, (S n).push (f n) ≤ T n) :
    (P.cut S).push (P.hom f) ≤ P.cut T := by
  rw [← P.cut_push]
  exact P.cut_le h

end Ampl.Package
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer

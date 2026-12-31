module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Unit
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
public import OAI.NumberTheory.Langlands.AG.Bund
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-! # Image ideal -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

namespace QC

variable {M N : QC X}

/-- Image ideal. -/
def imageIdeal (f : M ⟶ unit X) : QIdeal X where
  val x := (f.appL x).range
  naturality {A B} φ x := by
    apply le_antisymm
    · rintro _ ⟨m,rfl⟩
      induction m using (M.isBC φ (rfl : X.map φ x = _)).inductionOn with
      | mem m =>
        rw [mapL_apply, Hom.appL_apply, Hom.naturality]
        exact Ideal.mem_map_of_mem _ ⟨m,rfl⟩
      | add _ _ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | smul _ _ h =>
        rw [map_smul]
        exact Submodule.smul_mem _ _ h
    · rw [Ideal.map_le_iff_le_comap]
      rintro _ ⟨m,rfl⟩
      exact ⟨M.map φ rfl m, f.naturality ..⟩

lemma imageIdeal_pull (f : M ⟶ unit X) (π : Y ⟶ X) :
    imageIdeal ((pull π).map f) = (imageIdeal f).pull π := rfl

lemma imageIdeal_le (f : M ⟶ unit X) (I : QIdeal X) :
    imageIdeal f ≤ I ↔ ∀ {A} (x : X A) m, f.app x m ∈ I.val x :=
  ⟨fun h _ x m => h x ⟨m,rfl⟩, by rintro h _ x _ ⟨m,rfl⟩; exact h x m⟩


lemma imageIdeal_fg (f : M ⟶ unit X) (h : M.IsFinite) : (imageIdeal f).FG := by
  intro _ x
  have := h x
  change (f.appL x).range.FG
  rw [← Submodule.map_top]
  exact Module.Finite.fg_top.map _

lemma imageIdeal_comp_le (f : M ⟶ N) (g : N ⟶ unit X) :
    imageIdeal (f ≫ g) ≤ imageIdeal g :=
  (imageIdeal_le (f ≫ g) (imageIdeal g)).mpr fun {_} x m => ⟨f.app x m, rfl⟩

lemma Surjective.imageIdeal_comp {f : M ⟶ N} (hf : Surjective f) (g : N ⟶ unit X) :
    imageIdeal (f ≫ g) = imageIdeal g :=
  le_antisymm (imageIdeal_comp_le f g) ((imageIdeal_le ..).mpr fun {_} x n => by
    obtain ⟨m,rfl⟩ := hf x n
    exact ⟨m,rfl⟩)

lemma imageIdeal_eq_top {f : M ⟶ unit X} : imageIdeal f = ⊤ ↔ Surjective f :=
  ⟨fun h _ x n => show n ∈ (imageIdeal f).val x by rw [h]; trivial,
   fun h => top_unique (fun {_} x n _ => h x n)⟩

end QC
end OAI.NumberTheory.Langlands.AG

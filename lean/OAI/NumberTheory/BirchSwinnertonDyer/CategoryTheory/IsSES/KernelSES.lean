module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Kernels in short exact sequences
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES
open _root_.CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z X' Y' Z' : C}
  {i : X ⟶ Y} {p : Y ⟶ Z}
  {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'}
  {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}

/-- Short exact sequence of kernels; only the left vertical
arrow needs to be epic. -/
lemma kernel_map (h : IsSES i p) (h' : IsSES i' p')
    (wi : x ≫ i' = i ≫ y) (wp : y ≫ p' = p ≫ z) (epi : Epi x) :
    IsSES (Limits.kernel.map _ _ _ _ wi) (Limits.kernel.map _ _ _ _ wp) := by
  have := h.mono
  have := h.epi
  have := h'.mono
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← cancel_mono (kernel.ι z)]
    simp [Limits.kernel.map, h.zero]
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    dsimp only
    intro T a ha
    have w : (a ≫ kernel.ι y) ≫ p = 0 := by
      simpa [Limits.kernel.map] using ha =≫ kernel.ι z
    have z' : (h.lift _ w) ≫ x = 0 := by
      rw [← cancel_mono i', Category.assoc, wi, h.lift_f_assoc]
      simp
    refine ⟨T, 𝟙 T, inferInstance, kernel.lift _ _ z', ?_⟩
    rw [← cancel_mono (kernel.ι _)]
    simp [Limits.kernel.map, h.lift_f]
  · have : Mono (Limits.kernel.map _ _ _ _ wi ≫ kernel.ι y) := by
      rw [kernel.lift_ι]
      infer_instance
    exact mono_of_mono _ (kernel.ι y)
  · rw [epi_iff_surjective_up_to_refinements]
    intro T a
    obtain ⟨U, π, _, b, hb⟩ := surjective_up_to_refinements_of_epi p (a ≫ kernel.ι z)
    have w : (b ≫ y) ≫ p' = 0 := by
      rw [Category.assoc, wp, ← Category.assoc, ← hb]
      simp
    obtain ⟨V, q, _, c, hc⟩ := surjective_up_to_refinements_of_epi x (h'.lift _ w)
    have z' : (q ≫ b - c ≫ i) ≫ y = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← wi]
      conv_lhs => rhs; rw [← Category.assoc, ← hc, Category.assoc, h'.lift_f]
      exact sub_self _
    refine ⟨V, q ≫ π, inferInstance, kernel.lift _ _ z', ?_⟩
    rw [← cancel_mono (kernel.ι _)]
    simp [Limits.kernel.map, hb, h.zero]

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES

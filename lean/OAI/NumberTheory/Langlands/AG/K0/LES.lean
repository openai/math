module

public import OAI.NumberTheory.Langlands.AG.K0.Devissage

import Mathlib.Tactic.Abel

/-!
# Euler relation for long exact sequences
-/

open CategoryTheory Limits Filter

namespace OAI.NumberTheory.Langlands.AG.K0

universe v u

section

variable {C : Type u} [Category.{v} C] [Abelian C] {P : C → Prop} {X Y Z : ℕ → C}

lemma les_of_recurrence (e : ℕ → K0 P) (he₀ : e 0 = 0) (he : ∀ᶠ n in atTop, e n = 0)
    (h : ∀ n, cl P (Y n) = cl P (X n) + cl P (Z n) - (e n + e (n+1)))
    (hx : ∀ᶠ n in atTop, IsZero (X n)) (hy : ∀ᶠ n in atTop, IsZero (Y n))
    (hz : ∀ᶠ n in atTop, IsZero (Z n)) :
    alt P Y = alt P X + alt P Z := by
  have tel (N : ℕ) :
      ∑ n ∈ Finset.range N, (-1 : ℚ)^n • (e n + e (n+1)) =
      -((-1 : ℚ)^N • e N) := by
    induction N with
    | zero => simp [he₀]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, mul_neg_one, neg_smul, neg_neg,
        smul_add, neg_add_cancel_left]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and (hx.and (hy.and hz)))
  rw [alt_eq_sum P (fun n hn ↦ (hN n hn).2.2.1),
    alt_eq_sum P (fun n hn ↦ (hN n hn).2.1),
    alt_eq_sum P (fun n hn ↦ (hN n hn).2.2.2)]
  simp only [h, smul_sub]
  rw [Finset.sum_sub_distrib, tel, (hN N le_rfl).1, smul_zero, neg_zero, sub_zero]
  simp only [smul_add, Finset.sum_add_distrib]

variable {A B : C}

public lemma SQ.cl_image_of_mono (hp : SQ P) (f : A ⟶ B) [Mono f] :
    cl P (image f) = cl P A :=
  hp.cl_iso (imageMonoIsoSource f)

public lemma SQ.cl_image_of_epi (hp : SQ P) (f : A ⟶ B) [Epi f] :
    cl P (image f) = cl P B :=
  have := epi_of_epi_fac (image.fac f)
  have := isIso_of_mono_of_epi (image.ι f)
  hp.cl_iso (asIso (image.ι f))

end

public theorem api : API.{v,u} where
  devissage := devissage
  les {C} _ _ {P X Y Z} hp f g d h₀ h₁ h₂ h₃ hx hy hz hx' hy' hz' := by
    refine les_of_recurrence (fun n ↦ cl P (X n) - cl P (image (f n)))
      ?_ ?_ ?_ hx' hy' hz'
    · rw [hp.cl_image_of_mono, sub_self]
    · exact hx'.mono fun n hn ↦ by
        have := hn.mono (f n)
        rw [hp.cl_image_of_mono, sub_self]
    · intro n
      rw [hp.rel (h₁ n).image_both (hx _), hp.rel (h₂ n).image_both (hy _),
        hp.rel (h₃ n).image_both (hz _)]
      abel
  les_down {C} _ _ {P X Y Z} hp f g d h₀ h₁ h₂ h₃ hx hy hz hx' hy' hz' := by
    refine les_of_recurrence (fun n ↦ cl P (Z n) - cl P (image (g n)))
      ?_ ?_ ?_ hx' hy' hz'
    · rw [hp.cl_image_of_epi, sub_self]
    · exact hz'.mono fun n hn ↦ by
        have := hn.epi (g n)
        rw [hp.cl_image_of_epi, sub_self]
    · intro n
      rw [hp.rel (h₁ n).image_both (hx _), hp.rel (h₂ n).image_both (hy _),
        hp.rel (h₃ n).image_both (hz _)]
      abel

end OAI.NumberTheory.Langlands.AG.K0

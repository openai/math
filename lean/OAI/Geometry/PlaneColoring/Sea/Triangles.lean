module

import Mathlib.Algebra.BigOperators.Fin
public import OAI.Geometry.PlaneColoring.Sea.CrossingCochains

/-!
Mod two parity bookkeeping on triangular darts.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Sea
open Finset CharTwo

variable {V : Type*}

def cir (f : V → V → F₂) (t : Fin 3 → V) : F₂ :=
  ∑ i, f (t i) (t (i+1))

lemma cir_eq (f : V → V → F₂) (t : Fin 3 → V) :
    cir f t = f (t 0) (t 1) + f (t 1) (t 2) + f (t 2) (t 0) := by
  rw [cir, Fin.sum_univ_three]; rfl

lemma cir_zero (f : V → V → F₂) (diag : ∀ x, f x x = 0) (sym : ∀ x y, f x y = f y x)
    (t : Fin 3 → V) (h : ¬ Function.Injective t) : cir f t = 0 := by
  have : t 0 = t 1 ∨ t 1 = t 2 ∨ t 2 = t 0 := by
    obtain ⟨i,j,e,d⟩ := Function.not_injective_iff.mp h
    fin_cases i <;> fin_cases j <;> grind only
  rw [cir_eq]
  rcases this with e|e|e
  · rw [e, diag, zero_add, sym, CharTwo.add_self_eq_zero]
  · rw [e, diag, add_zero, sym, CharTwo.add_self_eq_zero]
  · rw [e, diag, add_zero, sym, CharTwo.add_self_eq_zero]

lemma cir_image (f : V → V → F₂) (sym : ∀ x y, f x y = f y x)
    (t s : Fin 3 → V) (inj : Function.Injective t)
    (sub : ∀ i, ∃ j, s j = t i) :
    cir f t = cir f s := by
  choose g hg using sub
  have gi : Function.Injective g :=
    fun i j h => inj (by rw [← hg i, ← hg j, h])
  have aux : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      (i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1) ∨
      (i,j,k) = (1,0,2) ∨ (i,j,k) = (0,2,1) ∨ (i,j,k) = (2,1,0) := by decide
  have h := aux (g 0) (g 1) (g 2) (gi.ne (by decide)) (gi.ne (by decide)) (gi.ne (by decide))
  rw [cir_eq, cir_eq, ← hg 0, ← hg 1, ← hg 2]
  simp only [Prod.mk.injEq] at h
  have s01 := sym (s 1) (s 0)
  have s12 := sym (s 2) (s 1)
  have s20 := sym (s 0) (s 2)
  grind only

/-- Dart sums cancel if costs are invariant under reversal and
vanish when crossing patch boundary. -/
lemma cancel (z : Finset V) (f : V × Fin 3 → F₂) (back : V × Fin 3 → V × Fin 3)
    (invol : ∀ d, back (back d) = d) (ne : ∀ d, back d ≠ d)
    (same : ∀ d, f (back d) = f d)
    (out : ∀ d, d.1 ∈ z → (back d).1 ∉ z → f d = 0) :
    ∑ v ∈ z, ∑ i, f (v,i) = 0 := by
  rw [← sum_product]
  have h : (∑ d ∈ (z ×ˢ univ).filter (fun d => f d ≠ 0), f d) =
      ∑ d ∈ z ×ˢ univ, f d := by
    apply sum_subset (filter_subset ..)
    intro d hd h
    exact not_ne_iff.mp fun e => h (mem_filter.mpr ⟨hd,e⟩)
  rw [← h]
  apply sum_involution (fun d _ => back d)
  · intro d _; exact CharTwo.add_eq_zero.mpr (same d).symm
  · exact fun d _ _ => ne d
  · intro d hd
    simp only [mem_filter, mem_product, mem_univ, and_true] at hd ⊢
    exact ⟨by_contra (fun h => hd.2 (out _ hd.1 h)), (same d) ▸ hd.2⟩
  · exact fun d _ => invol d

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.BranchCost

/-!
# Forming fixed polynomials

A recipe records the label price and an auxiliary complexity factor.
Scalar and variable prices use raw height and degrees. Addition pays
one arch above common price. This yields the rate charge of code letters.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Binomial MPoly MvPolynomial

public inductive Recipe : Film → Label → ℝ → Prop
  | scalar (c : K) (hc : IsIntegral ℤ c) : Recipe (C c) (rawCost (C c)) 1
  | axis (i : ℕ) : Recipe (X i) (rawCost (X i)) 1
  | mul {f g A B u v} (hf : Recipe f A u) (hg : Recipe g B v) :
      Recipe (f*g) (A+B) (u+v+1)
  | add {f g A u v} (hf : Recipe f A u) (hg : Recipe g A v) :
      Recipe (f+g) (A + arch 1) (u+v+1)
  | mono {f A B u v} (hf : Recipe f A u) (ha : A ≤ B) (hu : u ≤ v) :
      Recipe f B v

namespace Recipe

variable {f g : Film} {A : Label} {u : ℝ}

public lemma integral (hf : Recipe f A u) : Integral f := by
  induction hf with
  | scalar _ h => exact integral_C h
  | axis => exact integral_X _
  | mul _ _ hf hg => exact hf.mul hg
  | add _ _ hf hg => exact hf.add hg
  | mono _ _ _ hf => exact hf

public lemma size (hf : Recipe f A u) : 0 ≤ u := by
  induction hf <;> first
    | exact zero_le_one
    | exact add_nonneg (add_nonneg (by assumption) (by assumption)) zero_le_one
    | rename_i h ih; exact ih.trans h

public lemma raw (hf : Recipe f A u) : rawCost f ≤ A := by
  induction hf with
  | scalar | axis => exact le_rfl
  | mul _ _ hf hg => exact (raw_mul ..).trans (add_le_add hf hg)
  | mono _ h _ hf => exact hf.trans h
  | add _ _ hf hg =>
    exact ⟨(h_add_le ..).trans (add_le_add (max_le hf.1 hg.1) le_rfl),
      (width_add_le _ _).trans ((sup_le hf.2 hg.2).trans_eq (add_zero _).symm)⟩

public lemma nonneg (hf : Recipe f A u) : 0 ≤ A := (raw_nonneg _).trans hf.raw

lemma mon {c : K} (hc : IsIntegral ℤ c) (m : ℕ →₀ ℕ) :
    ∃ u, Recipe (monomial m c) (h (C c : Film),fun i => m i) u := by
  induction m using Finsupp.induction₂ with
  | zero =>
    exact ⟨1,(scalar c hc).mono ⟨le_rfl,fun i => by simp [rawCost,width_C]⟩ le_rfl⟩
  | add_single j n m _ hn ih =>
    clear hn
    induction n with
    | zero => simpa
    | succ n h =>
      obtain ⟨u,h⟩ := h
      rw [Finsupp.single_add,← add_assoc,monomial_add_single,pow_one]
      refine ⟨_,(h.mul (axis j)).mono ⟨?_,?_⟩ le_rfl⟩
      · simp [rawCost,h_X]
      · intro i
        by_cases hi : i = j
        · simp [rawCost,width_X,hi]
        · simp [rawCost,width_X,hi]

lemma mon_term (hf : Integral f) (m : ℕ →₀ ℕ) (hm : m ∈ f.support) :
    ∃ u, Recipe (monomial m (f.coeff m)) (rawCost f) u := by
  obtain ⟨u,h'⟩ := mon (hf m) m
  refine ⟨u,h'.mono ⟨?_,?_⟩ le_rfl⟩
  · change h _ ≤ h f
    rw [← Real.exp_le_exp,exp_h,exp_h]
    refine maxMass_le (one_le_maxMass _) fun σ => le_trans ?_ (mass_le f σ)
    rw [mass_C,mass]
    exact Finset.single_le_sum (f := fun i => ‖σ (f.coeff i)‖) (fun _ _ => norm_nonneg _) hm
  · intro i
    exact Nat.cast_le.mpr (degreeOf_le_iff.mp (le_refl (f.degreeOf i)) m hm)

lemma sum {ι : Type*} (x : ι → Film) (hA : 0 ≤ A) (s : Finset ι)
    (hx : ∀ i ∈ s, ∃ u, Recipe (x i) A u) :
    ∃ u, Recipe (∑ i ∈ s, x i) (A + arch ((s.card-1:ℕ):ℝ)) u := by
  induction s using Finset.cons_induction with
  | empty =>
    have h := scalar 0 isIntegral_zero
    rw [map_zero] at h
    have h₁ : rawCost 0 = 0 := Prod.ext h_zero width_zero
    rw [Finset.sum_empty]
    exact ⟨1,h.mono (h₁.trans_le (add_nonneg hA (arch_nonneg (Nat.cast_nonneg _)))) le_rfl⟩
  | cons i s hi ih =>
    obtain ⟨_,h⟩ := hx i (Finset.mem_cons_self ..)
    rw [Finset.sum_cons]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty,add_zero]
      exact ⟨_,h.mono (le_add_of_nonneg_right (arch_nonneg (Nat.cast_nonneg _))) le_rfl⟩
    obtain ⟨_,h'⟩ := ih (fun j hj => hx j (Finset.mem_cons.mpr (.inr hj)))
    have he : ((s.cons i hi).card-1) = s.card-1+1 := by
      rw [Finset.card_cons,Nat.sub_add_cancel hs.card_pos,Nat.add_sub_cancel]
    rw [he,Nat.cast_add,Nat.cast_one,arch_add, ← add_assoc]
    exact ⟨_,(h.mono (le_add_of_nonneg_right (arch_nonneg (Nat.cast_nonneg _))) le_rfl).add h'⟩

public theorem exists_rate (hf : Integral f) : ∃ u, Recipe f (cost f) u := by
  have hc : cost f = rawCost f + arch ((f.support.card-1:ℕ):ℝ) :=
    Prod.ext rfl (add_zero _).symm
  have := sum (fun i => monomial i (f.coeff i)) (raw_nonneg f) _ (mon_term hf)
  rwa [← as_sum, ← hc] at this

end Recipe
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

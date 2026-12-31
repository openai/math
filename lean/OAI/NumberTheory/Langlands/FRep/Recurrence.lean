module

public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Finite-degree tests for Weil characters

Spectra on elements of arithmetic degree `1,…,n` determine the character
in dimension at most `n`, by Cayley–Hamilton. A field-of-values variant too.
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open WeilDegree Finset _root_.Polynomial

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

private lemma endpoint_induction (P : W → Prop) (d : ℕ)
    (base : ∀ g, 0 < deg g → deg g ≤ d → P g)
    (step : ∀ h : W, ∀ j : ℕ, j = 0 ∨ j = d →
      (∀ i ≤ d, i ≠ j → P (h * frob W ^ i)) → P (h * frob W ^ j)) :
    ∀ g, P g := by
  suffices main : ∀ n : ℕ, ∀ g : W, -(n:ℤ) < deg g → deg g ≤ (d:ℤ) + n → P g by
    exact fun g => main ((deg g).natAbs + 1) g (by omega) (by omega)
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro g hl hr
    by_cases l : -(n:ℤ) < deg g
    · by_cases r : deg g ≤ (d:ℤ) + n
      · exact ih g l r
      · rw [← div_mul_cancel g (frob W ^ d)]
        apply step _ d (.inr rfl)
        intro i hi hne
        apply ih <;> simp <;> omega
    · rw [← div_mul_cancel g (frob W ^ 0)]
      apply step _ 0 (.inl rfl)
      intro i hi hne
      apply ih <;> simp <;> omega

variable {k : Type} [Field k] (X : FRep k W)

private lemma endpoint_character {d : ℕ} {p : k[X]} (hd : X.dim = d)
    (hp : X.charpoly (frob W) = p)
    (h : W) (j : ℕ) (hj : j = 0 ∨ j = d) :
    X.char (h * frob W ^ j) =
      - (∑ i ∈ (range (d+1)).erase j, p.coeff i * X.char (h * frob W ^ i)) / p.coeff j := by
  have hd' : p.natDegree = d := by rw [← hp, X.natDegree_charpoly, hd]
  have hn : p.coeff j ≠ 0 := by
    rcases hj with rfl | rfl
    · rw [← hp]; exact X.coeff_charpoly_zero_ne_zero _
    · rw [← hd', ← hp, (X.charpoly_monic _).coeff_natDegree]; exact one_ne_zero
  rw [eq_div_iff hn, mul_comm, ← add_eq_zero_iff_eq_neg, add_sum_erase _ (fun i =>
    p.coeff i * X.char (h * frob W ^ i)) (mem_range.mpr
    (show j < d+1 by omega))]
  have ha : aeval (X.ρ (frob W)) p = 0 := by
    rw [← hp]; exact LinearMap.aeval_self_charpoly _
  rw [aeval_eq_sum_range, hd'] at ha
  change ∑ i ∈ range (d+1), p.coeff i • X.char (h * frob W ^ i) = 0
  simp only [char, map_mul, map_pow, ← map_smul, ← map_sum, ← mul_smul_comm,
    ← Finset.mul_sum]
  rw [ha, mul_zero, map_zero]

lemma char_eq_of_roots_eq_bounded [IsAlgClosed k] {X Y : FRep k W} {n : ℕ}
    (hx : X.dim ≤ n) (hy : Y.dim ≤ n)
    (h : ∀ g, 0 < deg g → deg g ≤ n → X.roots g = Y.roots g) : X.char = Y.char := by
  by_cases hn : n = 0
  · subst n
    funext g
    have h₁ : X.roots g = 0 := Multiset.card_eq_zero.mp (by rw [X.card_roots]; omega)
    have h₂ : Y.roots g = 0 := Multiset.card_eq_zero.mp (by rw [Y.card_roots]; omega)
    rw [← X.sum_roots, ← Y.sum_roots, h₁, h₂]
  have hr := h (frob W) (by simp) (by rw [deg_frob]; omega)
  have hd : Y.dim = X.dim := by
    rw [← X.card_roots (frob W), hr, Y.card_roots]
  have hp : Y.charpoly (frob W) = X.charpoly (frob W) := by
    unfold roots at hr
    rw [(Y.splits_charpoly _).eq_prod_roots_of_monic (Y.charpoly_monic _), ← hr]
    exact ((X.splits_charpoly _).eq_prod_roots_of_monic (X.charpoly_monic _)).symm
  funext g
  refine endpoint_induction (fun g => X.char g = Y.char g) X.dim ?_ ?_ g
  · intro g hg hle
    rw [← X.sum_roots, ← Y.sum_roots, h g hg (by omega)]
  · intro g j hj ih
    rw [endpoint_character X rfl rfl _ _ hj, endpoint_character Y hd hp _ _ hj]
    congr 2
    apply sum_congr rfl
    intro i hi
    simp only [mem_erase, mem_range, Nat.lt_succ_iff] at hi
    rw [ih i hi.2 hi.1]

lemma char_mem_subfield_of_bounded (E : Subfield k)
    (hp : ∀ i, (X.charpoly (frob W)).coeff i ∈ E)
    (h : ∀ g, 0 < deg g → deg g ≤ X.dim → X.char g ∈ E) :
    ∀ g, X.char g ∈ E := by
  refine endpoint_induction _ X.dim h ?_
  intro g j hj ih
  rw [endpoint_character X rfl rfl _ _ hj]
  refine E.div_mem (E.neg_mem (sum_mem ?_)) (hp _)
  intro i hi
  simp only [mem_erase, mem_range, Nat.lt_succ_iff] at hi
  exact E.mul_mem (hp _) (ih i hi.2 hi.1)

end OAI.NumberTheory.Langlands.FRep

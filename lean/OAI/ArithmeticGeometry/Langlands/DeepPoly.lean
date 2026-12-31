module

public import OAI.ArithmeticGeometry.Langlands.Depth
public import Mathlib.Algebra.Polynomial.Splits

/-!
Gauss depth bound and being on/above a Newton line.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Polynomial

variable {p : ℕ} {R : Type*} {r d e : ℝ}

section

variable [SeminormedCommRing R] {x : R} {f g : R[X]}

/-- Gauss depth at depth-radius `r` is at least `d`. -/
def DeepPoly (p : ℕ) (r : ℝ) (f : R[X]) (d : ℝ) : Prop :=
  ∀ i, Deep p (f.coeff i) (d - i * r)

lemma deepPoly_zero : DeepPoly p r (0 : R[X]) d := by
  intro i
  rw [coeff_zero]
  exact deep_zero

lemma Deep.deepPoly_C (hx : Deep p x d) : DeepPoly p r (C x) d := by
  intro i
  rw [coeff_C]
  split_ifs with h
  · subst i
    simpa using hx
  · exact deep_zero

lemma deepPoly_one [NormOneClass R] : DeepPoly p r (1 : R[X]) 0 := by
  rw [← C_1]
  exact deep_one.deepPoly_C

lemma deepPoly_X [NormOneClass R] : DeepPoly p r (X : R[X]) r := by
  intro i
  rw [coeff_X]
  split_ifs with h
  · subst i
    rw [Nat.cast_one, one_mul, sub_self]
    exact deep_one
  · exact deep_zero

lemma DeepPoly.neg (h : DeepPoly p r f d) : DeepPoly p r (-f) d := by
  intro i
  rw [coeff_neg]
  exact (h i).neg

lemma DeepPoly.mono [Fact p.Prime] (h : DeepPoly p r f d) (he : e ≤ d) :
    DeepPoly p r f e :=
  fun i => (h i).mono (by gcongr)

variable [IsUltrametricDist R]

lemma DeepPoly.add (h : DeepPoly p r f d) (h' : DeepPoly p r g d) :
    DeepPoly p r (f + g) d := by
  intro i
  rw [coeff_add]
  exact (h i).add (h' i)

lemma DeepPoly.sub (h : DeepPoly p r f d) (h' : DeepPoly p r g d) :
    DeepPoly p r (f - g) d := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

variable [Fact p.Prime]

lemma DeepPoly.mul (h : DeepPoly p r f d) (h' : DeepPoly p r g e) :
    DeepPoly p r (f * g) (d + e) := by
  intro i
  rw [coeff_mul]
  apply deep_sum
  intro x hx
  refine ((h x.1).mul (h' x.2)).mono ?_
  rw [← Finset.mem_antidiagonal.mp hx, Nat.cast_add]
  exact le_of_eq (by ring)

variable [NormOneClass R]

lemma DeepPoly.eval (h : DeepPoly p r f d) (hx : Deep p x r) : Deep p (f.eval x) d := by
  rw [eval_eq_sum_range]
  exact deep_sum fun i _ => by simpa using (h i).mul (hx.pow i)

lemma deepPoly_multiset_linear {s : Multiset R} (h : ∀ x ∈ s, Deep p x r) :
    DeepPoly p r (s.map (fun x => X - C x)).prod (s.card * r) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (deepPoly_one (R := R) (p := p) (r := r))
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]
    exact (deepPoly_X.sub (h x (Multiset.mem_cons_self _ _)).deepPoly_C).mul
      (ih fun y hy => h _ (Multiset.mem_cons_of_mem hy))

lemma deepPoly_of_roots [IsDomain R] (hs : f.Splits) (hm : f.Monic)
    (h : ∀ x, f.eval x = 0 → Deep p x r) :
    DeepPoly p r f (f.natDegree * r) := by
  rw [hs.natDegree_eq_card_roots]
  nth_rw 1 [hs.eq_prod_roots_of_monic hm]
  exact deepPoly_multiset_linear fun x hx => h x ((mem_roots hm.ne_zero).mp hx)

end

lemma DeepPoly.root [NormedCommRing R] [NormOneClass R] [NormMulClass R]
    [IsUltrametricDist R] [Fact p.Prime] {f : R[X]} {x : R}
    (h : DeepPoly p r f (f.natDegree * r)) (hm : f.Monic)
    (hx : f.eval x = 0) : Deep p x r := by
  by_cases h0 : x = 0
  · rw [h0]
    exact deep_zero
  obtain ⟨d, hd⟩ := exists_depth p h0
  rw [hd.deep_iff]
  by_contra! hlt
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hx
  have h' : Deep p (-(x ^ f.natDegree)) (f.natDegree * d + (r - d)) := by
    rw [← eq_neg_of_add_eq_zero_left hx]
    apply deep_sum
    intro i hi
    refine ((h i).mul (hd.deep.pow i)).mono ?_
    have hi' : (i : ℝ) + 1 ≤ f.natDegree := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    linarith only [mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr hlt.le)]
  have := h'.le (hd.shallow.pow _).neg
  linarith

end OAI.ArithmeticGeometry.Langlands

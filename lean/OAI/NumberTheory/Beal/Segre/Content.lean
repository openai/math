module

public import OAI.NumberTheory.Beal.Segre.Coefficients
public import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Algebra.Operations

namespace OAI.NumberTheory.Beal.Segre

open Submodule

variable {R : Type*} [CommRing R]

noncomputable section
variable {m n : ℕ}

private def cont {ι : Type*} (x : ι → R) : Submodule ℤ R :=
  span ℤ (Set.range x)

private theorem elt {ι : Type*} (x : ι → R) (i : ι) : x i ∈ cont x :=
  subset_span (Set.mem_range_self i)

private theorem cont_le {ι : Type*} {x : ι → R} {C : Submodule ℤ R}
    (h : ∀ i, x i ∈ C) : cont x ≤ C :=
  span_le.mpr (Set.range_subset_iff.mpr h)

private theorem cont_zero (x : Fin 0 → R) : cont x = 0 :=
  le_antisymm (cont_le fun i => Fin.elim0 i) bot_le

private theorem cont_succ (x : Fin (m+1) → R) :
    cont x = cont (Fin.tail x) + ℤ ∙ (x 0) := by
  rw [Submodule.add_eq_sup]
  apply le_antisymm
  · refine cont_le <| Fin.cases ?_ ?_
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact fun i => mem_sup_left (elt (Fin.tail x) i)
  · exact sup_le (cont_le fun i => elt x i.succ)
      ((span_singleton_le_iff_mem ..).mpr (elt x 0))

private def conv0 (x : Fin m → R) (y : Fin n → R) (k : ℕ) : R :=
  ∑ i : Fin m, ∑ j : Fin n,
    if (i : ℕ) + (j : ℕ) = k then x i * y j else 0

private theorem conv0_comm (x : Fin m → R) (y : Fin n → R) :
    conv0 x y = conv0 y x := by
  ext
  unfold conv0
  rw [Finset.sum_comm]
  simp [add_comm, mul_comm]

private theorem first_term (x : Fin (m+1) → R) (y : Fin (n+1) → R) :
    (ℤ ∙ (x 0)) * (ℤ ∙ (y 0)) ≤ cont (conv0 x y) := by
  have he : conv0 x y 0 = x 0*y 0 := by
    simp [conv0, Fin.sum_univ_succ]
  rw [span_mul_span, Set.singleton_mul_singleton, span_singleton_le_iff_mem, ← he]
  exact elt _ _

private theorem tail (x : Fin (m+1) → R) (y : Fin n → R) :
    cont (conv0 (Fin.tail x) y) ≤ cont (conv0 x y) + (ℤ ∙ (x 0)) * cont y := by
  refine cont_le fun k => ?_
  let c := ∑ j : Fin n, if (j:ℕ) = k+1 then x 0 * y j else 0
  have he : conv0 (Fin.tail x) y k = conv0 x y (k+1) - c := by
    unfold conv0
    rw [Fin.sum_univ_succ]
    simp [c, Fin.tail, add_right_comm _ 1]
  rw [he, Submodule.add_eq_sup]
  refine Submodule.sub_mem _ (mem_sup_left <| elt _ _) (mem_sup_right ?_)
  refine Submodule.sum_mem _ fun j _ => ?_
  split
  · exact mul_mem_mul (mem_span_singleton_self _) (elt _ _)
  · exact Submodule.zero_mem _

section
variable {S : Type*} [IdemCommSemiring S]

private theorem expand {a A A' : S} (h : A = A' + a) (k : ℕ) :
    A^(k+1) ≤ A'^(k+1) + a*A^k := by
  have h' : A' ≤ A := h ▸ le_self_add
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [pow_succ, show A^(k+1)*A = A^(k+1)*A' + a*A^(k+1) by rw [mul_comm a, ← mul_add, h]]
    apply add_le _ le_add_self
    refine (mul_le_mul_left ih _).trans ?_
    rw [add_mul, ← pow_succ, mul_assoc, pow_succ A]
    exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right h' _) _)

private theorem step {A A' B B' C a b : S}
    (hA : A = A' + a) (hB : B = B' + b) (hab : a*b ≤ C)
    (ihA : A'^(n+1+1)*B ≤ A'^(n+1)*(C+a*B))
    (ihB : A^(n+1)*B' ≤ A^n*(C+b*A)) :
    A^(n+1+1)*B ≤ A^(n+1)*C := by
  have ha : a ≤ A := hA ▸ le_add_self
  have h' : A' ≤ A := hA ▸ le_self_add
  have H : A^(n+1)*(a*B) ≤ A^(n+1)*C := by
    rw [hB, mul_add, mul_add]
    apply add_le _ (mul_le_mul_right hab _)
    rw [mul_left_comm]
    refine (mul_le_mul_right ihB a).trans ?_
    rw [mul_left_comm, pow_succ, mul_assoc]
    apply mul_le_mul_right
    rw [mul_add, ← mul_assoc _ b, mul_comm (a*b)]
    exact add_le (mul_le_mul_left ha _) (mul_le_mul_right hab _)
  refine (mul_le_mul_left (expand hA (n+1)) B).trans ?_
  rw [add_mul, mul_comm a, mul_assoc]
  apply add_le _ H
  refine ihA.trans ((mul_le_mul_left (pow_le_pow_left' h' (n+1)) _).trans ?_)
  rw [mul_add]
  exact add_le le_rfl H
end

private theorem extract (x : Fin m → R) (y : Fin n → R) :
    cont x ^ (n+1) * cont y ≤ cont x ^ n * cont (conv0 x y) := by
  induction m generalizing n with
  | zero =>
    rw [cont_zero x, pow_succ, mul_zero, zero_mul]
    exact bot_le
  | succ m ih =>
    induction n with
    | zero =>
      rw [cont_zero y, mul_zero]
      exact bot_le
    | succ n ih' =>
      apply step (cont_succ x) (cont_succ y) (first_term x y)
      · exact (ih _ _).trans (mul_le_mul_right (tail x y) _)
      · refine (ih' _).trans (mul_le_mul_right ?_ _)
        rw [conv0_comm, conv0_comm x y]
        exact tail y x

section
variable {S : Type*} [IdemCommSemiring S]

private theorem extract_all {A B C c D : S} {i j d : ℕ}
    (h : A^(n+1)*B ≤ A^n*C)
    (hA : A ≤ D) (hB : B ≤ D) (hC : c*C ≤ D)
    (h1 : 1 ≤ D) (hm : D*D ≤ D)
    (hd : d ≤ min (i-n) j) :
    c^d*(A^i*B^j) ≤ D := by
  induction d generalizing i j with
  | zero =>
    have hp (x : S) (hx : x ≤ D) (l : ℕ) : x^l ≤ D := by
      induction l with
      | zero => simpa only [pow_zero]
      | succ _ ih => rw [pow_succ]; exact (mul_le_mul' ih hx).trans hm
    rw [pow_zero, one_mul]
    exact (mul_le_mul' (hp _ hA i) (hp _ hB j)).trans hm
  | succ d ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    have hh := ih (i := n+u) (j := v) (by omega)
    rw [pow_add A] at hh
    rw [pow_succ c, pow_add A, pow_add B, pow_one, mul_mul_mul_comm _ (A^u)]
    refine (mul_le_mul_right (mul_le_mul_left h _) _).trans ?_
    refine le_of_eq_of_le ?_ ((mul_le_mul' hh hC).trans hm)
    ac_rfl

end

private theorem monomial (x : Fin n → R) (k : Fin n → ℕ) (t : Finset (Fin n)) :
    ∏ i ∈ t, (x i)^k i ∈ cont x ^ (∑ i ∈ t, k i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert i t h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, pow_add]
    exact mul_mem_mul (pow_mem_pow _ (elt _ _) _) ih

/-- If a subring contains the input coordinates and all coefficients
of their convolution paid at a bonus factor `r`, it contains each
monomial with many copies of that bonus. -/
public theorem synthesize (D : Subring R) (x : Bool × Fin n → R)
    (hx : ∀ i, x i ∈ D) (r : R) (hc : ∀ i : Fin (2*n-1), r * coeff x i ∈ D)
    (k : Bool × Fin n → ℕ) {d : ℕ}
    (hd : d ≤ min ((∑ i, k (false,i))-n) (∑ i, k (true,i))) :
    r^d * ∏ i, (x i)^k i ∈ D := by
  let f (b : Bool) (i : Fin n) := x (b, i)
  let D' := AddSubgroup.toIntSubmodule D.toAddSubgroup
  have hA (b) : cont (f b) ≤ D' := cont_le fun i => hx (b, i)
  have hC : (ℤ ∙ r) * cont (coeff x) ≤ D' := by
    rw [cont, span_mul_span, span_le]
    rintro t ⟨s, hs, _, ⟨i,rfl⟩, rfl⟩
    have hs' : s = r := hs
    subst s
    change r * coeff x i ∈ D
    rcases lt_or_ge i (2*n-1) with hi | hi
    · exact hc ⟨i,hi⟩
    · rw [coeff_of_ge _ hi, mul_zero]
      exact D.zero_mem
  rw [Fintype.prod_prod_type, Fintype.prod_bool, mul_comm (∏ i, _)]
  apply extract_all (extract (f false) (f true)) (hA _) (hA _) hC
      (Submodule.one_le.mpr D.one_mem)
      (Submodule.mul_le.mpr fun _ ha _ hb => D.mul_mem ha hb) hd
  exact mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _)
    (mul_mem_mul (monomial _ _ _) (monomial _ _ _))

end
end OAI.NumberTheory.Beal.Segre

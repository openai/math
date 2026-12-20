module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Peel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spectral

/-!
# Trace corollaries

We use a graded generating polynomial. The coefficient of X gives
the list of eigenvalues of degree-one factors (with multiplicity),
by taking moments. If the number of those factors is the degree bound
(e.g., below, 2 dim in the AV case), there can be no more factors; then
the top coefficient gives a determinant formula.
-/

noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry Module Function
open scoped TensorProduct

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction

universe u

variable {k E : Type} [Field k] [Field E] {H : Coh.{u} k E}
variable {A B : AGp (Sp k)}

open Polynomial

private def series (s : Multiset (ℕ × E)) (n : ℕ) : E[X] :=
  (s.map fun z => 1 + C (z.2 ^ n) * X ^ z.1).prod

private lemma low (s : Multiset (ℕ × E)) (hs : ∀ z ∈ s, 0 < z.1) (n : ℕ) :
    (series s n).coeff 0 = 1 ∧
    (series s n).coeff 1 = ((s.filter (·.1 = 1)).map fun z => z.2^n).sum := by
  unfold series
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons z s ih =>
    obtain ⟨hz,hs⟩ := Multiset.forall_mem_cons.mp hs
    obtain ⟨h0,h1⟩ := ih hs
    rw [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, mul_assoc, mul_comm (X ^ _)]
    simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow', h0, h1]
    rw [ite_eq_right (by omega), mul_zero, add_zero]
    refine ⟨rfl,?_⟩
    by_cases h : z.1 = 1
    · rw [ite_eq_left (by omega), show 1 - z.1 = 0 by omega, h0, mul_one,
        Multiset.filter_cons, ite_eq_left h, Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons, add_comm]
    · rw [ite_eq_right (by omega), mul_zero, add_zero, Multiset.filter_cons, ite_eq_right h, zero_add]


private lemma high (s : Multiset (ℕ × E)) (hs : ∀ z ∈ s, 0 < z.1) (n : ℕ) :
    (series s n).natDegree ≤ (s.map Prod.fst).sum ∧
    (series s n).coeff (s.map Prod.fst).sum = (s.map fun z => z.2^n).prod := by
  unfold series
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨hz,hs⟩ := Multiset.forall_mem_cons.mp hs
    obtain ⟨hd,hc⟩ := ih hs
    have h : (1 + C (z.2^n) * X ^ z.1).natDegree ≤ z.1 := by compute_degree!
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add h hd),?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le h hd, hc, coeff_add, coeff_C_mul_X_pow, coeff_one,
      ite_eq_left rfl, ite_eq_right hz.ne', zero_add]


variable {N : ℕ} {F : Op H A.alg}

private structure Expansion (F : Op H A.alg) (N : ℕ) (s : Multiset (ℕ × E)) : Prop where
  good : ∀ z ∈ s, Odd z.1 ∧ (F.act z.1).HasEigenvalue z.2
  eq (n : ℕ) : series s n =
    ∑ i ∈ Finset.range (N+1), C (LinearMap.trace E _ (F.act i ^ n)) * X ^ i
  bounded : Bounded H A.alg N

private lemma Theory.expansion [CharZero E] [IsAlgClosed E] (T : Theory H)
    (a : A.Good) (F : Op H A.alg) (b : Bounded H A.alg N) :
    ∃ s, Expansion F N s := by
  obtain ⟨s,hs,he⟩ := T.product a F b
  refine ⟨s,hs,fun n => ?_,b⟩
  refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0:E)).infinite_compl.mono ?_)
  intro t ht
  rw [Set.mem_ofPred]
  simp only [series, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_add,
    eval_one, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
  have hne : t ≠ 0 := ht
  simpa only [Units.val_mk0 hne, mul_comm] using! (he n (Units.mk0 t hne)).symm


namespace Expansion
variable {s : Multiset (ℕ × E)} (h : Expansion F N s)
include h

private lemma pos : ∀ z ∈ s, 0 < z.1 :=
  fun z hz => (h.good z hz).1.pos

private lemma trace_coeff (n i : ℕ) :
    (series s n).coeff i = LinearMap.trace E _ (F.act i ^ n) := by
  rw [h.eq, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hi
    rw [Finset.mem_range] at hi
    have := h.bounded.van i (by omega)
    rw [Subsingleton.elim (F.act i ^ n) 0, map_zero]

private lemma sum_le : (s.map Prod.fst).sum ≤ N := by
  by_contra! w
  have := h.bounded.van _ (Or.inr (Int.ofNat_lt.mpr w))
  have g := (high s h.pos 0).2
  rw [h.trace_coeff, Subsingleton.elim (_ ^ 0) 0, map_zero] at g
  simp at g


variable [CharZero E] [IsAlgClosed E]

open SpecCycle in
private lemma roots [Module.Finite E (H.g A.alg 1)] :
    (F.act 1).charpoly.roots = (s.filter (·.1 = 1)).map Prod.snd := by
  let t := (s.filter (·.1 = 1)).map Prod.snd
  change _ = t
  rw [← roots_multiset_prod_X_sub_C t]
  classical
  refine Multiset.ext.mpr fun z => ?_
  rw [count_roots, count_roots, ← Int.natCast_inj, ← coeff_specCycle, ← coeff_rootCycle]
  congr 2
  apply moment_ext
  intro n
  rw [moment_specCycle, rootCycle, roots_multiset_prod_X_sub_C, map_multiset_sum]
  have e := (low s h.pos n).2
  rw [h.trace_coeff,Nat.cast_one] at e
  simpa only [ t, Multiset.map_map, Function.comp_def, moment_eAtom]
    using e

end Expansion

omit [Field E] in
private lemma card_le (s : Multiset (ℕ × E)) (hs : ∀ z ∈ s, 0 < z.1) :
    s.card ≤ (s.map Prod.fst).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨hz,hs⟩ := Multiset.forall_mem_cons.mp hs
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact Nat.add_le_add hz (ih hs)

variable [CharZero E] [IsAlgClosed E]

public lemma Theory.top [Module.Finite E (H.g A.alg 1)] (T : Theory H)
    (a : A.Good) (F : Op H A.alg) (b : Bounded H A.alg N)
    (rk : finrank E (H.g A.alg 1) = N) :
    LinearMap.trace E _ (F.act N) = (F.act 1).det := by
  obtain ⟨s,h⟩ := T.expansion a F b
  rw [← LinearMap.charpoly_natDegree (F.act 1), (IsAlgClosed.splits _).natDegree_eq_card_roots,
    h.roots, Multiset.card_map] at rk
  have hd := card_le s h.pos
  have hf := Multiset.filter_le (·.1 = 1) s
  have hn := (rk.symm.le.trans (Multiset.card_le_card hf)).trans hd
  have hf' := Multiset.eq_of_le_of_card_le hf ((hd.trans h.sum_le).trans rk.symm.le)
  have det : (F.act 1).det = (s.map Prod.snd).prod := by
    simpa [h.roots,hf'] using Spectral.det_aeval (F.act 1) X
  rw [det]
  have e := (high s h.pos 1).2
  rw [h.sum_le.antisymm hn, h.trace_coeff] at e
  simpa only [pow_one] using e


public lemma Theory.signed [Module.Finite E (H.g A.alg 1)] (T : Theory H)
    (a : A.Good) (F : Op H A.alg) (b : Bounded H A.alg N) :
    ∃ t : Multiset E, (F.act 1).charpoly.roots ≤ t ∧
      (∀ z ∈ t, ∃ i : ℕ, 0 < i ∧ (F.act i).HasEigenvalue z) ∧
      ∀ n : ℕ, ∑ i ∈ Finset.range (N+1), (-1)^i * LinearMap.trace E _ (F.act i ^ n) =
        (t.map fun z => 1 - z^n).prod := by
  obtain ⟨s,h⟩ := T.expansion a F b
  rw [h.roots]
  refine ⟨s.map Prod.snd, Multiset.map_le_map (Multiset.filter_le _ _), ?_, fun n => ?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hw
    exact ⟨_,h.pos z hz,(h.good z hz).2⟩
  · have e := congrArg (Polynomial.eval (-1)) (h.eq n)
    simp only [series, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_add,
      eval_one, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at e
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => mul_comm _ _)) (e.symm.trans ?_)
    rw [Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun z hz => ?_)
    rw [(h.good z hz).1.neg_one_pow, mul_neg_one, ← sub_eq_add_neg]
    rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf

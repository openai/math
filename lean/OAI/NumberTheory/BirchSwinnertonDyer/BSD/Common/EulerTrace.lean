module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Traces of powers and roots of characteristic polynomials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Polynomial

section Linear

variable {k V : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (f : Module.End k V)

theorem det_aeval (p : k[X]) :
    LinearMap.det (aeval f p) =
      (f.charpoly.roots.map (fun x => p.eval x)).prod := by
  let P (q : k[X]) :=
    LinearMap.det (aeval f q) = (f.charpoly.roots.map (fun x => q.eval x)).prod
  have s := IsAlgClosed.splits f.charpoly
  have m {q r} (h : P q) (h' : P r) : P (q * r) := by
    unfold P at *
    simp only [map_mul, h, h', eval_mul, Multiset.prod_map_mul]
  have c (a : k) : P (C a) := by
    unfold P
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.det_smul, map_one, mul_one]
    simp only [eval_C, Multiset.map_const', Multiset.prod_replicate,
      ← s.natDegree_eq_card_roots, f.charpoly_natDegree]
  have l (a : k) : P (C a - X) := by
    unfold P
    simp only [map_sub, aeval_C, aeval_X, ← LinearMap.eval_charpoly,
      s.eval_eq_prod_roots, f.charpoly_monic.leadingCoeff, one_mul, eval_sub, eval_C, eval_X]
  change P p
  have hp := IsAlgClosed.splits p
  induction hp using Submonoid.closure_induction with
  | mem q h =>
    rcases h with (⟨a, rfl⟩|⟨a, rfl⟩)
    · exact c a
    · rw [show X + C a = C (-1) * (C (-a) - X) by simp]
      exact m (c _) (l _)
  | one => simpa using c 1
  | mul _ _ _ _ i j => exact m i j

theorem roots_charpoly_aeval (p : k[X]) :
    (aeval f p).charpoly.roots = f.charpoly.roots.map (fun x => p.eval x) := by
  have e : (aeval f p).charpoly =
      ((f.charpoly.roots.map (fun x => p.eval x)).map (fun a => X - C a)).prod := by
    apply Polynomial.funext; intro t
    rw [LinearMap.eval_charpoly, ← aeval_C, ← map_sub, det_aeval,
      eval_multiset_prod]
    simp only [eval_sub, eval_C, eval_X, Multiset.map_map, Function.comp_def]
  rw [e, roots_multiset_prod_X_sub_C]

theorem roots_charpoly_pow (n : ℕ) :
    (f ^ n).charpoly.roots = f.charpoly.roots.map (· ^ n) := by
  simpa using roots_charpoly_aeval f (X ^ n)

theorem trace_pow (n : ℕ) :
    LinearMap.trace k V (f ^ n) = (f.charpoly.roots.map (· ^ n)).sum := by
  rw [← roots_charpoly_pow]
  exact Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)

end Linear

theorem Euler.tr_eq_trace {ι : Type*} {E : Euler ι} {v : ι}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : Module.End ℂ V} (h : E v = f.charpoly) (n : ℕ) :
    E.tr v n = LinearMap.trace ℂ V (f ^ n) := by
  rw [tr, h, trace_pow]


section PowerSums

variable {k : Type*} [Field k] [CharZero k]

theorem eq_of_power_sums {s t : Multiset k}
    (h : ∀ n : ℕ, (s.map (· ^ n)).sum = (t.map (· ^ n)).sum) :
    s = t := by
  classical
  have h' (p : k[X]) :
      (s.map (p.eval ·)).sum = (t.map (p.eval ·)).sum := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, Multiset.sum_map_add, hp, hq]
    | monomial n a => simp only [eval_monomial, Multiset.sum_map_mul_left, h]
  ext x
  let I := (s+t).toFinset.erase x
  let p := ∏ y ∈ I, (X - C y)
  have hp : p.eval x ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun _ hy =>
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
  have H (u : Multiset k) (hu : ∀ y ∈ u, y ∈ s+t) :
      (u.map (p.eval ·)).sum = u.count x * p.eval x := by
    induction u using Multiset.induction_on with
    | empty => simp
    | @cons y u ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih (by aesop)]
      by_cases e : y = x
      · simp [e, add_mul, add_comm]
      · have py : p.eval y = 0 := by
          simp only [p, eval_prod, eval_sub, eval_X, eval_C]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr
            ⟨e, Multiset.mem_toFinset.mpr (hu y (by simp))⟩) (sub_self y)
        rw [py, zero_add, Multiset.count_cons_of_ne (Ne.symm e)]
  apply (Nat.cast_inj (R := k)).mp
  apply mul_right_cancel₀ hp
  rw [← H s (by simp +contextual), ← H t (by simp +contextual), h']

theorem polynomial_eq_of_power_sums [IsAlgClosed k] {p q : k[X]} (hp : p.Monic) (hq : q.Monic)
    (h : ∀ n : ℕ, (p.roots.map (· ^ n)).sum = (q.roots.map (· ^ n)).sum) :
    p = q := by
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp,
      (IsAlgClosed.splits q).eq_prod_roots_of_monic hq, eq_of_power_sums h]

theorem charpoly_eq_of_trace_pow [IsAlgClosed k]
    {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {f : Module.End k V} {g : Module.End k W}
    (h : ∀ n : ℕ, LinearMap.trace k V (f ^ n) = LinearMap.trace k W (g ^ n)) :
    f.charpoly = g.charpoly := by
  apply polynomial_eq_of_power_sums f.charpoly_monic g.charpoly_monic
  simpa only [trace_pow] using h

end PowerSums
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

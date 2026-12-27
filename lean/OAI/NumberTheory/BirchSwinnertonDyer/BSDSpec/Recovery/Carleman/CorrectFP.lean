module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Polynomial-time correction lemmas

For the recovery algorithms. The prime power index `d` here is **unary**.
For example, we can decode prime powers by seeking pairs `p, k` both bounded
by `d`. For the Möbius corrections we solve a triangular system (on exponent
indices), so do not need any algorithmic number theory about Möbius values.
For approximate computation here: evaluate tests against formal correction
residues (no need to find coincident poles).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open FP

variable {X : Type} [Code X] {d H N : X → ℕ}
variable {t : X → ℕ → ℤ}

private def pairOK (n p k : ℕ) : Prop :=
  p.Prime ∧ 0 < k ∧ capPow (n+1) p k = n

private lemma pairOK_iff (n p k : ℕ) : pairOK n p k ↔ p.Prime ∧ 0 < k ∧ p^k = n := by
  have : min (n+1) (p^k) = n ↔ p^k = n := by omega
  simp only [pairOK, capPow, this]

private def candidates (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n+1)).flatMap fun p => (List.range (n+1)).map fun k => (p,k)

private def decode (n : ℕ) : ℕ × ℕ :=
  seek (0,0) (candidates n) fun b => pairOK n b.1 b.2

private lemma decode_eq (n : ℕ) : decode n = (base n, expo n) := by
  by_cases h : IsPrimePow n
  · have hex : ∃ b ∈ candidates n, pairOK n b.1 b.2 := by
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
      refine ⟨(p,k), ?_, (pairOK_iff ..).mpr ⟨hp, hk, rfl⟩⟩
      have hp' := Nat.le_self_pow hk.ne' p
      have hk' : k < p^k := Nat.lt_pow_self hp.one_lt
      simp [candidates, hp', hk'.le]
    have hgood : pairOK n (decode n).1 (decode n).2 :=
      (seek_spec (p := fun b => pairOK n b.1 b.2) (0,0) hex).2
    generalize decode n = b at *
    obtain ⟨hp, hk, e⟩ := (pairOK_iff ..).mp hgood
    rw [← e, base_pow hp hk, expo_pow hp hk]
  · have bad (p k : ℕ) : ¬ pairOK n p k := by
      intro e
      exact h ((isPrimePow_nat_iff n).mpr ⟨p, k, (pairOK_iff ..).mp e⟩)
    simp [decode, seek, bad, base, expo, h]

private lemma pair_F (hd : F d) : F (fun x => (base (d x), expo (d x))) := by
  simp_rw [← decode_eq]
  unfold decode candidates pairOK
  with_reducible_and_instances fun_prop

@[fun_prop] lemma base_F (hd : F d) : F (fun x => base (d x)) :=
  (pair_F hd).fst

@[fun_prop] lemma expo_F (hd : F d) : F (fun x => expo (d x)) :=
  (pair_F hd).snd

@[fun_prop] lemma pp_F (hd : F d) : F (fun x => IsPrimePow (d x)) := by
  have hc : F (fun x => 0 < expo (d x)) := by
    with_reducible_and_instances fun_prop
  apply hc.congr
  intro x
  generalize d x = n
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
    simp [h, expo_pow hp hk, hk]
  · simp [expo, h]

/-! Solve for the Möbius numerator via the debt identity. -/

private def incidence (i j : ℕ) : ℤ :=
  if j ≤ i ∧ j ∣ i then 1 else 0

private lemma incidence_sum {i k : ℕ} (hi : i ≤ k) (v : ℕ → ℤ) :
    (∑ j ∈ Finset.range (k+1), incidence i j * v j) =
      if i = 0 then v 0 else ∑ j ∈ i.divisors, v j := by
  by_cases hiz : i = 0
  · subst i
    simp [incidence]
  rw [ite_eq_right hiz]
  have he : (Finset.range (k+1)).filter (fun j => j ≤ i ∧ j ∣ i) = i.divisors := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2.2, hiz⟩, fun h => by
      have hj := Nat.le_of_dvd (Nat.pos_of_ne_zero hiz) h.1
      exact ⟨by omega, hj, h.1⟩⟩
  simp only [incidence, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, he]

private def rhs (t : ℕ → ℤ) (n i : ℕ) : ℤ :=
  if i = 0 then 0 else t (capPow n (base n) i)

private lemma solve {k : ℕ} (x y : ℕ → ℤ)
    (h : ∀ i ≤ k, (∑ j ∈ Finset.range (k+1), incidence i j * x j) = y i) :
    x k = ∑ j ∈ Finset.range (k+1), invN (k+1) incidence k j * y j := by
  let A := matN (k+1) incidence
  have hu : IsUnit A.det := by
    rw [A.det_of_isLowerTriangular]
    · simp [A, incidence]
    · intro i j h
      have : ¬ j.val ≤ i.val := not_le.mpr h
      simp [A, incidence, this]
  have he : A.mulVec (fun i => x i) = fun i : Fin (k+1) => y i := by
    funext i
    change (∑ j : Fin (k+1), incidence i j * x j) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => incidence i j * x j)]
    exact h i (by omega)
  have hw := congrArg (A⁻¹).mulVec he
  rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul hu, Matrix.one_mulVec] at hw
  change x (Fin.last k) = _
  rw [congrFun hw (Fin.last k)]
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin (k+1), A⁻¹ (Fin.last k) j * y j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [invN, entryN, dite_eq_left (Nat.lt_succ_self k), dite_eq_left j.isLt]
  rfl

private lemma due_solve (t : ℕ → ℤ) (n : ℕ) :
    due t n = ∑ j ∈ Finset.range (expo n + 1),
      invN (expo n + 1) incidence (expo n) j * rhs t n j := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [expo_pow hp hk]
    apply solve (fun i => due t (p^i))
    intro i hi
    rw [incidence_sum hi, rhs]
    split
    · simp only [pow_zero, due_zero not_isPrimePow_one]
    rename_i hi'
    have hip := Nat.pos_of_ne_zero hi'
    rw [base_pow hp hk, capPow, min_eq_right (Nat.pow_le_pow_right hp.pos hi),
      ← debt_exact (t := t) (pp hp hip) (Nat.lt_succ_self _), debt,
      expo_pow hp hip, base_pow hp hip]
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Nat.le_of_dvd hip (Nat.mem_divisors.mp hj).1
    rw [ite_eq_left (Nat.lt_succ_of_le (Nat.pow_le_pow_right hp.pos hji))]
  · simp [due_zero hn, expo, hn, rhs]

@[fun_prop] lemma due_F (ht : F (fun x : X × ℕ => t x.1 x.2)) (hd : F d) :
    F (fun x => due (t x) (d x)) := by
  simp_rw [due_solve]
  unfold incidence rhs
  with_reducible_and_instances fun_prop

@[fun_prop] lemma a_F (ht : F (fun x : X × ℕ => t x.1 x.2)) (hd : F d) :
    F (fun x => a (t x) (d x)) := by
  unfold a
  with_reducible_and_instances fun_prop

private lemma debt_range (t : ℕ → ℤ) (N n : ℕ) :
    debt t N n = if expo n = 0 then 0 else
      ∑ j ∈ Finset.range (expo n + 1), incidence (expo n) j *
        (if capPow n (base n) j < N then due t (capPow n (base n) j) else 0) := by
  unfold debt
  split
  · rename_i e; simp [e]
  rename_i e
  rw [incidence_sum le_rfl, ite_eq_right e]
  apply Finset.sum_congr rfl
  intro j hj
  rw [capPow, min_eq_right (divisor_pow_le hj)]

@[fun_prop] lemma debt_F (ht : F (fun x : X × ℕ => t x.1 x.2)) (hN : F N) (hd : F d) :
    F (fun x => debt (t x) (N x) (d x)) := by
  simp_rw [debt_range]
  unfold incidence
  with_reducible_and_instances fun_prop

/-! Approximate computation. -/

open Complex

@[fun_prop] lemma site_AC {k : X → ℤ} (hd : F d) (hk : F k) :
    AC (fun x => site (d x) (k x)) := by
  have h (n : ℕ) : (Real.log n : ℂ)⁻¹ = invClip 1 (Real.log n : ℂ) := by
    by_cases hn : 1 < n
    · refine (invClip_eq ?_).symm
      rw [norm_real, Real.norm_of_nonneg (rate_pos hn).le]
      simpa [ulp] using rate_lb hn
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
  simp_rw [site, div_eq_mul_inv, h]
  with_reducible_and_instances fun_prop

private lemma reindex (M : ℕ) (g : ℤ → ℂ) :
    (∑ k ∈ Finset.Icc (-(M : ℤ)^3) ((M:ℤ)^3), g k) =
      ∑ i ∈ Finset.range (2*M^3+1), g (i - (M:ℤ)^3) := by
  rw [← Nat.cast_pow]
  generalize M^3 = n
  symm
  refine Finset.sum_nbij' (fun i => (i:ℤ) - n) (fun k => (k+n).toNat) ?_ ?_ ?_ ?_ fun _ _ => rfl
    <;> simp only [Finset.mem_range, Finset.mem_Icc]
    <;> omega

lemma evalSum_ringPoles_AC {f : X → ℂ → ℂ}
    (ht : F (fun x : X × ℕ => t x.1 x.2))
    (hH : F H) (hN : F N)
    (hf : AC (fun x : X × ℕ × ℤ => f x.1 (site x.2.1 x.2.2))) :
    AC (fun x => evalSum (ringPoles (t x) (H x) (N x)) (f x)) := by
  simp_rw [evalSum_ringPoles, reindex]
  apply AF.sum_range hN
  apply AF.sum_range
  · with_reducible_and_instances fun_prop
  apply AF.mul
  · with_reducible_and_instances fun_prop
  · exact hf.comp (u := fun y : (X × ℕ) × ℕ => (y.1.1, y.1.2, y.2 - (H y.1.1 : ℤ)^3))
      (by with_reducible_and_instances fun_prop)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

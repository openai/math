module

public import OAI.ArithmeticGeometry.Langlands.Pack.Arithmetic

/-!
# Degree compression identity for power sums

For a sum of powers with d roots, any product of moments belongs to
the rational span of products of length ≤ d. Here we prove the case
of powers of a single moment, packaged with a filtration. The proof
tracks the distinct-index sums `distinct k` of a list `k` of exponents.
Multiplication by a moment either adds a new index or by a collision
merges two exponents.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.PowerSum

open Finset Classical

variable {L : Type} [Field L] {d n : ℕ}

def term (r : ℚ) (a : Fin d → L) (k : Fin n → ℕ) (f : Fin n → Fin d) :=
  ∏ i, (r : L) * a (f i) ^ (k i+1)

def distinct (r : ℚ) (a : Fin d → L) (k : Fin n → ℕ) :=
  ∑ f, if Function.Injective f then term r a k f else 0

def bumpAt (k : Fin n → ℕ) (j : ℕ) (i : Fin n) (l : Fin n) :=
  k l + if i = l then j+1 else 0

variable (r : ℚ) (a : Fin d → L)

theorem term_cons (j : ℕ) (k : Fin n → ℕ) (x : Fin d) (f : Fin n → Fin d) :
    term r a (Fin.cons j k) (Fin.cons x f) =
      ((r : L) * a x ^ (j+1)) * term r a k f := by
  simp [term, Fin.prod_univ_succ]

theorem term_bump (j : ℕ) (k : Fin n → ℕ) (f : Fin n → Fin d) (i : Fin n) :
    term r a (bumpAt k j i) f =
      a (f i) ^ (j+1) * term r a k f := by
  have h (l) : (r : L) * a (f l) ^ (bumpAt k j i l + 1) =
      (if i = l then a (f i) ^ (j+1) else 1) * ((r : L) * a (f l) ^ (k l+1)) := by
    unfold bumpAt
    split
    · subst l; rw [add_right_comm, pow_add]; ring
    · simp
  simp only [term,h,prod_mul_distrib]
  simp

theorem distinct_zero (k : Fin 0 → ℕ) : distinct r a k = 1 := by
  have hin (f : Fin 0 → Fin d) : Function.Injective f := fun i ↦ i.elim0
  simp [distinct, hin, term]

theorem distinct_gt (hn : d < n) (k : Fin n → ℕ) : distinct r a k = 0 := by
  unfold distinct
  apply sum_eq_zero
  intro f _
  exact ite_eq_right fun h ↦ hn.not_ge (by simpa using Fintype.card_le_of_injective f h)

def moment (j : ℕ) := (r : L) * ∑ i, a i ^ (j+1)

theorem recur (j : ℕ) (k : Fin n → ℕ) :
    moment r a j * distinct r a k =
      distinct r a (Fin.cons j k) + ∑ i, (r : L) * distinct r a (bumpAt k j i) := by
  unfold distinct
  -- expand into sums indexed by f
  conv_rhs =>
    lhs
    rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type_right]
  conv_rhs =>
    rhs
    simp only [mul_sum]
    rw [sum_comm]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  have co (x) : Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin d) (x,f) = Fin.cons x f := rfl
  simp only [co, Fin.cons_injective_iff, term_cons, term_bump]
  by_cases hf : Function.Injective f
  · simp only [hf, ite_true, and_true]
    rw [moment, mul_sum, sum_mul, ← sum_filter]
    conv_lhs =>
      rw [← sum_filter_not_add_sum_filter univ (· ∈ Set.range f)]
    congr 1
    symm
    apply sum_bij (fun i _ ↦ f i)
    · exact fun i _ ↦ mem_filter.mpr ⟨mem_univ _,i,rfl⟩
    · exact fun _ _ _ _ ↦ fun e ↦ hf e
    · intro x hx
      obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
      exact ⟨i,mem_univ _,hi⟩
    · intro _ _; ring
  · simp [hf]

theorem compress [CharZero L] (G : ℕ → Submodule ℚ L)
    (mono : Monotone G) (one : 1 ∈ G 0)
    (raise : ∀ j n x, x ∈ G n → moment r a j * x ∈ G (n+1))
    (j m : ℕ) : moment r a j ^ m ∈ G d := by
  have scale (n : ℕ) (x : L) (h : x ∈ G n) : (r : L) * x ∈ G n :=
    by simpa [Rat.smul_def] using (G n).smul_mem r h
  have step {n} (k : Fin n → ℕ) : distinct r a k ∈ G n := by
    induction n with
    | zero => rw [distinct_zero]; exact one
    | succ n ih =>
      obtain ⟨⟨j,k⟩,rfl⟩ := (Fin.consEquiv _).surjective k
      change distinct r a (Fin.cons j k) ∈ _
      rw [eq_sub_iff_add_eq.mpr (recur r a j k).symm]
      exact Submodule.sub_mem _ (raise _ _ _ (ih k)) (Submodule.sum_mem _ fun i _ ↦
        mono (Nat.le_succ n) (scale _ _ (ih _)))
  suffices aux : ∀ {n} (k : Fin n → ℕ), moment r a j ^ m * distinct r a k ∈ G d by
    simpa only [distinct_zero, mul_one] using aux (n := 0) (fun _ ↦ 0)

  induction m with
  | zero =>
    intro n k
    rw [pow_zero, one_mul]
    rcases le_or_gt n d with le|gt
    · exact mono le (step k)
    · rw [distinct_gt r a gt]
      exact Submodule.zero_mem _
  | succ m ih =>
    intro n k
    rw [pow_succ, mul_assoc, recur, mul_add, mul_sum]
    apply Submodule.add_mem _ (ih _) (Submodule.sum_mem _ fun i _ ↦ ?_)
    rw [mul_left_comm]
    exact scale _ _ (ih _)

public theorem bounded {K : Type} [Field K] [CharZero K]
    {s : Seq K} (h : PowerSum s) (p : Nat.Primes)
    (G : ℕ → Submodule ℚ K) (mono : Monotone G) (one : 1 ∈ G 0)
    (raise : ∀ j : ℕ, 0 < j → ∀ n x, x ∈ G n → s p j * x ∈ G (n+1)) :
    ∃ d : ℕ, ∀ j : ℕ, 0 < j → ∀ m : ℕ, s p j ^ m ∈ G d := by
  obtain ⟨L,_,f,d,a,r,he⟩ := h p
  let : CharZero L := ⟨fun m n e ↦ by
    rw [← map_natCast f m, ← map_natCast f n] at e
    exact_mod_cast f.injective e⟩
  let g : K →ₐ[ℚ] L := { f with commutes' := fun q ↦ map_ratCast f q }
  have e (j) : g (s p (j+1)) = moment r a j := he _ (Nat.succ_pos _)
  refine ⟨d, ?_⟩
  rintro (_|j) hj m
  · omega
  suffices h : g (s p (j+1) ^ m) ∈ (G d).map g.toLinearMap by
    obtain ⟨x,hx,ex⟩ := h
    exact g.injective ex ▸ hx
  rw [map_pow, e]
  apply compress r a (fun n ↦ (G n).map g.toLinearMap) _ _ _
  · exact fun _ _ le ↦ Submodule.map_mono (mono le)
  · exact ⟨_,one,map_one g⟩
  · rintro k n _ ⟨x,hx,rfl⟩
    rw [← e]
    exact ⟨_,raise (k+1) (Nat.succ_pos k) _ _ hx,map_mul g ..⟩

end OAI.ArithmeticGeometry.Langlands.Pack.PowerSum

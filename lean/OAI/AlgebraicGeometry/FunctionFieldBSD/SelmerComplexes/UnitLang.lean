module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic

/-!
# Surjectivity of Lang on complete local units
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

open PowerSeries

section
variable {K : Type*} [Field K] [IsAlgClosed K]

open Polynomial in
private lemma artin {q : ℕ} (hq : 1 < q) (a b : K) (ha : a ≠ 0) :
    ∃ x : K, x^q = x*a+b ∧ x ≠ 0 := by
  by_cases hb : b = 0
  · obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a (show 0 < q-1 by omega)
    refine ⟨x, by rw [hb, add_zero, ← hx, ← pow_succ', Nat.sub_add_cancel hq.le], ?_⟩
    rintro rfl
    exact ha (hx.symm.trans (zero_pow (by omega)))
  let f := Polynomial.X ^ q - Polynomial.C a * Polynomial.X - Polynomial.C b
  have e : f.degree ≠ 0 := by
    have e' : (Polynomial.X ^ q - Polynomial.C a * Polynomial.X).degree = (q : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
      rw [degree_X_pow, degree_C_mul ha, degree_X]
      exact_mod_cast hq
    unfold f
    rw [degree_sub_eq_left_of_degree_lt, e']
    · exact_mod_cast (by omega : q ≠ 0)
    rw [e', degree_C hb]
    exact_mod_cast (by omega : 0 < q)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero K f e
  have hx : x^q = x*a+b := by
    simpa [f, sub_sub, sub_eq_zero, mul_comm a] using hx
  refine ⟨x,hx,?_⟩
  rintro rfl
  exact hb (by simpa [zero_pow (by omega : q ≠ 0)] using hx.symm)

private lemma solve {q : ℕ} (hq : 1 < q) (x : PowerSeries K)
    (hx : coeff 0 x ≠ 0) :
    ∃ y : PowerSeries K, (∀ n, coeff n y ^ q = coeff n (y*x)) ∧ coeff 0 y ≠ 0 := by
  choose w hw hw' using fun b => artin hq _ b hx
  let step (n : ℕ) (c : ∀ i : ℕ, i < n → K) :=
    w (∑ i ∈ Finset.range n, (if h : i < n then c i h else 0) * coeff (n-i) x)
  let c (n : ℕ) := Nat.strongRecOn (motive := fun _ => K) n step
  have e (n : ℕ) : c n = w (∑ i ∈ Finset.range n, c i * coeff (n-i) x) := by
    refine (Nat.strongRecOn_eq step n).trans (congrArg w (Finset.sum_congr rfl ?_))
    intro i hi
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  refine ⟨mk c, fun n => ?_, by rw [coeff_mk, e]; apply hw'⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [Nat.sub_self, coeff_mk]
  rw [e n, hw, add_comm]

end

open La

variable (p : ℕ) [hp : Fact p.Prime]

lemma iterate_a (n : ℕ) (x : LaurentSeries (k p)) :
    (Lequiv (ak p))^[n] x = Lmap (iterateFrobenius _ p n) x := by
  induction n with
  | zero =>
    ext; simp [coeff_Lmap]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    rw [coeff_Lequiv, coeff_Lmap, coeff_Lmap, iterateFrobenius_def, iterateFrobenius_def,
      pow_succ, pow_mul]
    rfl

lemma unit_lang_a (n : ℕ) (hn : 0 < n) (x : LaurentSeries (k p)) (hx : x ≠ 0)
    (ho : x.order = 0) :
    ∃ z : LaurentSeries (k p), z ≠ 0 ∧ z.order = 0 ∧
      (Lequiv (ak p))^[n] z = z * x := by
  have xx := x.single_order_mul_powerSeriesPart
  rw [ho, HahnSeries.single_zero_one, one_mul] at xx
  obtain ⟨y,e,hy⟩ := solve (one_lt_pow₀ hp.out.one_lt hn.ne') x.powerSeriesPart (by
    rw [LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, Ne,
      HahnSeries.coeff_order_eq_zero]; exact hx)
  have h : map (iterateFrobenius _ p n) y = y * x.powerSeriesPart := by
    ext; rw [coeff_map, iterateFrobenius_def, e]
  let t : LaurentSeries (k p) := y
  have ht : t ≠ 0 := by
    rw [← LaurentSeries.coeff_coe_powerSeries] at hy
    intro h
    exact hy (by change t.coeff _ = 0; rw [h]; rfl)
  have tpow : Lmap (iterateFrobenius _ p n) t = t * x := by
    unfold t
    rw [Lmap_coe, h, map_mul, xx]
  let u : LaurentSeries (k p) := HahnSeries.single (-t.order) 1
  have hu : u ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  refine ⟨u * t, mul_ne_zero hu ht, ?_, ?_⟩
  · rw [HahnSeries.order_mul hu ht, show u.order = -t.order from
      HahnSeries.order_single one_ne_zero, neg_add_cancel]
  · rw [iterate_a, map_mul, tpow, mul_assoc]
    rw [show Lmap _ u = u by unfold u; rw [Lmap_single, map_one]]

lemma lφ_a (x : LaurentSeries (k p)) :
    Lequiv (φk p) (Lequiv (ak p) x) = x :=
  (Lequiv (ak p)).symm_apply_apply x

lemma unit_lang (n : ℕ) (hn : 0 < n) (x : LaurentSeries (k p)) (hx : x ≠ 0)
    (ho : x.order = 0) :
    ∃ z : LaurentSeries (k p), z ≠ 0 ∧ z.order = 0 ∧
      z = (Lequiv (φk p))^[n] z * x := by
  obtain ⟨t,ht,ho',eq⟩ := unit_lang_a p n hn x hx ho
  have e := Function.LeftInverse.iterate (lφ_a p) n t
  rw [eq] at e
  exact ⟨t * x, mul_ne_zero ht hx,
    by rw [HahnSeries.order_mul ht hx, ho, ho', add_zero],
    by rw [e]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

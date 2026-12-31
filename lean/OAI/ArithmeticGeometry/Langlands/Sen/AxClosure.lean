module

public import OAI.ArithmeticGeometry.Langlands.Sen.AxAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ax approximation

See P7 period-transfer, lem:axloss. We use its Hasse derivative
argument. Organize the iteration by minimizing the degree `d`
subject to a radius proportional to `p ^ (2 / d)`.
-/

namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

open Polynomial

private theorem choose_degree (p : ℕ) [hp : Fact p.Prime] {d : ℕ} (hd : 1 < d) :
    ∃ b, 0 < b ∧ b < d ∧
      padicValNat p (d.choose b) * d + 2 * b ≤ 2 * d := by
  let n := Nat.log p (d - 1)
  have hp' := hp.out.one_lt
  have hb : p ^ n < d := by
    have : p ^ n ≤ d - 1 := Nat.pow_log_le_self _ (by omega)
    omega
  have hd' : d ≤ p ^ (n+1) := by
    have : d - 1 < p ^ (n+1) := Nat.lt_pow_succ_log_self hp' _
    omega
  let m := Nat.log p d
  have hm : p ^ m ≤ d := Nat.pow_log_le_self _ (by omega)
  refine ⟨_, pow_pos (by omega) _, hb, ?_⟩
  rw [padicValNat_choose hb.le (Nat.lt_succ_self m)]
  generalize hs : @Finset.filter _ _ (_) _ = s
  have hi {i} (h : i ∈ s) : n < i ∧ p ^ i ≤ d := by
    rw [← hs, Finset.mem_filter, Finset.mem_Ico] at h
    refine ⟨?_, le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hm⟩
    by_contra! e
    rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow p e), zero_add] at h
    exact (Nat.mod_lt _ (pow_pos (by omega) _)).not_ge h.2
  rcases s.eq_empty_or_nonempty with h | ⟨i, h⟩
  · rw [h, Finset.card_empty, zero_mul]
    omega
  have e : s.card ≤ 1 := by
    rw [← Finset.card_singleton (n+1)]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨h₁, h₂⟩ := hi hj
    exact Finset.mem_singleton.mpr
      (le_antisymm ((pow_le_pow_iff_right₀ hp').mp (h₂.trans hd')) h₁)
  have f : 2 * p ^ n ≤ d := by
    calc
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hp'
      _ = p ^ (n+1) := (pow_succ' _ _).symm
      _ ≤ p ^ i := Nat.pow_le_pow_right (by omega) (hi h).1
      _ ≤ _ := (hi h).2
  exact (Nat.add_le_add (Nat.mul_le_mul_right d e) f).trans (by omega)

private noncomputable def radius (p : ℕ) (r : ℝ) (d : ℕ) :=
  (p : ℝ) ^ ((2 : ℝ) / d) * r

private theorem choose_radius (p : ℕ) [hp : Fact p.Prime] {r : ℝ} (hr : 0 < r)
    {d : ℕ} (hd : 1 < d) :
    ∃ b, 0 < b ∧ b < d ∧
      radius p r d ^ b ≤ ‖(d.choose b : ℚ_[p])‖ * radius p r b ^ b := by
  obtain ⟨b, hb, hb', h⟩ := choose_degree p hd
  refine ⟨_, hb, hb', ?_⟩
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp'' : 0 < (p : ℝ) := zero_lt_one.trans hp'
  rw [radius, radius, mul_pow, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hb'' : (b : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_mul_natCast hp''.le, ← Real.rpow_mul_natCast hp''.le,
      Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast Nat.choose_ne_zero hb'.le),
      Padic.valuation_natCast, ← Real.rpow_intCast, ← Real.rpow_add hp'',
      Int.cast_neg, Int.cast_natCast, div_mul_cancel₀ _ hb'']
  apply Real.rpow_le_rpow_of_exponent_le hp'.le
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd', add_mul, neg_mul, le_neg_add_iff_add_le]
  exact_mod_cast h

variable {L : Type} [NormedField L]

private theorem taylor_bound [IsUltrametricDist L] {x : L} {r : ℝ} (hr : 0 < r)
    (s : Multiset L) (hs : ∀ y ∈ s, ‖x - y‖ ≤ r) (n : ℕ) :
    r ^ n * ‖(taylor x (s.map (fun y ↦ X - C y)).prod).coeff n‖ ≤ r ^ s.card := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    cases n <;> simp [coeff_one]
  | cons y s ih =>
    specialize ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, taylor_mul,
        map_sub, taylor_X, taylor_C, add_sub_assoc, ← C_sub, mul_comm (X + _),
        mul_add, coeff_add, coeff_mul_C]
    apply (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..)
      (pow_nonneg hr.le _)).trans
    rw [mul_max_of_nonneg _ _ (pow_nonneg hr.le _)]
    apply max_le
    · cases n with
      | zero => rw [coeff_mul_X_zero, norm_zero, mul_zero]; positivity
      | succ n =>
        rw [coeff_mul_X, pow_succ, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (ih _) hr.le
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul (ih _) (hs _ (Multiset.mem_cons_self ..))
      (norm_nonneg _) (by positivity)

private theorem close_of_prod {x : L} {r : ℝ} (hr : 0 < r)
    (s : Multiset L) (hne : 0 < s.card)
    (hs : ‖(s.map (fun y ↦ x - y)).prod‖ ≤ r ^ s.card) :
    ∃ y ∈ s, ‖x - y‖ ≤ r := by
  induction s using Multiset.induction_on with
  | empty => simp at hne
  | cons y s ih =>
    rcases le_or_gt ‖x-y‖ r with h | h
    · exact ⟨_, Multiset.mem_cons_self .., h⟩
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons,
        pow_succ'] at hs
    rcases eq_or_ne s 0 with rfl | hne
    · simp only [Multiset.map_zero, Multiset.prod_zero, norm_one, Multiset.card_zero,
        pow_zero, mul_one] at hs
      exact False.elim (h.not_ge hs)
    have hs' := le_trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _)) hs
    obtain ⟨z, hz, hz'⟩ := ih (Multiset.card_pos.mpr hne)
      ((mul_le_mul_iff_right₀ hr).mp hs')
    exact ⟨_, Multiset.mem_cons_of_mem hz, hz'⟩

variable [IsUltrametricDist L]

private theorem drop_degree (p : ℕ) [hp : Fact p.Prime]
    {K : Type} [Field K] [CharZero K] [Algebra K L] [IsAlgClosed L]
    (hn : ∀ n : ℕ, ‖(n : L)‖ = ‖(n : ℚ_[p])‖)
    {r : ℝ} (hr : 0 < r) {x : L} (P : K[X]) (hm : P.Monic)
    {d : ℕ} (hP : P.natDegree = d) (hd : 1 < d)
    (hc : ∀ y : L, aeval y P = 0 → ‖x - y‖ ≤ radius p r d) :
    ∃ b < d, ∃ z : L, (minpoly K z).natDegree ≤ b ∧
      ‖x - z‖ ≤ radius p r b := by
  have hp' := hp.out.pos
  have hpos n : 0 < radius p r n := by unfold radius; positivity
  obtain ⟨b, hb, hbd, hbound⟩ := choose_radius p hr hd
  refine ⟨_, hbd, ?_⟩
  let f := algebraMap K L
  have ht : ‖(hasseDeriv (d-b) (P.map f)).eval x‖ ≤ radius p r d ^ b := by
    have hs := IsAlgClosed.splits (P.map f)
    have hrts y (hy : y ∈ (P.map f).roots) := hc y (by
      rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hy)
    have h := taylor_bound (hpos d) _ hrts (d-b)
    rw [← hs.eq_prod_roots_of_monic (hm.map _), taylor_coeff,
        ← hs.natDegree_eq_card_roots, natDegree_map, hP] at h
    rw [← mul_le_mul_iff_right₀ (pow_pos (hpos d) (d-b)), ← pow_add, Nat.sub_add_cancel hbd.le]
    exact h
  let Q := hasseDeriv (d-b) P
  have hQ : Q.natDegree = b := by rw [natDegree_hasseDeriv, hP]; omega
  have hQ0 : Q ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hQ; omega
  have hmap : hasseDeriv (d-b) (P.map f) = Q.map f := by
    ext
    simp only [Q, hasseDeriv_coeff, coeff_map, map_mul, map_natCast]
  have hl : (Q.map f).leadingCoeff = d.choose b := by
    rw [leadingCoeff_map, leadingCoeff, hQ, hasseDeriv_coeff, Nat.add_sub_of_le hbd.le,
      Nat.choose_symm hbd.le, ← hP, hm.coeff_natDegree, mul_one, map_natCast]
  have hs := IsAlgClosed.splits (Q.map f)
  have hcQ : (Q.map f).roots.card = b := by rw [← hs.natDegree_eq_card_roots, natDegree_map, hQ]
  rw [hmap, hs.eval_eq_prod_roots, norm_mul, hl, hn] at ht
  have hpos' : 0 < ‖(d.choose b : ℚ_[p])‖ :=
    norm_pos_iff.mpr (by exact_mod_cast Nat.choose_ne_zero hbd.le)
  obtain ⟨z, hz, hxz⟩ := close_of_prod (x := x) (hpos b) (Q.map f).roots
    (by omega) (by rw [hcQ]; exact (mul_le_mul_iff_right₀ hpos').mp (ht.trans hbound))
  have hroot : aeval z Q = 0 := by
    rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hz
  exact ⟨_, (natDegree_le_of_dvd (minpoly.dvd _ _ hroot) hQ0).trans hQ.le, hxz⟩

private theorem tri {r : ℝ} {x y z : L} (hxy : ‖x-y‖ ≤ r) (hyz : ‖y-z‖ ≤ r) :
    ‖x-z‖ ≤ r := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxy hyz)

private theorem approx (p : ℕ) [hp : Fact p.Prime]
    (K : Type) [Field K] [CharZero K] [Algebra K L] [IsAlgClosure K L]
    (hn : ∀ n : ℕ, ‖(n : L)‖ = ‖(n : ℚ_[p])‖)
    (hi : ∀ g : L ≃ₐ[K] L, Isometry g)
    {r : ℝ} (hr : 0 < r) {x : L} (hx : ∀ g : L ≃ₐ[K] L, ‖g x - x‖ ≤ r) :
    ∃ y : K, ‖x - algebraMap K L y‖ ≤ p ^ 2 * r := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have halg (y : L) : IsAlgebraic K y := Algebra.IsAlgebraic.isAlgebraic _
  let D (y : L) := (minpoly K y).natDegree
  have hD y : 0 < D y := minpoly.natDegree_pos (halg y).isIntegral
  have hr' d : r ≤ radius p r d := le_mul_of_one_le_left hr.le
    (Real.one_le_rpow hp'.le (by positivity))
  obtain ⟨y, hy, hmin⟩ := (measure D).wf.has_min
    {y | ‖x - y‖ ≤ radius p r (D y)}
    ⟨x, by simpa only [Set.mem_ofPred_eq, sub_self, norm_zero] using hr.le.trans (hr' (D x))⟩
  change ‖x - y‖ ≤ _ at hy
  rcases (show 1 ≤ D y from hD y).eq_or_lt with heq | hlt
  · obtain ⟨z, rfl⟩ := minpoly.natDegree_eq_one_iff.mp heq.symm
    exact ⟨z, by simpa [← heq, radius] using hy⟩
  exfalso
  have hc (z : L) (hz : aeval z (minpoly K y) = 0) : ‖x - z‖ ≤ radius p r (D y) := by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (halg y) hz
    apply tri (y := g x)
    · rw [norm_sub_rev]
      exact (hx g).trans (hr' _)
    · rw [← dist_eq_norm, (hi g).dist_eq, dist_eq_norm]
      exact hy
  obtain ⟨b, hb, z, hz, hxz⟩ := drop_degree p hn hr _
    (minpoly.monic (halg y).isIntegral) rfl hlt hc
  refine hmin z (hxz.trans ?_) (hz.trans_lt hb)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hp'.le
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hD z)
        (by exact_mod_cast hz))) hr.le

public theorem axAPI : AxAPI where
  general p _ K _ _ _ L _ _ _ r hr x hx := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
    have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
    refine approx p K (fun n ↦ ?_) (fun g ↦ isometry_of_isAlgebraic g.toAlgHom) hr hx
    rw [← map_natCast (algebraMap K L), norm_algebraMap',
        ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  cp {p} hp K {r} hr {x} hx := by
    obtain ⟨y, hy⟩ := (Cp.denseRange p).exists_dist_lt x hr
    rw [dist_eq_norm] at hy
    have hy' (g : QpBar p ≃ₐ[K] QpBar p) : ‖g y - y‖ ≤ r := by
      obtain ⟨g, rfl⟩ := K.fixingSubgroupEquiv.surjective g
      change ‖g.1 • y - y‖ ≤ _
      rw [← norm_algebraMap' (Cp p), map_sub, ← Cp.smul_algebraMap]
      refine tri (tri ?_ (hx g)) hy.le
      change ‖g.1 • _ - g.1 • x‖ ≤ _
      rw [← dist_eq_norm, (isometry_smul (Cp p) g.1).dist_eq, dist_comm, dist_eq_norm]
      exact hy.le
    have : IsAlgClosure K (QpBar p) := ⟨inferInstance, inferInstance⟩
    have hn (n : ℕ) : ‖(n : QpBar p)‖ = ‖(n : ℚ_[p])‖ := by
      rw [← map_natCast (algebraMap ℚ_[p] (QpBar p)), norm_algebraMap']
    obtain ⟨z, hz⟩ := approx p K hn
      (fun g ↦ isometry_of_isAlgebraic (g.restrictScalars ℚ_[p]).toAlgHom) hr hy'
    refine ⟨z, tri (hy.le.trans (le_mul_of_one_le_left hr.le
      (one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)))) ?_⟩
    rw [IsScalarTower.algebraMap_apply K (QpBar p), ← map_sub, norm_algebraMap']
    exact hz

end OAI.ArithmeticGeometry.Langlands.Sen

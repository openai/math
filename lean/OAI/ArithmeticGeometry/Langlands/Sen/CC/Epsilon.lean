module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Fixed
public import OAI.ArithmeticGeometry.Langlands.Sen.AxTools
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Generating invariants using cyclotomic roots

In any closed annulus, a closed subalgebra containing the lifts of
all roots of epsilon contains the lifts of all integral elements of
the tilt fixed by the cyclotomic kernel.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF IsUltrametricDist Filter Topology

variable (p : ℕ) [hp : Fact p.Prime]

lemma pone : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
lemma ppos : 0 < (p : ℝ) := zero_lt_one.trans (pone p)

/-- Compatible p-power roots of epsilon. -/
def E (n : ℕ) : Flat p :=
  (iterateFrobeniusEquiv _ p n).symm (Tilt.eps p).val

lemma E_pow_eps (n : ℕ) : E p n ^ p ^ n = (Tilt.eps p).val := by
  rw [← iterateFrobeniusEquiv_def, E, RingEquiv.apply_symm_apply]

lemma E_zero : E p 0 = (Tilt.eps p).val := by simpa using E_pow_eps p 0

lemma E_add (n k : ℕ) : E p (n+k) ^ p ^ k = E p n := by
  apply (iterateFrobeniusEquiv _ p n).injective
  rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← pow_mul,
    mul_comm, ← pow_add, E_pow_eps, E_pow_eps]

lemma E_succ (n : ℕ) : E p (n+1) ^ p = E p n := by simpa using E_add p n 1

lemma E_val (n m : ℕ) : (E p n).val m = algebraMap _ _ (zeta p (m+n)) := by
  rw [← Tilt.val_pow_p_pow _ n m, ← Tilt.val_pow, E_pow_eps, Tilt.val_eps]

lemma E_sharp (n : ℕ) : (E p n).sharp = algebraMap _ _ (zeta p n) := by
  change (E p n).val 0 = _
  simpa using E_val p n 0

@[simp]
lemma norm_E (n : ℕ) : ‖E p n‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne (p^n)) |>.mp
  rw [← norm_pow, E_pow_eps, one_pow]
  exact Tilt.norm_eps p

variable {p}

lemma smul_E_nat (n : ℕ) {g : Gp p} {k : ℕ} (h : cycloQ ℚ_[p] p g = k) :
    g • E p n = E p n ^ k := by
  refine Tilt.ext fun m ↦ ?_
  have he : g • zeta p (m+n) = zeta p (m+n) ^ k :=
    (zeta_apply_nat_iff ..).mpr (by rw [h, sub_self, norm_zero]; positivity)
  rw [Tilt.val_smul, Tilt.val_pow, E_val, Cp.smul_algebraMap, he, map_pow]

lemma E_fixed (n : ℕ) (g : H p) : g • E p n = E p n := by
  change incl p g • E p n = _
  rw [smul_E_nat n (k := 1) (by rw [cyclo_incl, Nat.cast_one]), pow_one]

lemma add_le {R : Type*} [SeminormedAddCommGroup R] [IsUltrametricDist R]
    {x y : R} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (norm_add_le_max ..).trans (max_le hx hy)

lemma sub_le {R : Type*} [SeminormedAddCommGroup R] [IsUltrametricDist R]
    {x y : R} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add_le hx ((norm_neg _).trans_le hy)

open Polynomial

lemma integral_fixed_add [AxAPI] (S : AddSubmonoid (Cp p))
    (small : ∀ x, ‖x‖ ≤ (p : ℝ)⁻¹ → x ∈ S)
    (roots : ∀ n (k : ℕ), (E p n).sharp ^ k ∈ S)
    {x : Cp p} (hn : ‖x‖ ≤ 1) (hf : ∀ g : H p, g • x = x) :
    x ∈ S := by
  have hf' (g : (tower p).fixingSubgroup) : g • x = x := by
    obtain ⟨h, hh⟩ := (range_incl p _).mpr ((mem_fixing_tower p _).mp g.property)
    change g.val • x = x
    rw [← hh]
    exact hf h
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (fixed_mem_closure _ hf')
    _ (inv_pos.mpr (ppos p))
  rw [dist_eq_norm, IsScalarTower.algebraMap_apply _ (QpBar p)] at hy
  let z := y.val
  change ‖x - algebraMap _ _ z‖ < _ at hy
  have hz : ‖z‖ ≤ 1 := by
    rw [← norm_algebraMap' (Cp p), ← sub_sub_self x (algebraMap _ _ z)]
    exact sub_le hn (hy.le.trans (inv_lt_one_of_one_lt₀ (pone p)).le)
  obtain ⟨n, hz'⟩ := (mem_tower p).mp (show z ∈ tower p from y.property)
  obtain ⟨q, hd, hq⟩ := level_expansion p hz'
  rw [← sub_add_cancel x (algebraMap _ _ z)]
  apply S.add_mem (small _ hy.le)
  rw [← hq, aeval_eq_sum_range, map_sum]
  refine S.sum_mem fun k _ ↦ ?_
  have hc : ‖q.coeff k‖ ≤ 1 := by
    simpa using coeff_bound_zeta p q hd 0 (by rwa [hq, zpow_zero]) k
  obtain ⟨m, -, hm⟩ := reduce_nat (p := p) ⟨q.coeff k, hc⟩
  change ‖q.coeff k - m‖ ≤ _ at hm
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, ← E_sharp,
    ← sub_add_cancel (q.coeff k) (m : ℚ_[p]), map_add, map_natCast, add_mul, ← nsmul_eq_mul]
  refine S.add_mem (small _ ?_) (S.nsmul_mem (roots _ _) _)
  rwa [norm_mul, norm_pow, Tilt.norm_sharp, norm_E, one_pow, mul_one, norm_algebraMap']

lemma sharp_carry {x y : Flat p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x+y).sharp - (x.sharp + y.sharp)‖ ≤ (p : ℝ)⁻¹ :=
  (Tilt.norm_sharp_add_sub_le ..).trans
    (mul_le_of_le_one_right (by positivity) (max_le hx hy))

lemma sharp_sub {x y : Flat p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x-y).sharp - (x.sharp - y.sharp)‖ ≤ (p : ℝ)⁻¹ := by
  have h := sharp_carry (sub_le hx hy) hy
  rwa [sub_add_cancel, add_comm, ← sub_sub, norm_sub_rev] at h

variable [Theory] [Estimates] [AxAPI] {I : Region} [Good I]

lemma integral_approx (R : Subalgebra ℚ_[p] (A p I))
    (roots : ∀ n, te p I (E p n) ∈ R)
    {x : Flat p} (hn : ‖x‖ ≤ 1) (hf : ∀ g : H p, g • x = x) :
    ∃ y : Flat p, ‖y‖ ≤ 1 ∧ ‖y - x‖ ≤ (p : ℝ)⁻¹ ∧
      ∃ z ∈ R, ‖z - te p I y‖ ≤ (p : ℝ)⁻¹ := by
  let P (a : Cp p) := ∃ y : Flat p, ‖y‖ ≤ 1 ∧ ‖y.sharp - a‖ ≤ (p : ℝ)⁻¹ ∧
      ∃ z ∈ R, ‖z - te p I y‖ ≤ (p : ℝ)⁻¹
  have small (a : Cp p) (h : ‖a‖ ≤ (p : ℝ)⁻¹) : P a :=
    ⟨0, by simp, by simpa, 0, R.zero_mem, by simp⟩
  have add (a b) : P a → P b → P (a+b) := by
    rintro ⟨u, hu, eu, w, hw, ew⟩ ⟨v, hv, ev, z, hz, ez⟩
    refine ⟨u+v, add_le hu hv, ?_, _, R.add_mem hw hz, ?_⟩
    · rw [← sub_add_sub_cancel _ (u.sharp + v.sharp), add_sub_add_comm _ _ a b]
      exact add_le (sharp_carry hu hv) (add_le eu ev)
    · rw [← sub_add_sub_cancel _ (te p I u + te p I v), add_sub_add_comm]
      refine add_le (add_le ew ez) ?_
      rw [norm_sub_rev]
      simpa using carry I (te_one I hu) (te_one I hv)
  let S : AddSubmonoid (Cp p) :=
    { carrier := {a | P a}
      zero_mem' := small 0 (by simp)
      add_mem' := add _ _ }
  have hx : P x.sharp := by
    refine integral_fixed_add S small ?_ (by rwa [Tilt.norm_sharp]) (fun g ↦ ?_)
    · intro n k
      exact ⟨E p n ^ k, by simp, by simp, _, R.pow_mem (roots n) k, by simp⟩
    · change incl p g • x.sharp = _
      rw [← Tilt.sharp_smul, show incl p g • x = x from hf g]
  obtain ⟨y, hy, e, z⟩ := hx
  refine ⟨y, hy, ?_, z⟩
  rw [← Tilt.norm_sharp, ← sub_add_cancel (y-x).sharp (y.sharp - x.sharp)]
  exact add_le (sharp_sub hy hn) e

theorem integral_mem (R : Subalgebra ℚ_[p] (A p I))
    (hc : IsClosed (R : Set (A p I))) (roots : ∀ n, te p I (E p n) ∈ R)
    {x : Flat p} (hn : ‖x‖ ≤ 1) (hf : ∀ g : H p, g • x = x) :
    te p I x ∈ R := by
  apply hc.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp (continuous_te p I) x ε hε
  have hinv := inv_lt_one_of_one_lt₀ (pone p)
  obtain ⟨n, hlt⟩ := exists_pow_lt_of_lt_one (lt_min hε hδ) hinv
  obtain ⟨u, hu⟩ := (iterateFrobeniusEquiv _ p n).surjective x
  rw [iterateFrobeniusEquiv_def] at hu
  have huf (g : H p) : g • u = u := by
    apply (iterateFrobeniusEquiv _ p n).injective
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← smul_pow', hu, hf]
  have hun : ‖u‖ ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (NeZero.ne (p^n))).mp
    rwa [← norm_pow, hu, one_pow]
  obtain ⟨y, hy, ey, z, hz, ez⟩ := integral_approx R roots hun huf
  refine ⟨_, R.pow_mem hz (p^n), ?_⟩
  rw [dist_comm]
  have hb (m : ℕ) (hm : n ≤ m) : (p : ℝ)⁻¹ ^ m < min ε δ :=
    (pow_le_pow_of_le_one (by positivity) hinv.le hm).trans_lt hlt
  refine (IsUltrametricDist.dist_triangle_max _ (te p I (y ^ p ^ n)) _).trans_lt (max_lt ?_ (h _ ?_))
  · rw [dist_eq_norm, map_pow]
    refine (PadicAlg.norm_pow_pow_sub_le p n (te_one I hy) (by simpa using ez)).trans_lt ?_
    rw [one_pow, mul_one]
    exact (lt_min_iff.mp (hb _ (Nat.le_succ n))).1
  · rw [dist_eq_norm, ← hu, ← sub_pow_char_pow, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ey _).trans_lt
      (lt_min_iff.mp (hb _ (Nat.lt_pow_self hp.out.one_lt).le)).2

end OAI.ArithmeticGeometry.Langlands.Sen.CC

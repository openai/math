module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
Cyclotomic levels and distribution on actual roots of unity.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Finset

abbrev Ω := AlgebraicClosure ℚ
abbrev ΓQ := GalAbs ℚ

/-- Nontrivial root of unity. -/
structure Good (ζ : Ω) : Prop where
  ne_one : ζ ≠ 1
  root : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1

/-- Primitive Nth roots. -/
def level (N : ℕ) : Finset Ω := primitiveRoots N Ω

/-- Children (qth roots). -/
def kids (q : Nat.Primes) (ζ : Ω) : Finset Ω := Polynomial.nthRootsFinset q ζ

variable {N : ℕ} {ζ ξ : Ω}

lemma level_iff (h : 0 < N) : ζ ∈ level N ↔ IsPrimitiveRoot ζ N :=
  mem_primitiveRoots h

lemma kids_iff (q : Nat.Primes) : ξ ∈ kids q ζ ↔ ξ ^ q.val = ζ :=
  Polynomial.mem_nthRootsFinset q.prop.pos _

lemma Good.map (h : Good ζ) (g : ΓQ) : Good (g ζ) := by
  obtain ⟨n, h0, he⟩ := h.root
  exact ⟨fun e => h.ne_one (g.injective (e.trans (map_one g).symm)), n, h0,
    by rw [← map_pow, he, map_one]⟩

lemma Good.ne_zero (h : Good ζ) : ζ ≠ 0 := by
  obtain ⟨n, h0, he⟩ := h.root
  rintro rfl
  simp [h0.ne'] at he

lemma Good.kid (h : Good ζ) (q : Nat.Primes) (hξ : ξ ∈ kids q ζ) : Good ξ := by
  rw [kids_iff] at hξ
  subst ζ
  obtain ⟨n, h0, he⟩ := h.root
  refine ⟨?_, q.val * n, Nat.mul_pos q.prop.pos h0, by rw [pow_mul, he]⟩
  rintro rfl
  exact h.ne_one (one_pow ..)

lemma good (h : 1 < N) (hζ : ζ ∈ level N) : Good ζ := by
  rw [level_iff (by omega)] at hζ
  exact ⟨hζ.ne_one h, N, by omega, hζ.pow_eq_one⟩

lemma level_map (h : 0 < N) (hζ : ζ ∈ level N) (g : ΓQ) : g ζ ∈ level N :=
  (level_iff h).mpr (((level_iff h).mp hζ).map_of_injective g.injective)

lemma kids_map (q : Nat.Primes) (hξ : ξ ∈ kids q ζ) (g : ΓQ) :
    g ξ ∈ kids q (g ζ) := by
  rw [kids_iff, ← map_pow, (kids_iff q).mp hξ]

lemma sum_level_map {M : Type*} [AddCommMonoid M] (h : 0 < N) (f : Ω → M) (g : ΓQ) :
    ∑ ζ ∈ level N, f (g ζ) = ∑ ζ ∈ level N, f ζ :=
  Finset.sum_equiv g.toEquiv
    (fun ζ => ⟨fun hζ => level_map h hζ g,
      fun hζ => g.symm_apply_apply ζ ▸ level_map h hζ g.symm⟩) (fun _ _ => rfl)

lemma prod_kids_map {M : Type*} [CommMonoid M] (q : Nat.Primes) (ζ : Ω) (f : Ω → M)
    (g : ΓQ) :
    ∏ ξ ∈ kids q ζ, f (g ξ) = ∏ ξ ∈ kids q (g ζ), f ξ := by
  refine Finset.prod_equiv g.toEquiv ?_ (fun _ _ => rfl)
  intro ξ
  change _ ↔ g ξ ∈ _
  rw [kids_iff, kids_iff, ← map_pow, g.injective.eq_iff]

lemma down_level (q : Nat.Primes) (h : 0 < N) :
    ξ ^ q.val ∈ level N ↔ ξ ∈ level (N * q.val) ∨ (ξ ∈ level N ∧ ¬ q.val ∣ N) := by
  have hq := q.prop.pos
  rw [level_iff h, level_iff (Nat.mul_pos h hq), level_iff h,
    IsPrimitiveRoot.iff_orderOf, IsPrimitiveRoot.iff_orderOf,
    IsPrimitiveRoot.iff_orderOf, orderOf_pow' _ hq.ne']
  by_cases hq' : q.val ∣ orderOf ξ
  · rw [Nat.gcd_eq_right hq']
    exact ⟨fun e => Or.inl (by rw [← e, Nat.div_mul_cancel hq']),
      fun hor => hor.elim (by rintro he; rw [he, Nat.mul_div_cancel _ hq])
        (by rintro ⟨he, hne⟩; exact (hne (he ▸ hq')).elim)⟩
  · rw [(q.prop.coprime_iff_not_dvd.mpr hq').symm.gcd_eq_one, Nat.div_one]
    exact ⟨by rintro rfl; exact .inr ⟨rfl, hq'⟩, by
      rintro (he|⟨he, -⟩) <;> [exact (hq' (he ▸ dvd_mul_left _ _)).elim; exact he]⟩

@[to_additive]
lemma prod_down {M : Type*} [CommMonoid M] (q : Nat.Primes) (h : 0 < N) (f : Ω → M) :
    ∏ ζ ∈ level N, ∏ ξ ∈ kids q ζ, f ξ =
      (∏ ξ ∈ level (N * q.val), f ξ) * if q.val ∣ N then 1 else ∏ ξ ∈ level N, f ξ := by
  classical
  rw [← prod_biUnion]
  · have mem (ξ : Ω) : ξ ∈ (level N).biUnion (kids q) ↔
        ξ ∈ level (N * q.val) ∨ (ξ ∈ level N ∧ ¬ q.val ∣ N) := by
      simp [kids_iff, down_level q h]
    split
    next hd =>
      rw [mul_one]
      exact prod_congr (by ext; simp [mem, hd]) (fun _ _ => rfl)
    next hd =>
      rw [← prod_union]
      · exact prod_congr (by ext; simp [mem, hd]) (fun _ _ => rfl)
      rw [disjoint_left]
      intro ξ h₁ h₂
      rw [level_iff h] at h₂
      rw [level_iff (Nat.mul_pos h q.prop.pos)] at h₁
      exact (lt_mul_of_one_lt_right h q.prop.one_lt).ne (h₂.eq_orderOf.trans h₁.eq_orderOf.symm)
  · intro x _ y _ hxy
    exact disjoint_left.mpr fun _ hx hy =>
      hxy (((kids_iff q).mp hx).symm.trans ((kids_iff q).mp hy))

open Polynomial

/-- A choice of label: `g` sending Betti root to the given primitive root. -/
def label (N : ℕ) (ζ : Ω) : ΓQ :=
  Classical.epsilon fun g => g (bettiRoot N) = ζ

lemma labelled (h : 0 < N) (hζ : ζ ∈ level N) :
    label N ζ (bettiRoot N) = ζ := by
  have he : ∃ g : ΓQ, g (bettiRoot N) = ζ := by
    apply IsConjRoot.exists_algEquiv
    exact (cyclotomic_eq_minpoly_rat ((level_iff h).mp hζ) h).symm.trans
      (cyclotomic_eq_minpoly_rat (bettiRoot_primitive h.ne') h)
  exact Classical.epsilon_spec he

/-! ## Elementary products -/

variable (q : Nat.Primes)

private lemma simple_prod (hζ : ζ ≠ 0) :
    ∏ ξ ∈ kids q ζ, (1 - ξ) = 1 - ζ := by
  classical
  have hv : (kids q ζ).val = (X ^ q.val - C ζ).roots := by
    rw [kids, nthRootsFinset, nthRoots, Multiset.toFinset_val, Multiset.dedup_eq_self]
    exact nodup_roots (separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr q.prop.ne_zero) hζ)
  change Multiset.prod ((kids q ζ).val.map (fun ξ => 1 - ξ)) = _
  rw [hv, ← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
    (monic_X_pow_sub_C _ q.prop.ne_zero)]
  simp

private lemma kids_poly (hζ : ζ ≠ 0) :
    ∏ ξ ∈ kids q ζ, (1 - C ξ * X) = 1 - C ζ * X ^ q.val := by
  refine Polynomial.funext fun t => ?_
  simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_X, eval_C, eval_pow]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [q.prop.ne_zero]
  rw [← simple_prod q (mul_ne_zero hζ (pow_ne_zero _ ht))]
  refine prod_bij' (fun ξ _ => ξ * t) (fun η _ => η / t) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ξ hξ
    rw [kids_iff, mul_pow, (kids_iff q).mp hξ]
  · intro η hη
    rw [kids_iff, div_pow, (kids_iff q).mp hη, mul_div_cancel_right₀ _ (pow_ne_zero _ ht)]
  · exact fun _ _ => mul_div_cancel_right₀ _ ht
  · exact fun _ _ => div_mul_cancel₀ _ ht

private lemma first_poly :
    ∏ ξ ∈ level q.val, (1 - C ξ * X) = ∑ i ∈ range q.val, X ^ i := by
  classical
  have : Fact q.val.Prime := ⟨q.prop⟩
  have hi : (kids q 1).erase 1 = level q.val := by
    ext
    rw [mem_erase, kids_iff, level_iff q.prop.pos, IsPrimitiveRoot.iff_orderOf,
      orderOf_eq_prime_iff, and_comm]
  have he := kids_poly q one_ne_zero
  rw [← mul_prod_erase _ _ ((kids_iff q).mpr (one_pow _)), hi, map_one, one_mul, one_mul,
    ← mul_neg_geom_sum] at he
  exact mul_left_cancel₀ (by intro h; simpa using congrArg (eval 0) h) he

variable {R : Type*} [CommRing R]

lemma prod_kids (f : Ω →+* R) (hζ : ζ ≠ 0) (t : R) :
    ∏ ξ ∈ kids q ζ, (1 - f ξ * t) = 1 - f ζ * t ^ q.val := by
  simpa using congrArg (eval₂RingHom f t) (kids_poly q hζ)

lemma prod_first (f : Ω →+* R) (t : R) :
    ∏ ξ ∈ level q.val, (1 - f ξ * t) = ∑ i ∈ range q.val, t ^ i := by
  simpa using congrArg (eval₂RingHom f t) (first_poly q)

/-! ## A choice of Kummer paths via the principal logarithm -/

lemma Good.norm {F : Type*} [NormedField F] (h : Good ζ) (f : Ω →+* F) :
    ‖f ζ‖ = 1 := by
  obtain ⟨n, hn, he⟩ := h.root
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
  rw [← norm_pow, ← map_pow, he, map_one, norm_one, one_pow]

private lemma qbar_inj : Function.Injective qbarComplex := qbarComplex.injective

private lemma arg_pos (h : Good ζ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < (1 - qbarComplex ζ * (x : ℂ)).re := by
  have hn : ‖qbarComplex ζ‖ = 1 := h.norm qbarComplex.toRingHom
  have hlt : (qbarComplex ζ).re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm _).trans hn.le) fun hr => ?_
    have hi := Complex.normSq_eq_norm_sq (qbarComplex ζ)
    rw [hn, Complex.normSq_apply, hr] at hi
    have h0 : (qbarComplex ζ).im = 0 := by
      apply sq_eq_zero_iff.mp
      linarith
    exact h.ne_one (qbar_inj (by rw [map_one]; exact Complex.ext hr h0))
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rcases hx.1.eq_or_lt with he | he
  · simp [← he]
  · nlinarith [hx.2]

variable (p : Nat.Primes)

private def branch (n : ℕ) (ζ : Ω) (x : ℝ) : ℂ :=
  Complex.exp (Complex.log (1 - qbarComplex ζ * (x : ℂ)) / (p.val : ℂ) ^ n)

private lemma branch_pow (n : ℕ) (h : Good ζ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    branch p n ζ x ^ (p.val ^ n) = 1 - qbarComplex ζ * x := by
  rw [branch, ← Complex.exp_nat_mul, Nat.cast_pow, mul_div_cancel₀ _ (by
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))]
  exact Complex.exp_log (Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_iff.mpr (.inl (arg_pos h hx))))

private lemma branch_at_one (n : ℕ) (h : Good ζ) :
    branch p n ζ 1 ^ (p.val ^ n) = qbarComplex (1 - ζ) := by
  rw [branch_pow _ _ h (Set.right_mem_Icc.mpr zero_le_one)]
  simp

private lemma branch_cont (n : ℕ) (h : Good ζ) :
    ContinuousOn (branch p n ζ) (Set.Icc 0 1) :=
  .cexp (.div_const (.clog (by fun_prop) fun _ hx =>
    Complex.mem_slitPlane_iff.mpr (.inl (arg_pos h hx))) _)

/-- The path over `1-ζ` chosen by principal logarithm. -/
def path (ζ : Ω) (n : ℕ) : Ω :=
  Classical.epsilon fun y => qbarComplex y = branch p n ζ 1

private lemma path_complex (h : Good ζ) (n : ℕ) :
    qbarComplex (path p ζ n) = branch p n ζ 1 := by
  apply Classical.epsilon_spec (p := fun y => qbarComplex y = branch p n ζ 1)
  apply exists_qbarComplex_of_integral
  apply IsIntegral.of_pow (pow_pos p.prop.pos n)
  rw [branch_at_one _ _ h]
  obtain ⟨m, hm, he⟩ := h.root
  rw [map_sub, map_one]
  apply isIntegral_one.sub
  apply IsIntegral.of_pow hm
  rw [← map_pow, he, map_one]
  exact isIntegral_one

lemma path_pow (h : Good ζ) (n : ℕ) : path p ζ n ^ (p.val ^ n) = 1 - ζ :=
  qbar_inj (by rw [map_pow, path_complex p h, branch_at_one _ _ h])

lemma path_zero (h : Good ζ) : path p ζ 0 = 1 - ζ := by
  simpa using path_pow p h 0

lemma path_next (h : Good ζ) (n : ℕ) :
    path p ζ (n + 1) ^ p.val = path p ζ n :=
  qbar_inj (by
    rw [map_pow, path_complex p h, path_complex p h, branch, branch,
      ← Complex.exp_nat_mul, pow_succ, ← div_div,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)])

lemma path_ne (h : Good ζ) (n : ℕ) : path p ζ n ≠ 0 := by
  rw [← map_ne_zero_iff qbarComplex qbar_inj, path_complex p h]
  exact Complex.exp_ne_zero _

lemma conj_path (h : Good ζ) (n : ℕ) :
    qbarConj (path p ζ n) = path p (qbarConj ζ) n := by
  apply qbar_inj
  rw [qbarComplex_qbarConj, path_complex p h, path_complex p (h.map _),
    branch, branch, ← Complex.exp_conj, map_div₀, ← Complex.log_conj]
  · simp
  · exact (Complex.arg_lt_pi_iff.mpr (.inl
      (arg_pos h (Set.right_mem_Icc.mpr zero_le_one)).le)).ne

/-- Exact distribution of the paths; compare on the radius
using connectedness to eliminate root ambiguity. -/
lemma prod_path (p q : Nat.Primes) (h : Good ζ) (n : ℕ) :
    ∏ ξ ∈ kids q ζ, path p ξ n = path p ζ n := by
  have ne (t : ℝ) : branch p n ζ t ≠ 0 := Complex.exp_ne_zero _
  let F (x : ℝ) := (∏ ξ ∈ kids q ζ, branch p n ξ x) / branch p n ζ (x ^ q.val)
  have radius : Set.MapsTo (· ^ q.val) (Set.Icc (0:ℝ) 1) (Set.Icc 0 1) :=
    fun _ hx => ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hc : ContinuousOn F (Set.Icc 0 1) :=
    (continuousOn_finsetProd _ (fun ξ hξ => branch_cont p n (h.kid q hξ))).div
      ((branch_cont p n h).comp (continuousOn_id.pow _) radius)
      (fun _ _ => Complex.exp_ne_zero _)
  have maps : Set.MapsTo F (Set.Icc 0 1)
      ↑(nthRootsFinset (p.val ^ n) (1 : ℂ)) := by
    intro x hx
    rw [mem_coe, mem_nthRootsFinset (pow_pos p.prop.pos _)]
    unfold F
    rw [div_pow,
      div_eq_one_iff_eq (pow_ne_zero _ (ne _)),
      branch_pow p n h (radius hx), Complex.ofReal_pow, ← prod_pow]
    exact (prod_congr rfl (fun ξ hξ => branch_pow p n (h.kid q hξ) hx)).trans
      (prod_kids q qbarComplex.toRingHom h.ne_zero x)
  have h1 : F 1 = F 0 := isPreconnected_Icc.constant_of_mapsTo
    (finite_toSet _ |>.isDiscrete) hc maps (Set.right_mem_Icc.mpr zero_le_one)
    (Set.left_mem_Icc.mpr zero_le_one)
  rw [show F 0 = 1 by simp [F, q.prop.ne_zero, branch]] at h1
  unfold F at h1
  rw [one_pow, div_eq_one_iff_eq (ne _)] at h1
  apply qbar_inj
  rw [map_prod, path_complex p h, ← h1]
  exact prod_congr rfl (fun ξ hξ => path_complex p (h.kid q hξ) _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

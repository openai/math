module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp

/-!
# Ax–Sen estimate

We give a variant using Hasse derivatives. Given an orbit of size
`p^k < n ≤ p^(k+1)` in a disc of radius ε, the derivative of order
`n - p^k` of the orbit polynomial has degree `p^k` with leading
coefficient dividing p. One of its roots then lies within
`p^(1/p^k) ε` and has smaller orbit. Iteration has bounded loss.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
open Polynomial

variable (p : Nat.Primes)

private lemma leading_est {k n : ℕ} (hl : p.val^k ≤ n) (hu : n ≤ p.val^(k+1)) :
    (p.val : ℝ)⁻¹ ≤ ‖(n.choose (p.val^k) : PadicAlgCl p)‖ := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.choose_pos hl).ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
  apply inv_anti₀ (by positivity)
  refine (pow_le_pow_right₀ hp.le ?_).trans (pow_one _).le
  have hlog : Nat.log p.val n < k + 2 :=
    Nat.log_lt_of_lt_pow ((pow_pos p.2.pos k).trans_le hl).ne'
      (hu.trans_lt (pow_lt_pow_right₀ p.2.one_lt (by omega)))
  rw [padicValNat_choose hl hlog]
  refine (Finset.card_le_card (t := {k + 1}) ?_).trans (Finset.card_singleton _).le
  intro i hi
  obtain ⟨hi, hv⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_singleton]
  by_contra h
  rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ (show i ≤ k by omega)), zero_add] at hv
  exact hv.not_gt (Nat.mod_lt _ (pow_pos p.2.pos _))

private lemma hasse_est {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ε : ℝ} (hε : 0 < ε) (x : K) (s : Finset K) (hs : ∀ y ∈ s, dist x y ≤ ε)
    (j : ℕ) :
    ‖eval x (hasseDeriv j (∏ y ∈ s, (X - C y)))‖ * ε^j ≤ ε^s.card := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty]
    cases j with
    | zero => simp
    | succ => rw [hasseDeriv_apply_one _ (by omega)]; simp
  | @insert y s hy ih =>
    rw [Finset.prod_insert hy, hasseDeriv_mul, eval_finsetSum, Finset.card_insert_of_notMem hy,
      ← le_div_iff₀ (pow_pos hε j)]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    rintro ⟨a, b⟩ hab
    obtain rfl : a + b = j := Finset.mem_antidiagonal.mp hab
    rw [eval_mul, norm_mul, le_div_iff₀ (by positivity), pow_add, mul_mul_mul_comm,
      pow_succ']
    refine mul_le_mul ?_ (ih (fun z hz => hs z (Finset.mem_insert_of_mem hz)) b)
      (by positivity) hε.le
    match a with
    | 0 => simpa [dist_eq_norm] using hs y (Finset.mem_insert_self _ _)
    | 1 => simp
    | a+2 =>
      rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by simp)]
      simpa using hε.le

private lemma near_root {K : Type*} [NormedField K] [IsAlgClosed K]
    (P : K[X]) (hP : 0 < P.natDegree) (x : K) {δ : ℝ} (hδ : 0 < δ)
    (h : ‖eval x P‖ ≤ ‖P.leadingCoeff‖ * δ ^ P.natDegree) :
    ∃ y ∈ P.roots, dist x y ≤ δ := by
  by_contra! hf
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots, norm_mul, hs.natDegree_eq_card_roots,
    mul_le_mul_iff_right₀ (norm_pos_iff.mpr
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)))] at h
  apply h.not_gt
  rw [hs.natDegree_eq_card_roots] at hP
  clear h
  generalize P.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp at hP
  | @cons a s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ',
      ← dist_eq_norm]
    refine mul_lt_mul (hf a (by simp)) ?_ (by positivity) dist_nonneg
    by_cases he : s = 0
    · simp [he]
    · exact (ih (Multiset.card_pos.mpr he) (fun z hz => hf z (by simp [hz]))).le

variable {p} (H : Subgroup (Gp p))

private lemma orbit_finite (x : PadicAlgCl p) : (MulAction.orbit H x).Finite := by
  classical
  refine ((minpoly ℚ_[p] x).aroots (PadicAlgCl p)).toFinset.finite_toSet.subset ?_
  rintro - ⟨g, rfl⟩
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),
      by change aeval (g.val x) _ = _; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩)

private lemma reduce_orbit (k : ℕ) (x : PadicAlgCl p)
    (hl : p.val^k ≤ (MulAction.orbit H x).ncard)
    (hu : (MulAction.orbit H x).ncard ≤ p.val^(k+1))
    {ε : ℝ} (hε : 0 < ε) (hx : ∀ g : H, dist x (g.val x) ≤ ε) :
    ∃ y : PadicAlgCl p, (MulAction.orbit H y).ncard ≤ p.val^k ∧
      dist x y ≤ (p.val : ℝ) ^ ((p.val : ℝ)^k)⁻¹ * ε := by
  classical
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.2.pos
  let s := (orbit_finite H x).toFinset
  rw [Set.ncard_eq_toFinset_card _ (orbit_finite H x)] at hl hu
  let F := ∏ y ∈ s, (X - C y)
  have hd : F.natDegree = s.card := by
    unfold F
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hmon : F.coeff s.card = 1 := by
    rw [← hd]
    exact monic_prod_X_sub_C id s
  let P := hasseDeriv (s.card - p.val^k) F
  have hdeg : P.natDegree = p.val^k := by
    unfold P
    rw [natDegree_hasseDeriv, hd, Nat.sub_sub_self hl]
  have hlead : P.leadingCoeff = s.card.choose (p.val^k) := by
    rw [leadingCoeff, hdeg]
    unfold P
    rw [hasseDeriv_coeff, Nat.add_sub_of_le hl, Nat.choose_symm hl, hmon, mul_one]
  have hpos : 0 < P.natDegree := hdeg.symm ▸ pow_pos p.2.pos _
  have hest : ‖eval x P‖ ≤ ε^(p.val^k) := by
    apply le_of_mul_le_mul_right _ (pow_pos hε (s.card - p.val^k))
    rw [← pow_add, Nat.add_sub_of_le hl]
    refine hasse_est hε x s ?_ _
    intro y hy
    obtain ⟨g, rfl⟩ := (orbit_finite H x).mem_toFinset.mp hy
    exact hx g
  have hev : ‖eval x P‖ ≤ ‖P.leadingCoeff‖ *
      ((p.val : ℝ) ^ ((p.val : ℝ)^k)⁻¹ * ε) ^ P.natDegree := by
    rw [hlead, hdeg, mul_pow, ← Real.rpow_mul_natCast hp.le, Nat.cast_pow,
      inv_mul_cancel₀ (pow_pos hp k).ne', Real.rpow_one]
    refine hest.trans ?_
    convert mul_le_mul_of_nonneg_right (leading_est p hl hu)
      (show 0 ≤ (p.val : ℝ) * ε^(p.val^k) by positivity) using 1
    rw [inv_mul_cancel_left₀ hp.ne']
  obtain ⟨y, hy, hxy⟩ := near_root P hpos x (by positivity) hev
  refine ⟨y, ?_, hxy⟩
  rw [Set.ncard_eq_toFinset_card _ (orbit_finite H y), ← hdeg,
    (IsAlgClosed.splits P).natDegree_eq_card_roots]
  refine le_trans (Finset.card_le_card ?_) P.roots.toFinset_card_le
  intro z hz
  obtain ⟨g, rfl⟩ := (orbit_finite H y).mem_toFinset.mp hz
  let f := g.val.toRingEquiv.toRingHom
  have hf : F.map f = F := by
    unfold F
    rw [Polynomial.map_prod]
    refine Finset.prod_bijective (g • ·) g.val.bijective ?_ ?_
    · intro a
      rw [(orbit_finite H x).mem_toFinset, (orbit_finite H x).mem_toFinset]
      refine ⟨MulAction.mem_orbit_of_mem_orbit g, fun h => ?_⟩
      simpa using MulAction.mem_orbit_of_mem_orbit g⁻¹ h
    · intro a _
      rw [Polynomial.map_sub, map_X, map_C]
      rfl
  have hm : P.map f = P := by
    calc
      P.map f = hasseDeriv (s.card - p.val^k) (F.map f) := by
        unfold P
        ext
        rw [coeff_map, hasseDeriv_coeff, hasseDeriv_coeff, coeff_map,
          map_mul, map_natCast]
      _ = P := by rw [hf]
  rw [Multiset.mem_toFinset, mem_roots (ne_zero_of_natDegree_gt hpos)]
  change P.eval (f y) = 0
  rw [← hm, eval_map_apply, (mem_roots (ne_zero_of_natDegree_gt hpos)).mp hy, map_zero]

lemma Cp.ax_bound (x : Cp p) {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ g ∈ H, dist x (g • x) ≤ ε) :
    ∃ y : PadicAlgCl p, (∀ g ∈ H, g y = y) ∧
      dist x (algebraMap _ _ y) ≤ (p.val : ℝ)^2 * ε := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.2.one_lt
  let r := fun k : ℕ => (p.val : ℝ) ^ (2 / (p.val : ℝ)^k) * ε
  have hr (k : ℕ) : ε ≤ r k :=
    le_mul_of_one_le_left hε.le (Real.one_le_rpow hp.le (by positivity))
  have hd (a b : PadicAlgCl p) :
      dist (algebraMap _ (Cp p) a) (algebraMap _ _ b) = dist a b := by
    rw [dist_eq_norm, ← map_sub, norm_algebraMap', dist_eq_norm]
  obtain ⟨k, a, ha, hka⟩ : ∃ (k : ℕ) (a : PadicAlgCl p),
      dist x (algebraMap _ _ a) ≤ r k ∧ (MulAction.orbit H a).ncard ≤ p.val^k := by
    obtain ⟨a, ha⟩ := (Cp.denseRange p).exists_dist_lt x hε
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (MulAction.orbit H a).ncard p.2.one_lt
    exact ⟨k, a, ha.le.trans (hr _), hk.le⟩
  induction k generalizing a with
  | zero =>
    refine ⟨a, ?_, by simpa [r] using ha⟩
    rw [pow_zero, Set.ncard_eq_toFinset_card _ (orbit_finite H a), Finset.card_le_one] at hka
    simp only [Set.Finite.mem_toFinset] at hka
    intro g hg
    exact hka _ ⟨⟨g, hg⟩, rfl⟩ _ (MulAction.mem_orbit_self _)
  | succ k ih =>
    have hpos := hε.trans_le (hr (k+1))
    have hstep : (p.val : ℝ) ^ ((p.val : ℝ)^k)⁻¹ * r (k+1) ≤ r k := by
      unfold r
      rw [← mul_assoc, ← Real.rpow_add (by positivity)]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp.le ?_) hε.le
      have hp' : (2 : ℝ) ≤ p.val := by exact_mod_cast p.2.two_le
      rw [pow_succ]
      field_simp
      linarith
    have hak := ha.trans (le_trans (le_mul_of_one_le_left hpos.le
      (Real.one_le_rpow hp.le (by positivity))) hstep)
    rcases le_total (MulAction.orbit H a).ncard (p.val^k) with hl | hl
    · exact ih _ hak hl
    have horb (g : H) : dist a (g.val a) ≤ r (k+1) := by
      rw [← hd, ← Cp.smul_algebraMap]
      refine (dist_triangle_max _ x _).trans (max_le ((dist_comm _ _).trans_le ha)
        ((dist_triangle_max _ (g.val • x) _).trans (max_le
          ((hx _ g.property).trans (hr _)) ?_)))
      rw [dist_smul]
      exact ha
    obtain ⟨b, hb, hab⟩ := reduce_orbit H k a hl hka hpos horb
    exact ih b ((dist_triangle_max _ _ _).trans (max_le hak (by rw [hd]; exact hab.trans hstep))) hb

lemma Cp.ax {x : Cp p} (hx : ∀ g ∈ H, g • x = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : PadicAlgCl p, (∀ g ∈ H, g y = y) ∧ dist x (algebraMap _ _ y) < ε := by
  have hp : 0 < (p.val : ℝ)^2 := pow_pos (by exact_mod_cast p.2.pos) _
  have hδ := div_pos (half_pos hε) hp
  obtain ⟨y, hy, hy'⟩ := ax_bound H x hδ (fun g hg => by rw [hx g hg, dist_self]; exact hδ.le)
  rw [mul_div_cancel₀ _ hp.ne'] at hy'
  exact ⟨y, hy, hy'.trans_lt (half_lt_self hε)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

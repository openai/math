module

public import OAI.NumberTheory.EffectiveVojta.Transfer.AuxiliaryExpansion

/-!
# Comparing gain bounds under expansion

The full bound is assumed for the expanded menu (possibly only if integral).
This gives a bound in the original menu if at each place we can choose an
expansion with suitable costs. Integrality and costs may be checked on a
`target` expansion, *before* perturbing for independence.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

/-- Negligible loss after varying the denominator of the error budget. -/
theorem minor_of_error {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H B x : K} (h : Unlimited H) (hB : Modest H B)
    (hx : ∀ n : ℕ, 0 < n → Minor H (x - B / n)) : Minor H x := by
  intro k
  obtain ⟨m, hm⟩ := hB
  let n := 2 * k * m + 1
  have hn : 0 < n := Nat.succ_pos _
  have h1 := hx n hn (2 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 : 2 * k * (B / n) ≤ H := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm H]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h.nonneg
    exact_mod_cast (Nat.le_succ _ : 2 * k * m ≤ n)
  linarith only [h1, h2]

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

private theorem height_zpow_le (x : M.Q) (n : ℤ) :
    M.height (x ^ n) ≤ n.natAbs * M.height x := by
  have hn (k : ℕ) : M.height (x ^ k) ≤ k * M.height x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (M.height_mul_le _ _).trans (add_le_add_left ih _)
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hn n
  | negSucc n => rw [zpow_negSucc, M.height_inv]; exact hn n.succ

namespace Expansion
variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]
variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

private def factor (u : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => u (e.key p i) ^ e.n p i) u

private theorem coords_mul (r u : J → M.Q) (p) :
    e.coords (r * u) p = e.coords r p * e.factor u p := by
  funext k
  cases k with
  | inl i =>
    simp only [coords, factor, Pi.mul_apply, Sum.elim_inl, z_mul, mul_zpow, mul_assoc]
  | inr j => exact e.z_mul ..

private theorem factor_ne {u : J → M.Q} (hu : ∀ j, u j ≠ 0) (p k) :
    e.factor u p k ≠ 0 := by
  cases k with
  | inr j => exact hu j
  | inl i => exact zpow_ne_zero _ (hu _)

/-- Weight of the perturbation effect. -/
private def wt (p : A × B) : I ⊕ J → ℕ :=
  Sum.elim (fun i => (e.n p i).natAbs) (fun _ => 1)

private theorem factor_small {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) (p k) :
    M.height (e.factor u p k) ≤ e.wt p k * (H / N) := by
  cases k with
  | inr j =>
    simp only [wt, Sum.elim_inr, Nat.cast_one, one_mul]
    exact (hu j).2.2
  | inl i =>
    exact (height_zpow_le _ _).trans
      (mul_le_mul_of_nonneg_left (hu _).2.2 (Nat.cast_nonneg _))

variable [Fintype A] [Fintype J] [Fintype B]

private def budget : M.R :=
  ∑ p, ∑ k, 2 * (e.wt p k * H)

private theorem budget_modest : Modest H e.budget :=
  Modest.sum fun _ _ => Modest.sum fun _ _ => (Limited.ofNat 2).mul_modest
    ((Limited.natCast _).mul_modest (Modest.self h.nonneg))

private theorem mean_factors {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) :
    M.mean (∑ p, full (e.factor u p)) ≤ e.budget / N := by
  simp only [mean_sum, budget, Finset.sum_div]
  refine Finset.sum_le_sum fun p _ =>
    (mean_full_le _).trans (Finset.sum_le_sum fun k _ => ?_)
  simp only [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (e.factor_small hu p k) zero_le_two

/-- If `g` can be covered using expansions with the target `r`, its mean
is negligible (upper bound). This uses the full gain bound for genuine
menus obtained by small perturbations. We only need the integrality variant
when all expansion exponents are one. -/
theorem compare [Finishing M] [Nonempty B] {integral : Prop}
    (hb : FullBound h integral)
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    (hi : integral → (∀ p i, e.n p i = 1) ∧ ∀ p k, Whole (e.coords r p k))
    {g : M.Cost .rat}
    (hg : ∀ v, ∃ p : A × B, g v ≤ M.logAbs (P.j p.1) v - full (e.coords r p) v) :
    Minor H (M.mean g) := by
  classical
  refine minor_of_error h e.budget_modest fun N hN => ?_
  obtain ⟨u, P', hu, hy, hj⟩ := e.exists_menu hr hm hN
  have hi' (hi₀ : integral) : P'.Integral := by
    intro p k
    rw [hy, coords_mul]
    refine AuxiliaryLaws.mul ((hi hi₀).2 p k) ?_
    cases k with
    | inl i =>
      rw [factor, Sum.elim_inl, (hi hi₀).1, zpow_one]
      exact (hu _).2.1
    | inr j => exact (hu j).2.1
  let err := ∑ p, full (e.factor u p)
  refine (hb P' hi' (g - err) ?_).of_le ?_
  · intro v
    obtain ⟨p, hp⟩ := hg v
    have hs : full (e.factor u p) ≤ err :=
      Finset.single_le_sum (fun i _ => full_nonneg (e.factor u i)) (Finset.mem_univ p)
    have hc : full (P'.y p) ≤ full (e.coords r p) + err := by
      rw [hy, e.coords_mul]
      exact (full_mul_le _ _ (e.coords_ne hr p) (e.factor_ne (fun j => (hu j).1) p)).trans
        (add_le_add_right hs _)
    have hv := Cost.le_iff.mp hc v
    rw [Cost.add_apply] at hv
    refine ⟨p, ?_⟩
    rw [hj, Cost.sub_apply]
    linarith only [hp, hv]
  · simpa only [mean_sub] using sub_le_sub_left (e.mean_factors hu) (M.mean g)

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

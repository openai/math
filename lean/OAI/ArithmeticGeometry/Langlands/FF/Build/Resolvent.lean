module

public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
public import OAI.ArithmeticGeometry.Langlands.FF.Witt

/-!
# Surjectivity of shifted Frobenius
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open Filter Topology
open B

namespace Resolvent

open NumberTheory.Langlands

private lemma decay {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hr' : r < 1)
    {p : ℕ} (hp : 1 < p) :
    Tendsto (fun i : ℕ => a^(i+1) * r^(p^i - 1)) atTop (𝓝 0) := by
  refine (summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 by norm_num) ?_)
    |>.tendsto_atTop_zero
  have t : Tendsto (fun i : ℕ => a * r^(p^i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp
        (tendsto_pow_atTop_atTop_of_one_lt hp)).const_mul a
  filter_upwards [t.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ a (i+1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show a * r^(p^i) ≤ 1/2 from le_of_lt hi)
    (by positivity))
  rw [mul_mul_mul_comm a, ← pow_add, mul_comm a (a^_)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one hr.le hr'.le
  rw [pow_succ]
  have := Nat.mul_le_mul_left (p^i) hp
  omega

private lemma telescope {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {u v : ℕ → G} {a b x : G}
    (ha : HasSum u a) (hb : HasSum v b) (hz : u 0 = x) (h : ∀ i, u (i+1) = v i) :
    a - b = x := by
  rw [← ha.tsum_eq, ha.summable.tsum_eq_zero_add, tsum_congr h, hb.tsum_eq, hz,
    add_sub_cancel_right]

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {c : ℚ_[p]}
local notation "A" => B p R Region.allPlus
local notation "φ" => frob p R

private def good (c : ℚ_[p]) (K : ℝ → ℝ) (x : A) : Prop :=
  ∃ y, φ y - c • y = x ∧ ∀ s : ℝ, 0 < s → gauss s y ≤ K s * gauss s x

private lemma atoms (hc : c ≠ 0) (hc' : ‖c‖ < 1) :
    ∃ K : ℝ → ℝ, (∀ s, 0 < s → 0 ≤ K s) ∧
      ∀ a : R, ‖a‖ ≤ 1 → good c K (teich p .allPlus a) := by
  let r (s : ℝ) := (1/2:ℝ)^s
  have hr (s) : 0 < r s := by unfold r; positivity
  let M (s : ℝ) (i : ℕ) :=
    max (‖c‖^i * (r s)⁻¹) (‖c⁻¹‖^(i+1) * (r s)^(p^i-1))

  have lim (s) (hs : 0 < s) : Tendsto (M s) atTop (𝓝 0) := by
    simpa only [zero_mul, max_self, M] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc').mul_const
      (r s)⁻¹).max (decay (norm_nonneg c⁻¹) (hr s)
        (Real.rpow_lt_one (by norm_num) (by norm_num) hs) (Fact.out : p.Prime).one_lt)
  let K (s : ℝ) := ⨆ i, M s i
  have km (s) (hs : 0 < s) (i) : M s i ≤ K s := le_ciSup (lim s hs).bddAbove_range i
  have kp (s) (hs : 0 < s) : 0 ≤ K s := by
    refine le_trans ?_ (km s hs 0)
    exact le_max_of_le_left (mul_nonneg (by positivity) (inv_nonneg.mpr (hr s).le))
  refine ⟨K,kp,fun a ha => ?_⟩
  let x := teich p .allPlus a
  have gx (s) (hs : 0 < s) : gauss s x = ‖a‖ ^ s :=
    gauss_teich (Region.mem_allPlus.mpr hs) _ fun _ => ha
  suffices make : ∃ f : ℕ → A,
      (∀ i s, 0 < s → gauss s (f i) ≤ M s i * gauss s x) ∧
      (∀ y, HasSum f y → φ y - c • y = x) by
    obtain ⟨f,hf,eq⟩ := make
    have summ : Summable f := by
      rw [B.summable_iff]
      intro s hs
      rw [Nat.cofinite_eq_atTop]

      refine squeeze_zero (fun _ => gauss_nonneg ..) (fun i => hf i s hs) ?_
      simpa using (lim s hs).mul_const (gauss s x)
    exact ⟨_,eq _ summ.hasSum,fun s hs => gauss_tsum_le
      (mul_nonneg (kp s hs) (gauss_nonneg ..)) fun i => (hf i s hs).trans
        (mul_le_mul_of_nonneg_right (km s hs i) (gauss_nonneg ..))⟩
  rcases le_total ‖a‖ (1/2) with h|h
  · refine ⟨fun i => -(c⁻¹ ^ (i+1) • (φ ^ i) x), fun i s hs => ?_, fun y hy => ?_⟩
    · rw [gauss_neg, gauss_smul, norm_pow, ← zpow_natCast φ, gauss_frob_zpow hs, zpow_natCast]
      have p1 : 1 ≤ p^i := one_le_pow₀ (Fact.out : p.Prime).one_lt.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (gauss_nonneg ..))
      rw [gx _ (mul_pos hs (pow_pos (p_pos p) _)), gx s hs, ← Nat.cast_pow,
        Real.rpow_mul_natCast (norm_nonneg _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      conv_lhs => rw [← Nat.sub_add_cancel p1, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow (norm_nonneg _) h hs.le) _) (by positivity)
    · rw [show φ y - c • y = -(c • y) - -φ y by abel]
      refine telescope (hy.const_smul c).neg (hy.map φ continuous_frob).neg ?_ ?_
      · simp [smul_smul, hc]
      · intro i
        simp only [Function.comp_apply, map_neg, map_smul, smul_neg, neg_neg, smul_smul,
          pow_succ' c⁻¹ (i+1), mul_inv_cancel_left₀ hc, pow_succ' φ, AlgEquiv.mul_apply]

  · refine ⟨fun i => c^i • (φ ^ (-1 - (i:ℤ))) x, fun i s hs => ?_, fun y hy => ?_⟩
    · rw [gauss_smul, norm_pow, gauss_frob_zpow hs]
      have ht := mul_pos hs (zpow_pos (p_pos p) (-1 - (i:ℤ)))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (gauss_nonneg ..))
      rw [gx _ ht, gx s hs, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Real.rpow_le_one (norm_nonneg _) ha ht.le).trans ?_
      rw [le_inv_mul_iff₀ (hr s), mul_one]
      exact Real.rpow_le_rpow (by norm_num) h hs.le
    · have shift (m : ℤ) : φ ((φ ^ m) x) = (φ ^ (1 + m)) x := by
        rw [zpow_add, zpow_one, AlgEquiv.mul_apply]
      refine telescope (hy.map φ continuous_frob) (hy.const_smul c) ?_ ?_
      · rw [Function.comp_apply, pow_zero, one_smul, shift]; simp
      · intro i
        rw [Function.comp_apply, map_smul, shift, show 1 + (-1 - ((i+1:ℕ):ℤ)) = -1 - i by omega,
          pow_succ', smul_smul]

variable {K : ℝ → ℝ}

private lemma good.smul (d : ℚ_[p]) {x : A} (h : good c K x) : good c K (d • x) := by
  obtain ⟨y,eq,b⟩ := h
  refine ⟨d • y, ?_, fun s hs => ?_⟩
  · rw [map_smul, smul_comm c, ← smul_sub, eq]
  · rw [gauss_smul, gauss_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (b s hs) (norm_nonneg _)

private lemma lift_sum {ι : Type} {x : A} {f : ι → A}
    (hf : HasSum f x) (h : ∀ i, good c K (f i)) :
    ∃ y, φ y - c • y = x ∧ ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 ≤ r →
      (∀ i, K s * gauss s (f i) ≤ r) → gauss s y ≤ r := by
  choose g eq b using h
  have hg : Summable g := by
    apply B.summable_iff.mpr
    intro s hs
    refine squeeze_zero (fun _ => gauss_nonneg ..) (fun i => b i s hs) ?_
    simpa using (B.summable_iff.mp hf.summable s hs).const_mul (K s)
  refine ⟨_, ?_, fun s hs r hr hr' => gauss_tsum_le hr fun i => (b i s hs).trans (hr' i)⟩
  exact ((hg.hasSum.map φ continuous_frob).sub (hg.hasSum.const_smul c)).unique
    (by simpa [Function.comp, eq])

open NumberTheory.Langlands.Witt
variable [WittData]

theorem surjective (hc : c ≠ 0) (hc' : ‖c‖ < 1) (x : A) :
    ∃ y, φ y - c • y = x := by
  obtain ⟨K,hK,atom⟩ := atoms (R := R) hc hc'
  let r := ofLaurent p R .allPlus
  have base (z) (hz : z ∈ Set.range r) : good c K z := by
    obtain ⟨z,rfl⟩ := hz
    obtain ⟨y,e,b⟩ := lift_sum (hasSum_ofLaurent (I := .allPlus) z)
      (fun i => (atom _ (z.digit i).property).smul _)
    refine ⟨y,e,fun s hs => b s hs _ (mul_nonneg (hK s hs) (gauss_nonneg ..)) fun i =>
      mul_le_mul_of_nonneg_left ?_ (hK s hs)⟩
    have hs' := Region.mem_allPlus.mpr hs
    rw [gauss_smul, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg,
      gauss_teich hs' _ (fun _ => (z.digit i).property)]
    exact (gauss_ofLaurent_le_iff hs' z _).mp le_rfl i
  obtain ⟨f,hf,lim⟩ := mem_closure_iff_seq_limit.mp (denseRange_ofLaurent trivial x)
  have null : Tendsto (fun n => f (n+1) - f n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa [Function.comp_def] using (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  have sum : HasSum (fun n => f (n+1) - f n) (x - f 0) := by

    apply (B.summable_iff.mpr (B.tendsto_zero_iff.mp null)).hasSum_iff_tendsto_nat.mpr
    simpa only [Finset.sum_range_sub] using lim.sub_const (f 0)
  obtain ⟨y,hy,-⟩ := lift_sum sum fun n =>
    base _ (r.range.sub_mem (hf (n+1)) (hf n))
  obtain ⟨z,hz,-⟩ := base _ (hf 0)
  refine ⟨y + z, ?_⟩
  rw [map_add, smul_add, add_sub_add_comm, hy, hz, sub_add_cancel]

theorem pow_surjective (n : ℕ) (hn : 0 < n) (x : A) :
    ∃ y, φ y - p^n * y = x := by
  have hc : (p : ℚ_[p])^n ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hc' : ‖(p : ℚ_[p])^n‖ < 1 := by
    rw [norm_pow, Padic.norm_p]
    exact pow_lt_one₀ (inv_pos.mpr (p_pos p)).le (inv_lt_one_of_one_lt₀ (one_lt_p p)) hn.ne'
  simpa [Algebra.smul_def] using surjective hc hc' x

end Resolvent

end OAI.ArithmeticGeometry.Langlands.FF.Build

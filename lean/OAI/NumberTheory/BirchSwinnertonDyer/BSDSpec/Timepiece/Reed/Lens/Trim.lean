module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.LensAPI

/-!
# Estimates for normalizing the scales

* Rounding the thresholds doesn't change the limiting fee.
* Nor does going to a nearby scale with slightly increased degrees.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens

open BSD BSD.Common.Hodge
open Filter Topology
open scoped Classical

variable {p : Nat.Primes} {M I : Type} [Fintype I]
variable {F G : Finset (Test (Cp p) M)}
variable {a : I → M} {n m : I → ℕ} {k : ℝ}

/-- Fee at exact thresholds, given degrees. -/
@[expose] def charge (a : I → M) (n : I → ℕ) (F : Finset (Test (Cp p) M)) (k : ℝ) :=
  fee a n F (fun T => k * T.cost) k

variable {α : Type} {l : Filter α}

theorem round_charge {σ : α → Scale I} {x : ℝ} (hk : Tendsto (fun i => (σ i).k) l atTop)
    (hx : Tendsto (fun i => charge a (σ i).n F (σ i).k) l (𝓝 x)) :
    Tendsto (fun i => sInf (detCosts p (σ i) (lattice p a F (σ i))) /
      ((σ i).k * Nat.card (Box (σ i).n))) l (𝓝 x) := by
  simp only [det_eq]
  let r i (T : Test (Cp p) M) : ℝ := (σ i).k * T.cost
  have h := tendsto_close (F := F) (a := a) (n := fun i => (σ i).n)
    (r := fun i T => (⌈r i T⌉ : ℤ)) (s := r) (k := fun i => (σ i).k) (l := l)
    (Eventually.of_forall (fun i => (σ i).pos))
    (fun T _ => squeeze_zero
      (fun i => div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) (σ i).pos.le)
      (fun i => div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le)
        (σ i).pos.le)
      (hk.const_div_atTop 1))
  change Tendsto (fun i => fee a (σ i).n F (r i) (σ i).k) _ _ at hx
  simpa only [sub_add_cancel, zero_add, fee, r] using h.add hx

private theorem fixed_marginal (hk : 0 < k) (hn : n ≤ m) (h : F ⊆ G) :
    ((Nat.card (Box n) : ℝ) / Nat.card (Box m)) * (charge a n G k - charge a n F k) ≤
      charge a m G k - charge a m F k := by
  choose c hc using fun i => fresh_center (fun T : G => (T.val.balls (a i)).center)
  apply marginal hk hn c h
  intro T ht
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  have : gain (c i) (T.balls (a i)) = 0 := by
    apply le_antisymm _ (gain_nonneg _ _)
    rw [← WithTop.coe_le_coe, coe_gain]
    exact min_le_of_right_le (hc i ⟨T, ht⟩).le
  rw [this, mul_zero]

theorem trim {d : ℝ} (hk : 0 < k) (hn : n ≤ m) (hd : 0 ≤ d) (h : ∀ T ∈ F, T.cost ≤ d) :
    let r := (Nat.card (Box n) : ℝ) / Nat.card (Box m)
    r * charge a n F k ≤ charge a m F k ∧
      charge a m F k ≤ r * charge a n F k + (1 - r) * d := by
  dsimp only
  constructor
  · have z n : charge (p := p) a n ∅ k = 0 := fee_flat le_rfl hk (by simp [plate])
    simpa only [z, sub_zero] using fixed_marginal (a := a) hk hn (Finset.empty_subset F)
  · have z n : charge a n (insert (.tail d) F) k = d :=
      (fee_tail hk h).trans (max_eq_left hd)
    have t := fixed_marginal (a := a) hk hn (Finset.subset_insert (.tail d) F)
    rw [z, z] at t
    linarith

variable {n' m' : α → I → ℕ} {k' r : α → ℝ} {x : ℝ}

/-- Change scales by a ratio tending to 1. -/
theorem stretch (hk : ∀ᶠ i in l, 0 < k' i) (hr : ∀ᶠ i in l, 0 < r i)
    (h : Tendsto (fun i => r i / k' i) l (𝓝 1))
    (hx : Tendsto (fun i => charge a (m' i) F (r i)) l (𝓝 x)) :
    Tendsto (fun i => charge a (m' i) F (k' i)) l (𝓝 x) := by
  have y : Tendsto (fun i => fee a (m' i) F (fun T => r i * T.cost) (k' i)) l (𝓝 x) := by
    rw [← one_mul x]
    apply (h.mul hx).congr'
    filter_upwards [hr] with i hi
    unfold charge fee
    rw [div_mul_div_comm, mul_left_comm (k' i), mul_div_mul_left _ _ hi.ne']
  have step := tendsto_close (a := a) (n := m') (F := F)
    (r := fun i T => k' i * T.cost) (s := fun i T => r i * T.cost) hk (fun T _ => by
      have t := (h.const_sub 1).mul_const T.cost
      rw [sub_self, zero_mul] at t
      apply t.congr'
      filter_upwards [hk] with i hi
      field_simp)
  simpa only [sub_add_cancel, zero_add, charge] using step.add y

/-- Trim degrees with positive asymptotic ratios. -/
theorem trim_back (hk : Tendsto k' l atTop)
    (hn : ∀ᶠ i in l, n' i ≤ m' i)
    {w : I → ℝ} (hw : ∀ j, 0 < w j)
    (hn' : ∀ j, Tendsto (fun i => (n' i j : ℝ) / k' i) l (𝓝 (w j)))
    (hm' : ∀ j, Tendsto (fun i => (m' i j : ℝ) / k' i) l (𝓝 (w j)))
    (hx : Tendsto (fun i => charge a (m' i) F (k' i)) l (𝓝 x)) :
    Tendsto (fun i => charge a (n' i) F (k' i)) l (𝓝 x) := by
  have hp := hk.eventually (eventually_gt_atTop 0)
  let r i := (Nat.card (Box (n' i)) : ℝ) / Nat.card (Box (m' i))
  have hr : Tendsto r l (𝓝 1) := by
    rw [← Finset.prod_const_one (s := Finset.univ (α := I))]
    simp only [r, boxRatio]
    refine tendsto_finsetProd _ fun j _ => ?_
    let e := hk.const_div_atTop 1
    conv_rhs => rw [← div_self (show w j + 0 ≠ 0 by simpa using (hw j).ne')]
    apply (((hn' j).add e).div ((hm' j).add e) (by simpa using (hw j).ne')).congr'
    filter_upwards [hp] with i hi
    rw [Pi.div_apply, ← add_div, ← add_div, div_div_div_cancel_right₀ hi.ne']
  obtain ⟨d, hd, h⟩ := exists_cap F Test.cost
  have y := hx.sub ((hr.const_sub 1).mul_const d)
  rw [sub_self, zero_mul, sub_zero] at y
  have t : Tendsto (fun i => r i * charge a (n' i) F (k' i)) l (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' y hx ?_ ?_
    · filter_upwards [hp, hn] with i hi hi'
      exact sub_le_iff_le_add.mpr (trim hi hi' hd h).2
    · filter_upwards [hp, hn] with i hi hi'
      exact (trim hi hi' hd h).1
  rw [← div_one x]
  refine (t.div hr one_ne_zero).congr fun i => ?_
  exact mul_div_cancel_left₀ _ (div_pos (box_pos _) (box_pos _)).ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens

module

public import OAI.NumberTheory.ABC.Assembly.Plan
public import OAI.NumberTheory.ABC.ScalePower

/-!
# Making the advance choices
-/

public section

namespace OAI.NumberTheory.ABC

open Real Filter

variable {σ : Scale}

namespace Seed

variable (seed : Seed σ)

theorem two_le_s : 2 ≤ seed.s := le_trans (by norm_num) seed.s_lo

theorem s_pos : 0 < seed.s := lt_of_lt_of_le (by decide) seed.two_le_s

instance : NeZero seed.s := ⟨seed.s_pos.ne'⟩

theorem pow_le_k : σ.S ^ 225 ≤ seed.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans seed.k_lo)

theorem one_le_k : 1 ≤ seed.k := (one_le_pow₀ σ.S_gt_one.le).trans seed.pow_le_k

theorem k_pos : 0 < seed.k := zero_lt_one.trans_le seed.one_le_k

theorem k_le_div (i) : seed.k ≤ seed.H i / seed.k := by
  rw [le_div_iff₀ seed.k_pos, ← pow_two]
  exact seed.H_ge_sq i

theorem one_le_H (i) : 1 ≤ seed.H i := (one_le_pow₀ seed.one_le_k).trans (seed.H_ge_sq i)

theorem H_pos (i) : 0 < seed.H i := zero_lt_one.trans_le (seed.one_le_H i)

end Seed

namespace Assembly

/-- Put a scale on our geometric grid. -/
theorem exists_grid_scale {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)

/-- Choose signs using the moment lemma, then the hub scale and every
endpoint on its geometric grid. -/
theorem plan_exists (signs : Polar.SignsStatement) (seed : Seed σ) : Nonempty (Plan seed) := by
  obtain ⟨A, hs, hm⟩ :=
    signs seed.Q seed.two_le_Q seed.power_two seed.Axis σ.n seed.card_le_Q seed.n_mult
  have hs' : (1:ℝ) ≤ seed.s := by exact_mod_cast seed.s_pos
  have S := σ.S_pos
  obtain ⟨hub, grid_hub, lo, hi⟩ := exists_grid_scale (u := 100 * σ.S ^ 196) (x := σ.S ^ 214)
    hs' (by positivity) (σ.mul_power_le (by norm_num) (by decide))
  have lower (i) : hub ≤ 10 * (seed.H i / seed.k) := by
    calc
      _ ≤ 2 * σ.S ^ 214 := hi
      _ ≤ 10 * (seed.H i / seed.k) := by
        gcongr
        · norm_num
        · exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide : 214 ≤ 225)).trans
            (seed.pow_le_k.trans (seed.k_le_div i))
  choose far grid_far lo' hi' using
    fun i => exists_grid_scale hs' (lt_of_lt_of_le (by positivity) lo) (lower i)
  refine ⟨⟨A,hs,hm,_,hub,far,rfl,grid_hub,lo,hi,grid_far,lo',fun i => ?_⟩⟩
  calc
    _ ≤ _ := hi' i
    _ = _ := by ring

private theorem rounded (c : ℝ) (hc : 0 < c) (L : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      ∃ q : ℕ, L ≤ q ∧ q ≤ T ^ 2 ∧ c * q ≤ T ∧ (T : ℝ) ≤ 2 * c * q := by
  have hu : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun T : ℕ => (T : ℝ) / (2*c)) atTop atTop :=
    hu.atTop_div_const (by positivity)
  filter_upwards [hv.eventually (eventually_ge_atTop (L : ℝ)),
    hv.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (1 / c))] with T hL h1 hc'
  set x := (T : ℝ) / (2*c)
  have h : (⌈x⌉₊ : ℝ) ≤ (T : ℝ) / c := by
    calc
      _ ≤ x + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ x + x := by gcongr
      _ = _ := by dsimp [x]; field_simp; ring
  refine ⟨⌈x⌉₊, ?_, ?_, by rwa [mul_comm, ← le_div_iff₀ hc], ?_⟩
  · exact_mod_cast hL.trans (Nat.le_ceil x)
  · have hh : (T : ℝ) / c ≤ T ^ 2 := by
      rw [div_eq_mul_one_div, pow_two]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
    exact_mod_cast h.trans hh
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil x)

/-- Choose a suitable multiplicity `q`, from any cofinal tail. -/
theorem eventually_fit (σ : Scale) {p : ℕ → Prop} (h : ∀ᶠ q in atTop, p q) :
    ∀ᶠ T in atTop, ∃ q, Fits σ T q ∧ p q := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  filter_upwards [rounded (σ.gamma * σ.n) (mul_pos σ.gamma_pos (Nat.cast_pos.mpr σ.n_pos))
    L] with T hT
  obtain ⟨q,hq,hle,hlo,hhi⟩ := hT
  rw [← mul_assoc 2 σ.gamma] at hhi
  exact ⟨q, ⟨(hL q hq).1, hle, hlo, hhi⟩, (hL q hq).2⟩

end Assembly
end OAI.NumberTheory.ABC

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountDefs

/-! Basic properties of rates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
open scoped ENNReal

namespace BSD.P2.Count

variable {σ : Scale}


private theorem log_mono_nat {n m : ℕ} (h : n ≤ m) : Real.log n ≤ Real.log m := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases m.eq_zero_or_pos with rfl | hm
    · exact le_rfl
    · simpa using Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private theorem log_nonneg_nat (n : ℕ) : 0 ≤ Real.log n := by
  simpa using log_mono_nat (Nat.zero_le n)

theorem tendsto_rate (σ : Scale) (a : ℕ → ℕ) :
    Tendsto (fun n => ENNReal.ofReal (Real.log (a n) / σ.s n)) σ.f (𝓝 (rate σ a)) :=
  (σ.u.map _).le_nhds_lim

theorem rate_mono {a b : ℕ → ℕ} (h : a ≤ᶠ[σ.f] b) : rate σ a ≤ rate σ b := by
  refine le_of_tendsto_of_tendsto (tendsto_rate σ a) (tendsto_rate σ b) ?_
  exact h.mono fun n hn => ENNReal.ofReal_le_ofReal <|
    div_le_div_of_nonneg_right (log_mono_nat hn) (σ.s_pos n).le

theorem rate_congr {a b : ℕ → ℕ} (h : a =ᶠ[σ.f] b) : rate σ a = rate σ b :=
  le_antisymm (rate_mono h.le) (rate_mono h.ge)

theorem rate_const (σ : Scale) (n : ℕ) : rate σ (fun _ => n) = 0 := by
  apply tendsto_nhds_unique (tendsto_rate σ _)
  simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x := Real.log n) |>.div_atTop σ.s_top)


theorem rate_of_tendsto {a : ℕ → ℕ} {t : ℝ}
    (h : Tendsto (fun n => Real.log (a n) / σ.s n) σ.f (𝓝 t)) : rate σ a = ENNReal.ofReal t :=
  tendsto_nhds_unique (tendsto_rate _ _) (ENNReal.tendsto_ofReal h)

theorem tendsto_rate_real {a : ℕ → ℕ} (h : rate σ a ≠ ∞) :
    Tendsto (fun n => Real.log (a n) / σ.s n) σ.f (𝓝 (rate σ a).toReal) :=
  ((ENNReal.tendsto_toReal h).comp (tendsto_rate _ _)).congr fun _ =>
    ENNReal.toReal_ofReal (div_nonneg (log_nonneg_nat _) (σ.s_pos _).le)

theorem rate_mul {a b : ℕ → ℕ}
    (ha : ∀ᶠ n in σ.f, 0 < a n) (hb : ∀ᶠ n in σ.f, 0 < b n) :
    rate σ (fun n => a n * b n) = rate σ a + rate σ b := by
  apply tendsto_nhds_unique (tendsto_rate _ _)
  apply ((tendsto_rate σ a).add (tendsto_rate σ b)).congr'
  filter_upwards [ha, hb] with n ha' hb'
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div,
    ENNReal.ofReal_add (div_nonneg (log_nonneg_nat _) (σ.s_pos _).le)
      (div_nonneg (log_nonneg_nat _) (σ.s_pos _).le)]

theorem rate_max (σ : Scale) (a b : ℕ → ℕ) :
    rate σ (fun n => max (a n) (b n)) = max (rate σ a) (rate σ b) := by
  apply tendsto_nhds_unique (tendsto_rate _ _)

  refine ((tendsto_rate σ a).max (tendsto_rate σ b)).congr fun n => ?_
  have h : Monotone fun c : ℕ => ENNReal.ofReal (Real.log c / σ.s n) := fun _ _ h =>
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (log_mono_nat h) (σ.s_pos n).le)
  exact (h.map_max).symm

theorem rate_max_one (σ : Scale) (a : ℕ → ℕ) :
    rate σ (fun n => max (a n) 1) = rate σ a := by
  rw [rate_max _ _ (fun _ => 1), rate_const, max_eq_left zero_le]

theorem rate_mul_le (σ : Scale) (a b : ℕ → ℕ) :
    rate σ (fun n => a n * b n) ≤ rate σ a + rate σ b := by
  rw [← rate_max_one σ a, ← rate_max_one σ b, ← rate_mul]
  · exact rate_mono (Eventually.of_forall fun n =>
      Nat.mul_le_mul (le_max_left ..) (le_max_left ..))
  all_goals exact Eventually.of_forall fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..)


variable {I J A B C : ℕ → Type}

theorem cost_congr {x y : ∀ n, I n → A n} (h : ∀ᶠ n in σ.f, x n = y n) :
    cost σ x = cost σ y :=
  rate_congr (h.mono fun _ hn => congrArg (fun z => (Set.range z).ncard) hn)

theorem cost_le_of_subset [∀ n, Finite (J n)] {x : ∀ n, I n → A n} {y : ∀ n, J n → A n}
    (h : ∀ᶠ n in σ.f, Set.range (x n) ⊆ Set.range (y n)) : cost σ x ≤ cost σ y :=
  rate_mono (h.mono fun _ hn => Set.ncard_le_ncard hn (Set.finite_range _))

theorem cost_const (σ : Scale) (I : ℕ → Type) (x : ∀ n, A n) :
    cost σ (fun n (_ : I n) => x n) = 0 := by
  refine le_antisymm ((rate_mono (Eventually.of_forall fun n => ?_)).trans
    (rate_const σ 1).le) zero_le
  rw [← Set.ncard_singleton (x n)]
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun _ => rfl) (Set.finite_singleton _)

section

variable (σ) [∀ n, Finite (I n)]

theorem cost_map_le (x : ∀ n, I n → A n) (f : ∀ n, A n → B n) :
    cost σ (fun n i => f n (x n i)) ≤ cost σ x := by
  refine rate_mono (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Set.range_comp']
  exact Set.ncard_image_le (Set.finite_range _)

theorem cost_reindex_le (x : ∀ n, I n → A n) (f : ∀ n, J n → I n) :
    cost σ (fun n j => x n (f n j)) ≤ cost σ x := by
  exact cost_le_of_subset (Eventually.of_forall fun n =>
    Set.range_subset_iff.mpr fun j => ⟨f n j, rfl⟩)

theorem cost_map₂_le (x : ∀ n, I n → A n) (y : ∀ n, I n → B n)
    (f : ∀ n, A n → B n → C n) :
    cost σ (fun n i => f n (x n i) (y n i)) ≤ cost σ x + cost σ y := by
  apply (cost_map_le σ (fun n i => (x n i, y n i)) (fun n z => f n z.1 z.2)).trans
  refine (rate_mono (Eventually.of_forall fun n => ?_)).trans (rate_mul_le σ _ _)
  rw [← Set.ncard_prod]
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun i => ⟨⟨i,rfl⟩, ⟨i,rfl⟩⟩)
    ((Set.finite_range _).prod (Set.finite_range _))

variable [∀ n, AddGroup (A n)]

omit [∀ n, Finite (I n)] in
@[simp] theorem cost_zero : cost σ (0 : ∀ n, I n → A n) = 0 :=
  cost_const _ _ (fun _ => 0)

@[simp] theorem cost_neg (x : ∀ n, I n → A n) : cost σ (-x) = cost σ x := by
  have h (y : ∀ n, I n → A n) : cost σ (-y) ≤ cost σ y :=
    cost_map_le _ y (fun _ z => -z)
  exact le_antisymm (h x) (by simpa using h (-x))

theorem cost_add_le (x y : ∀ n, I n → A n) :
    cost σ (x + y) ≤ cost σ x + cost σ y :=
  cost_map₂_le _ x y fun _ => (· + ·)

end


theorem cost_eq_of_sub [∀ n, Finite (I n)] [∀ n, AddGroup (A n)]
    {x y : ∀ n, I n → A n} (h : cost σ (x-y) = 0) : cost σ x = cost σ y := by
  apply le_antisymm
  · simpa [h] using cost_add_le σ (x-y) y
  · have : cost σ (y-x) = 0 := by rw [← neg_sub, cost_neg, h]
    simpa [this] using cost_add_le σ (y-x) x

end BSD.P2.Count

end OAI.NumberTheory.BirchSwinnertonDyer

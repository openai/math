module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Filter

/-! ### Aggregating, testing, growth -/

section

variable {ι : Type*} {K : Set ℝ} {X : ℝ} {ψ : ℝ → ℂ}

theorem logAt_exp (hX : 0 < X) {n : ℕ} (hn : 2 ≤ n) : exp (logAt X n) = (n:ℝ) / X :=
  exp_log (by positivity)

def points (X : ℝ) (K : Set ℝ) : Set ℕ := {n | 2 ≤ n ∧ logAt X n ∈ K}

theorem points_size (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 0 < X → ∀ n ∈ points X K, (n:ℝ) ≤ C * X := by
  obtain ⟨a, ha⟩ := hK.bddAbove
  refine ⟨exp a + 1, by linarith [exp_pos a], fun X hX n hn => ?_⟩
  rw [← div_le_iff₀ hX, ← logAt_exp hX hn.1]
  exact (exp_le_exp_of_le (ha hn.2)).trans (le_add_of_nonneg_right zero_le_one)

theorem finite_points (hX : 0 < X) (hK : IsCompact K) : (points X K).Finite := by
  obtain ⟨C, _, h⟩ := points_size hK
  exact (finite_Iic ⌊C * X⌋₊).subset fun n hn => Nat.le_floor (h X hX n hn)

theorem card_points (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 0 < X → ((points X K).ncard:ℝ) ≤ C * X := by
  obtain ⟨C, hC, h⟩ := points_size hK
  refine ⟨C, hC, fun X hX => ?_⟩
  have hs : points X K ⊆ Ioc 0 ⌊C * X⌋₊ :=
    fun n hn => ⟨lt_of_lt_of_le (by decide) hn.1, Nat.le_floor (h X hX n hn)⟩
  apply le_trans (Nat.cast_le.mpr (ncard_le_ncard hs))
  rw [← Finset.coe_Ioc, ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]
  exact Nat.floor_le (by positivity)

theorem weight_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ weight n :=
  div_nonneg (log_nonneg (by exact_mod_cast show 1 ≤ n by omega)) (by positivity)

variable (d e : ℕ → ℂ)

theorem test_eq_sum (u : Finset ℕ) (hu : ∀ n ∈ u, 2 ≤ n)
    (h : ∀ n : ℕ, 2 ≤ n → n ∉ u → ψ (logAt X n) = 0) :
    test d X ψ = ∑ n ∈ u, (weight n : ℂ) * d n * ψ (logAt X n) := by
  refine finsum_mem_eq_sum_of_subset _ ?_ (fun _ hn => hu _ hn)
  rintro n ⟨hn, h'⟩
  by_contra hnot
  exact h' (by simp [h n hn hnot])

theorem test_points (hψ : Function.support ψ ⊆ K) :
    test d X ψ = ∑ᶠ n ∈ points X K, (weight n : ℂ) * d n * ψ (logAt X n) :=
  finsum_mem_inter_support_eq' _ _ _ fun _ hn =>
    ⟨fun h => ⟨h, hψ (right_ne_zero_of_mul hn)⟩, fun h => h.1⟩

theorem test_sum (hX : 0 < X) (hK : IsCompact K) (hψ : Function.support ψ ⊆ K) :
    test d X ψ = ∑ n ∈ (finite_points hX hK).toFinset, (weight n : ℂ) * d n * ψ (logAt X n) :=
  (test_points d hψ).trans (finsum_mem_eq_finite_toFinset_sum _ _)

theorem test_add (hX : 0 < X) (hψ : HasCompactSupport ψ) :
    test (fun n => d n + e n) X ψ = test d X ψ + test e X ψ := by
  simp_rw [test_sum _ hX hψ (subset_tsupport ψ), mul_add, add_mul, Finset.sum_add_distrib]

theorem test_smul (c : ℂ) :
    test (fun n => c * d n) X ψ = c * test d X ψ := by
  unfold test
  rw [mul_finsum_mem]
  exact finsum_mem_congr rfl fun n _ => by ring

theorem L_zero (r : ℝ) (X : ℝ) (ψ : ℝ → ℂ) : L d r 0 X ψ = test d X ψ := by simp [L]

theorem finite_initial (X : ℝ) : {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X}.Finite :=
  (finite_Iic ⌊X⌋₊).subset fun _ hn => Nat.le_floor hn.2

variable {d e} {q : ι → ℕ}

/-- A norm map with bounded fibers. -/
structure GoodQ (q : ι → ℕ) : Prop where
  ge : ∀ v, 2 ≤ q v
  finite : ∀ n, {v | q v = n}.Finite
  bound : ∃ N, ∀ n, {v | q v = n}.ncard ≤ N

theorem GoodQ.preimage (g : GoodQ q) {s : Set ℕ} (h : s.Finite) :
    (q ⁻¹' s).Finite := h.preimage' fun b _ => g.finite b

theorem GoodQ.fin_test (g : GoodQ q) (hX : 0 < X) (hψ : HasCompactSupport ψ) :
    {v | ψ (logAt X (q v)) ≠ 0}.Finite :=
  (g.preimage (finite_points hX hψ)).subset fun v hv => ⟨g.ge v, subset_tsupport ψ hv⟩

theorem GoodQ.finsum (g : GoodQ q) {s : Set ℕ} (hs : s.Finite)
    (c : ι → ℂ) (u w : ℕ → ℂ) :
    ∑ᶠ n ∈ s, u n * aggregate q c n * w n =
      ∑ᶠ v ∈ q ⁻¹' s, u (q v) * c v * w (q v) := by
  have he : q ⁻¹' s = ⋃ n ∈ s, {v | q v = n} := by ext; simp
  rw [he, finsum_mem_biUnion _ hs (fun n _ => g.finite n)]
  · refine finsum_mem_congr rfl fun n _ => ?_
    rw [aggregate, mul_finsum_mem, finsum_mem_mul]
    exact finsum_mem_congr rfl fun v (h : q v = n) => by rw [h]
  · exact fun _ _ _ _ ne => disjoint_left.mpr fun v h₁ h₂ => ne (h₁.symm.trans h₂)

theorem GoodQ.test (g : GoodQ q) (hX : 0 < X) (hψ : HasCompactSupport ψ) (c : ι → ℂ) :
    test (aggregate q c) X ψ =
      ∑ᶠ v, (weight (q v) : ℂ) * c v * ψ (logAt X (q v)) := by
  rw [test_points _ (subset_tsupport ψ)]
  rw [g.finsum (finite_points hX hψ) c (fun n => weight n) (fun n => ψ (logAt X n))]
  conv => rhs; rw [← finsum_mem_univ]
  exact finsum_mem_inter_support_eq' _ _ _ fun v hv =>
    ⟨fun _ => trivial, fun _ => ⟨g.ge v, subset_tsupport ψ (right_ne_zero_of_mul hv)⟩⟩

theorem GoodQ.S (g : GoodQ q) (c : ι → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) :
    S (aggregate q c) r M X =
      (∑ᶠ v ∈ {v | (q v : ℝ) ≤ X}, (Real.log (q v) : ℂ) * c v) -
        M * (↑(X ^ (r+1) / (r+1)) : ℂ) := by
  have h := g.finsum (finite_initial X) c (fun n => Real.log n) (fun _ => 1)
  simp only [mul_one] at h
  have he : q ⁻¹' {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X} = {v | (q v : ℝ) ≤ X} := by
    ext; simp [g.ge]
  rw [Sums.S, h, he]

variable (c b : ι → ℂ)

theorem GoodQ.aggregate_sum (g : GoodQ q) (n : ℕ) :
    aggregate q c n = ∑ v ∈ (g.finite n).toFinset, c v :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem GoodQ.aggregate_add (g : GoodQ q) (n : ℕ) :
    aggregate q (fun v => c v + b v) n = aggregate q c n + aggregate q b n :=
  finsum_mem_add_distrib (g.finite n)

theorem aggregate_twist (z : ℕ → ℂ) (n : ℕ) :
    aggregate q (fun v => z (q v) * c v) n = z n * aggregate q c n := by
  unfold aggregate
  rw [mul_finsum_mem]
  exact finsum_mem_congr rfl fun v (hv : q v = n) => by rw [hv]

theorem aggregate_smul (z : ℂ) (n : ℕ) :
    aggregate q (fun v => z * c v) n = z * aggregate q c n :=
  aggregate_twist c (fun _ => z) n

variable {c b} {α β : ℝ}

theorem eventually_fiber {p : ι → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ n in cofinite, ∀ v, q v = n → p v := by
  refine eventually_cofinite.2 (((eventually_cofinite.1 h).image q).subset ?_)
  intro n hn
  obtain ⟨v, hv⟩ := not_forall.mp hn
  obtain ⟨hv, hv'⟩ := Classical.not_imp.mp hv
  exact ⟨v, hv', hv⟩

theorem aggregate_eventually (h : ∀ᶠ v in cofinite, c v = b v) :
    ∀ᶠ n in cofinite, aggregate q c n = aggregate q b n := by
  filter_upwards [eventually_fiber (q := q) h] with n hn
  exact finsum_mem_congr rfl hn

/-- Growth at a given constant. -/
def GrowthAt (d : ℕ → ℂ) (α C : ℝ) : Prop :=
  ∀ n, 2 ≤ n → ‖d n‖ ≤ C * (n : ℝ) ^ α

theorem Growth.witness (g : Growth d α) : ∃ C > 0, GrowthAt d α C := g

theorem Growth.of_eventually {C : ℝ} (h : ∀ᶠ n : ℕ in cofinite, ‖d n‖ ≤ C * (n : ℝ) ^ α) :
    Growth d α := by
  obtain ⟨B, hB⟩ := ((eventually_cofinite.1 h).image (fun n => ‖d n‖ / (n : ℝ) ^ α)).bddAbove
  refine ⟨max C (max B 1), by positivity, fun n hn => ?_⟩
  by_cases h' : ‖d n‖ ≤ C * (n : ℝ) ^ α
  · exact h'.trans (by gcongr; exact le_max_left ..)
  rw [← div_le_iff₀ (by positivity)]
  apply le_trans _ ((le_max_left B _).trans (le_max_right _ _))
  exact hB ⟨n, h', rfl⟩

theorem eventually_two : ∀ᶠ n : ℕ in cofinite, 2 ≤ n :=
  eventually_cofinite.2 ((finite_Iio 2).subset fun _ h => not_le.mp h)

theorem Growth.congr_eventually (g : Growth d α) (h : ∀ᶠ n in cofinite, d n = e n) :
    Growth e α := by
  obtain ⟨C, _, hC⟩ := g
  apply Growth.of_eventually (C := C)
  filter_upwards [h, eventually_two] with n hn h'
  rw [← hn]; exact hC n h'

theorem Growth.mono (g : Growth d α) (h : α ≤ β) : Growth d β := by
  obtain ⟨C, hC, h'⟩ := g
  refine ⟨C, hC, fun n hn => (h' n hn).trans ?_⟩
  gcongr
  exact_mod_cast show 1 ≤ n by omega

theorem Growth.add (g : Growth d α) (g' : Growth e α) : Growth (fun n => d n + e n) α := by
  obtain ⟨C, hC, h⟩ := g
  obtain ⟨B, hB, h'⟩ := g'
  refine ⟨C+B, by positivity, fun n hn => (norm_add_le ..).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h n hn) (h' n hn)

theorem Growth.smul (g : Growth d α) (c : ℂ) : Growth (fun n => c * d n) α := by
  obtain ⟨C, hC, h⟩ := g
  refine ⟨(‖c‖+1)*C, by positivity, fun n hn => ?_⟩
  rw [norm_mul, mul_assoc]
  gcongr
  · linarith
  · exact h n hn

theorem Growth.rpow (g : Growth d α) (t : ℝ) :
    Growth (fun n => (↑((n:ℝ)^t) : ℂ) * d n) (α+t) := by
  obtain ⟨C, hC, h⟩ := g
  refine ⟨C, hC, fun n hn => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    rpow_add (by positivity), ← mul_assoc, mul_comm _ (_ ^ t)]
  gcongr
  exact h n hn

theorem GoodQ.norm_aggregate (g : GoodQ q) (c : ι → ℂ) (n : ℕ) {C : ℝ}
    (h : ∀ v, q v = n → ‖c v‖ ≤ C) :
    ‖aggregate q c n‖ ≤ {v | q v = n}.ncard * C := by
  rw [g.aggregate_sum, ncard_eq_toFinset_card _ (g.finite n), ← nsmul_eq_mul, ← Finset.sum_const]
  exact norm_sum_le_of_le _ (fun v hv => h v ((g.finite n).mem_toFinset.mp hv))

theorem GoodQ.growth_uniform (g : GoodQ q) (α C : ℝ) :
    ∃ D > 0, ∀ c : ι → ℂ,
    (∀ v, ‖c v‖ ≤ C * (q v : ℝ)^α) → GrowthAt (aggregate q c) α D := by
  obtain ⟨N, hN⟩ := g.bound
  refine ⟨((N:ℝ)+1) * max C 1, by positivity, fun c hc n hn => ?_⟩
  have h : ∀ v, q v = n → ‖c v‖ ≤ max C 1 * (n:ℝ)^α := by
    rintro v rfl
    exact (hc v).trans (by gcongr; exact le_max_left ..)
  rw [mul_assoc]
  apply (g.norm_aggregate c n h).trans
  gcongr
  exact (Nat.cast_le.mpr (hN n)).trans (le_add_of_nonneg_right zero_le_one)

theorem GoodQ.growth (g : GoodQ q) {C : ℝ} (h : ∀ᶠ v in cofinite, ‖c v‖ ≤ C * (q v : ℝ)^α) :
    Growth (aggregate q c) α := by
  obtain ⟨N, hN⟩ := g.bound
  apply Growth.of_eventually (C := (N:ℝ) * max C 1)
  filter_upwards [eventually_fiber (q := q) h] with n hn
  have h' : ∀ v, q v = n → ‖c v‖ ≤ max C 1 * (n:ℝ)^α := by
    rintro v rfl
    exact (hn v rfl).trans (by gcongr; exact le_max_left ..)
  rw [mul_assoc]
  apply (g.norm_aggregate c n h').trans
  gcongr
  exact hN n

theorem S_measurable (d : ℕ → ℂ) (r : ℝ) (M : ℂ) : Measurable (S d r M) := by
  let h := fun n : ℕ => (Real.log n : ℂ) * d n
  let D := fun y : ℝ => {n : ℕ | 2 ≤ n ∧ (n:ℝ) ≤ y}
  unfold S
  apply Measurable.sub _ (by fun_prop)
  have he (y : ℝ) : ∑ᶠ n ∈ D y, h n = ∑' n, (D y).indicator h n := by
    rw [finsum_mem_def]
    symm; apply tsum_eq_finsum
    refine (finite_initial y).subset ?_
    intro n hn
    by_contra hnot
    exact hn (indicator_of_notMem hnot _)
  change Measurable fun y => ∑ᶠ n ∈ D y, h n
  simp_rw [he]
  apply Measurable.tsum
  intro n
  classical
  by_cases hn : 2 ≤ n
  · simp [indicator, D, hn]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  · simp [indicator, D, hn]

theorem S_bound (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (hr : 0 ≤ r) (Y : ℝ) :
    ∃ C, ∀ y : ℝ, 0 ≤ y → y ≤ Y → ‖S d r M y‖ ≤ C := by
  refine ⟨(∑ n ∈ (finite_initial Y).toFinset, ‖(Real.log n : ℂ) * d n‖) +
          ‖M‖ * (Y ^ (r+1) / (r+1)), fun y hy hY => (norm_sub_le ..).trans ?_⟩
  apply add_le_add
  · rw [finsum_mem_eq_finite_toFinset_sum _ (finite_initial y)]
    refine (norm_sum_le ..).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro n hn
    rw [Finite.mem_toFinset] at hn ⊢
    exact ⟨hn.1, hn.2.trans hY⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr

end

/-! ### Local mass, mild estimates -/

variable {d e : ℕ → ℂ} {K : Set ℝ} {X α C : ℝ} {ψ : ℝ → ℂ}

def mass (d : ℕ → ℂ) (X : ℝ) (K : Set ℝ) : ℝ :=
  ∑ᶠ n ∈ points X K, weight n * ‖d n‖

def Small (d : ℕ → ℂ) (α : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → mass d X K ≤ C * X^(α-1/2+ε)

theorem mass_eq (d : ℕ → ℂ) (hX : 0 < X) (hK : IsCompact K) :
    mass d X K = ∑ n ∈ (finite_points hX hK).toFinset, weight n * ‖d n‖ :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem test_mass (d : ℕ → ℂ) (hX : 0 < X) (hK : IsCompact K)
    (hs : Function.support ψ ⊆ K) {M : ℝ} (h : ∀ t ∈ K, ‖ψ t‖ ≤ M) :
    ‖test d X ψ‖ ≤ mass d X K * M := by
  rw [test_sum d hX hK hs, mass_eq d hX hK, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun n hn => ?_)
  obtain ⟨hn, ht⟩ := (finite_points hX hK).mem_toFinset.mp hn
  have hw := weight_nonneg hn
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h _ ht) (by positivity)

theorem logAt_rpow (hX : 0 < X) {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (n:ℝ)^α = X^α * exp (α * logAt X n) := by
  rw [mul_comm α, exp_mul, logAt_exp hX hn,
    ← mul_rpow hX.le (by positivity), mul_div_cancel₀ _ hX.ne']

theorem rpow_points (α : ℝ) (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 0 < X → ∀ n ∈ points X K, (n:ℝ)^α ≤ D * X^α := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (f := fun t => exp (α*t)) (by fun_prop)
  refine ⟨max D 1, by positivity, fun X hX n hn => ?_⟩
  rw [logAt_rpow hX hn.1, mul_comm]
  gcongr
  exact (le_abs_self _).trans ((hD _ hn.2).trans (le_max_left ..))

theorem log_points (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ n ∈ points X K, log n ≤ D * log X := by
  obtain ⟨D, hD⟩ := hK.bddAbove
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨max D 0 / log 2 + 1, by positivity, fun X hX n hn => ?_⟩
  obtain ⟨hn, ht⟩ := hn
  have ht := (hD ht).trans (le_max_left D 0)
  rw [logAt, log_div (by positivity) (by positivity)] at ht
  have h : max D 0 ≤ max D 0 / log 2 * log X :=
    calc _ = max D 0 / log 2 * log 2 := by field_simp
         _ ≤ _ := by gcongr
  linarith

theorem atom_local (α C : ℝ) (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ n ∈ points X K, ∀ a : ℝ, a ≤ C * (n:ℝ)^α →
      weight n * a ≤ D * X^α * log X / X := by
  obtain ⟨D, hD, h⟩ := rpow_points (α-1) hK
  obtain ⟨E, hE, he⟩ := log_points hK
  refine ⟨E * (max C 1 * D), by positivity, fun X hX n hn a ha => ?_⟩
  have hn' := hn.1
  have hX' : 0 < X := by positivity
  have hL : 0 ≤ log X := log_nonneg (by linarith)
  calc
    _ ≤ weight n * (max C 1 * (n:ℝ)^α) := by
      exact mul_le_mul_of_nonneg_left (ha.trans (by gcongr; exact le_max_left ..)) (weight_nonneg hn')
    _ = log n * (max C 1 * (n:ℝ)^(α-1)) := by rw [weight, rpow_sub_one (by positivity)]; ring
    _ ≤ E * log X * (max C 1 * (D * X^(α-1))) := by
      apply mul_le_mul (he X hX n hn) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (h X hX' n hn) (by positivity)
    _ = _ := by rw [rpow_sub_one hX'.ne']; ring

theorem mass_log (α C : ℝ) (hK : IsCompact K) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ → ℂ,
    GrowthAt d α C → mass d X K ≤ D * X^α * log X := by
  obtain ⟨D, hD, h⟩ := atom_local α C hK
  obtain ⟨E, hE, he⟩ := card_points hK
  refine ⟨E*D, by positivity, fun X hX d hg => ?_⟩
  have hX' : 0 < X := by positivity
  have hL : 0 ≤ log X := log_nonneg (by linarith)
  rw [mass_eq d hX' hK]
  calc
    _ ≤ ∑ _n ∈ (finite_points hX' hK).toFinset, D * X^α * log X / X := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finite.mem_toFinset] at hn
      exact h X hX n hn _ (hg n hn.1)
    _ ≤ E * X * (D * X^α * log X / X) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ (finite_points hX' hK)]
      exact mul_le_mul_of_nonneg_right (he X hX') (by positivity)
    _ = _ := by field_simp

theorem absorb_log {X α C ε : ℝ} (hX : 0 < X) (hC : 0 ≤ C) (hε : 0 < ε) :
    C * X^α * log X ≤ C / ε * X^(α+ε) := by
  calc
    _ ≤ C * X^α * (X^ε / ε) := by gcongr; exact log_le_rpow_div hX.le hε
    _ = _ := by rw [rpow_add hX]; ring

theorem mass_local (α C : ℝ) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ → ℂ,
    GrowthAt d α C → mass d X K ≤ D * X^(α+ε) := by
  obtain ⟨D, hD, h⟩ := mass_log α C hK
  exact ⟨D / ε, by positivity, fun X hX d hg =>
    (h X hX d hg).trans (absorb_log (by positivity) hD.le hε)⟩

theorem test_local (α C : ℝ) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ → ℂ, GrowthAt d α C →
    ∀ ψ : ℝ → ℂ, Function.support ψ ⊆ K →
      ∀ M : ℝ, 0 ≤ M → (∀ t ∈ K, ‖ψ t‖ ≤ M) →
        ‖test d X ψ‖ ≤ D * X^(α+ε) * M := by
  obtain ⟨D, hD, h⟩ := mass_local α C hK hε
  exact ⟨D, hD, fun X hX d hg _ hs _ hM hψ =>
    (test_mass d (by positivity) hK hs hψ).trans
      (mul_le_mul_of_nonneg_right (h X hX d hg) hM)⟩

theorem Growth.small (hg : Growth d (α-1/2)) : Small d α := by
  intro K hK ε hε
  obtain ⟨C, _, hg⟩ := hg
  obtain ⟨D, hD, h⟩ := mass_local (α-1/2) C hK hε
  exact ⟨D, hD, fun X hX => h X hX d hg⟩

theorem Small.mild (h : Small d α) : Mild d α := by
  intro K hK ε hε
  obtain ⟨D, hD, h⟩ := h K hK ε hε
  refine ⟨0, D, hD, fun X hX ψ _ hs R hR hψ => ?_⟩
  apply (test_mass d (by positivity) hK hs (M := R)
    (fun _ _ => by simpa using hψ 0 le_rfl _)).trans
  gcongr
  exact h X hX

theorem Mild.add (hd : Mild d α) (he : Mild e α) : Mild (fun n => d n + e n) α := by
  intro K hK ε hε
  obtain ⟨j, D, hD, h⟩ := hd K hK ε hε
  obtain ⟨k, E, hE, h'⟩ := he K hK ε hε
  refine ⟨max j k, D + E, by positivity, fun X hX ψ hψ hs R hR hb => ?_⟩
  rw [test_add d e (by positivity)
    (HasCompactSupport.of_support_subset_isCompact hK hs), add_mul, add_mul]
  apply (norm_add_le ..).trans
  exact add_le_add
    (h X hX ψ hψ hs R hR (fun i hi => hb i (hi.trans (le_max_left ..))))
    (h' X hX ψ hψ hs R hR (fun i hi => hb i (hi.trans (le_max_right ..))))

theorem Growth.of_eventually_zero (h : ∀ᶠ n in cofinite, d n = 0) (α : ℝ) : Growth d α := by
  apply Growth.of_eventually (C := 0)
  filter_upwards [h] with n hn
  simp [hn]

theorem Mild.congr_eventually (hd : Mild d α) (h : ∀ᶠ n in cofinite, d n = e n) :
    Mild e α := by
  have he : Growth (fun n => e n - d n) (α-1/2) :=
    Growth.of_eventually_zero (h.mono fun n hn => sub_eq_zero.mpr hn.symm) _
  simpa only [add_sub_cancel] using hd.add he.small.mild

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

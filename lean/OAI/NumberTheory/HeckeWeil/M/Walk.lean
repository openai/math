module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M

open Gauss Set MeasureTheory Real

/-- Equally spaced ticks with observations. Use `Brownian` to impose the law. -/
structure Walk (ι : Type*) where
  n : ℕ
  pos : 1 ≤ n
  dt : ℝ
  dt_pos : 0 < dt
  X : ℕ → RV ι

namespace Walk

variable {ι : Type*} (w : Walk ι)

/-- Time of tick. -/
def time (k : ℕ) : ℝ := k * w.dt

/-- Test ticks, starting at `1`. -/
def ticks := Finset.Icc 1 w.n

lemma mem_ticks {k : ℕ} : k ∈ w.ticks ↔ 1 ≤ k ∧ k ≤ w.n := Finset.mem_Icc

lemma last : w.n ∈ w.ticks := w.mem_ticks.mpr ⟨w.pos, le_rfl⟩

lemma time_pos {k : ℕ} (hk : k ∈ w.ticks) : 0 < w.time k :=
  mul_pos (by exact_mod_cast (w.mem_ticks.mp hk).1) w.dt_pos

lemma time_mono : Monotone w.time :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) w.dt_pos.le

/-- Brownian covariance on test ticks. -/
def Brownian (S : Model ι) : Prop :=
  ∀ j ∈ w.ticks, ∀ k ∈ w.ticks, j ≤ k → S.c (w.X j) (w.X k) = w.time j

variable (h : ℝ)

/-- Walk stays above or on the boundary at every test tick. -/
def pass : Set (Sample ι) :=
  {ω | ∀ k ∈ w.ticks, w.time k / 2 - h ≤ w.X k ω}

/-- First failure at tick k. -/
def reject (k : ℕ) : Set (Sample ι) :=
  {ω | w.X k ω < w.time k / 2 - h ∧
    ∀ j ∈ w.ticks, j < k → w.time j / 2 - h ≤ w.X j ω}

variable {k : ℕ}

lemma pass_meas {m : MeasurableSpace (Sample ι)}
    (hm : ∀ j ∈ w.ticks, Measurable[m] (w.X j)) : MeasurableSet[m] (w.pass h) := by
  unfold pass
  simp only [ofPred_forall]
  exact .iInter fun j => .iInter fun hj => measurableSet_le measurable_const (hm j hj)

lemma reject_meas {m : MeasurableSpace (Sample ι)} (hk : k ∈ w.ticks)
    (hm : ∀ j ∈ w.ticks, j ≤ k → Measurable[m] (w.X j)) :
    MeasurableSet[m] (w.reject h k) := by
  unfold reject
  simp only [Set.ofPred_and, ofPred_forall]
  exact (measurableSet_lt (hm k hk le_rfl) measurable_const).inter (.iInter fun j =>
    .iInter fun hj => .iInter fun hjk => measurableSet_le measurable_const (hm j hj hjk.le))

lemma disjoint : (w.ticks : Set ℕ).PairwiseDisjoint (w.reject h) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro ω hi' hj'
  rcases lt_or_gt_of_ne hij with e | e
  · exact (hj'.2 i hi e).not_gt hi'.1
  · exact (hi'.2 j hj e).not_gt hj'.1

lemma reject_union : ⋃ k ∈ w.ticks, w.reject h k = (w.pass h)ᶜ := by
  classical
  ext ω
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, r⟩ p
    exact (p k hk).not_gt r.1
  · intro hn
    change ¬ ∀ k ∈ w.ticks, _ ≤ _ at hn
    push Not at hn
    refine ⟨Nat.find hn, (Nat.find_spec hn).1, (Nat.find_spec hn).2, ?_⟩
    intro j hj hjk
    exact le_of_not_gt fun hj' => Nat.find_min hn hjk ⟨hj, hj'⟩

lemma reject_sum_pull (S : Model ι) (f : Sample ι → Sample ι) (m : Measurable f) :
    ∑ k ∈ w.ticks, S.P.real (f ⁻¹' w.reject h k) = 1 - S.P.real (f ⁻¹' w.pass h) := by
  rw [← measureReal_biUnion_finset, ← preimage_iUnion₂, reject_union, preimage_compl,
    measureReal_compl (m (w.pass_meas _ (by fun_prop)))]
  · simp
  · exact fun _ hi _ hj hij => (w.disjoint h hi hj hij).preimage _
  · exact fun _ hk => m (w.reject_meas _ hk (by fun_prop))

lemma reject_sum (S : Model ι) :
    ∑ k ∈ w.ticks, S.P.real (w.reject h k) = 1 - S.P.real (w.pass h) :=
  w.reject_sum_pull h S id measurable_id

variable {w} {S : Model ι}

/-- For rejection at k we may implement drift α using just tilt up to k. -/
lemma shift_reject (hw : w.Brownian S) (α : ℝ) (hk : k ∈ w.ticks) :
    S.shift (α • w.X w.n) ⁻¹' w.reject h k =
      S.shift (α • w.X k) ⁻¹' w.reject h k := by
  ext ω
  have e (j) (hj : j ∈ w.ticks) (le : j ≤ k) :
      w.X j (S.shift (α • w.X w.n) ω) = w.X j (S.shift (α • w.X k) ω) := by
    simp only [S.eval_shift, S.c_smul_right, hw _ hj _ w.last (w.mem_ticks.mp hj).2,
      hw _ hj _ hk le]
  simp only [mem_preimage, reject, mem_ofPred_eq, e _ hk le_rfl]
  refine and_congr_right'
    (forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hjk => ?_)
  rw [e j hj hjk.le]

/-- Power under unit drift: likelihood on rejection (at the rejection tick) ≤ exp(-h). -/
lemma power_unit (hw : w.Brownian S) :
    1 - exp (-h) ≤ S.P.real (S.shift (w.X w.n) ⁻¹' w.pass h) := by
  rw [sub_le_comm, ← w.reject_sum_pull h S _ (S.shift_meas _)]
  calc
    _ ≤ ∑ k ∈ w.ticks, S.P.real (w.reject h k) * exp (-h) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have he := shift_reject h hw 1 hk
      rw [one_smul, one_smul] at he
      rw [he]
      rw [mul_comm]
      refine S.upper (-(w.X k)) ((S.shift_meas _) (w.reject_meas _ hk (by fun_prop))) ?_ ?_
      · intro ω hω
        have hh : w.X k (S.shift (w.X k) ω) < _ := hω.1
        rw [S.eval_shift, hw _ hk _ hk le_rfl] at hh
        rw [RV.neg_eval, S.c_neg_left, S.c_neg_right, hw _ hk _ hk le_rfl]
        linarith
      · intro ω hω
        rwa [mem_preimage, show S.shift (w.X k) (S.shift (-w.X k) ω) = ω by
          ext; simp [Model.shift]] at hω
    _ ≤ _ := by
      rw [← Finset.sum_mul, reject_sum]
      exact mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ measureReal_nonneg)

lemma pass_upper (hw : w.Brownian S) :
    S.P.real (w.pass h) ≤ exp (h / 2 - w.time w.n / 8) := by
  refine S.chernoff ((1 / 2 : ℝ) • w.X w.n) (fun ω hω => ?_)
  rw [S.c_smul_left, S.c_smul_right, hw _ w.last _ w.last le_rfl, RV.smul_eval]
  linarith [hω _ w.last]

variable {h} {ε : ℝ}

/-- Large overshoot at rejection requires a large negative last step. -/
lemma overshoot (hw : w.Brownian S) (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (hk : k ∈ w.ticks) :
    S.P.real (w.reject h k \ {ω | w.time k / 2 - (h + ε + w.dt / 2) ≤ w.X k ω})
      ≤ exp (-ε ^ 2 / (2 * w.dt)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (w.mem_ticks.mp hk).1)
  have dt : w.time (k + 1) = w.time k + w.dt := by
    simp only [time]; push_cast; ring
  by_cases kz : k = 0
  · subst k
    apply S.chernoff_at (-w.X 1) ε0 w.dt_pos
    · simp [hw _ hk _ hk le_rfl, time]
    · rintro ω ⟨_, hbad⟩
      simp [time] at hbad
      rw [RV.neg_eval]
      linarith
  · have hkm : k ∈ w.ticks :=
      w.mem_ticks.mpr ⟨Nat.pos_of_ne_zero kz, Nat.le_of_succ_le (w.mem_ticks.mp hk).2⟩
    apply S.chernoff_at (w.X k - w.X (k + 1)) ε0 w.dt_pos
    · rw [S.c_sub_left, S.c_sub_right, S.c_sub_right, S.symm (w.X (k + 1)) (w.X k),
        hw _ hk _ hk le_rfl, hw _ hkm _ hkm le_rfl, hw _ hkm _ hk (Nat.le_succ k), dt]
      linarith
    · rintro ω ⟨r, hbad⟩
      simp only [mem_ofPred_eq, not_le, dt] at hbad
      rw [RV.sub_eval]
      linarith [r.2 k hkm (Nat.lt_succ_self k)]

/-- For small drift α, lower bound likelihood at rejection (absent large overshoot) by
affine function of rejection time. -/
private lemma cost_piece {α : ℝ} (hw : w.Brownian S) (h0 : 0 ≤ h)
    (ε0 : 0 ≤ ε) (α0 : 0 ≤ α) (α1 : α ≤ 1) (hk : k ∈ w.ticks) :
    (1 - α * (h + ε + w.dt / 2) + α * (1 - α) / 2 * w.time k) * S.P.real (w.reject h k) ≤
      S.P.real (S.shift (α • w.X w.n) ⁻¹' w.reject h k) +
      (1 + w.time w.n) * exp (-ε ^ 2 / (2 * w.dt)) := by
  let A := {ω | w.time k / 2 - (h + ε + w.dt / 2) ≤ w.X k ω}
  have m : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  rw [← measureReal_inter_add_sdiff m, mul_add]
  apply add_le_add
  · rw [shift_reject _ hw α hk]
    let z := -(α * (h + ε + w.dt / 2)) + α * (1 - α) / 2 * w.time k
    calc
      _ ≤ exp z * S.P.real (w.reject h k ∩ A) := mul_le_mul_of_nonneg_right
        (by apply le_trans _ (add_one_le_exp z); unfold z; exact le_of_eq (by ring))
        measureReal_nonneg
      _ ≤ _ := by
        rw [← le_inv_mul_iff₀ (exp_pos _), ← exp_neg]
        apply S.upper (α • w.X k) ((w.reject_meas _ hk (by fun_prop)).inter m) _ (fun _ h => h.1)
        rintro ω ⟨_, hA⟩
        rw [S.c_smul_left, S.c_smul_right, hw _ hk _ hk le_rfl, RV.smul_eval]
        unfold z
        simp only [A, mem_ofPred_eq] at hA
        linear_combination α * hA
  · have := w.dt_pos
    refine mul_le_mul ?_ (overshoot hw h0 ε0 hk) measureReal_nonneg
      (add_nonneg zero_le_one (w.time_pos w.last).le)
    have a : α * (1 - α) / 2 ≤ 1 := by nlinarith
    have b : 0 ≤ α * (h + ε + w.dt / 2) := by positivity
    linarith [mul_le_of_le_one_left (w.time_pos hk).le a, w.time_mono (w.mem_ticks.mp hk).2]

/-- Bound expected cost by summing `cost_piece` (drifted rejection probabilities sum to at
most one). Later take α=h. -/
lemma cost {α : ℝ} (hw : w.Brownian S) (h0 : 0 ≤ h)
    (ε0 : 0 ≤ ε) (α0 : 0 ≤ α) (α1 : α ≤ 1) :
    α * (1 - α) / 2 * ∑ k ∈ w.ticks, w.time k * S.P.real (w.reject h k) ≤
      α * (h + ε + w.dt / 2) + S.P.real (w.pass h) +
      w.n * ((1 + w.time w.n) * exp (-ε ^ 2 / (2 * w.dt))) := by
  have hp (k) (hk : k ∈ w.ticks) := cost_piece hw h0 ε0 α0 α1 hk
  simp only [add_mul, mul_assoc] at hp
  have hsum := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, reject_sum,
    Finset.sum_add_distrib, reject_sum_pull _ _ _ _ (S.shift_meas _),
    Finset.sum_const, nsmul_eq_mul, show w.ticks.card = w.n by simp [ticks]] at hsum
  have := w.dt_pos
  have a : 0 ≤ α * (h + ε + w.dt / 2) * S.P.real (w.pass h) :=
    mul_nonneg (by positivity) measureReal_nonneg
  have b : 0 ≤ S.P.real (S.shift (α • w.X w.n) ⁻¹' w.pass h) := measureReal_nonneg
  linear_combination hsum + a + b

/-- If the signal event typically carries enough positive regression in
the walk, it has (approximately) the unit-drift pass bound, relatively to
its own probability. -/
lemma pass_signal {J : Type*} (hw : w.Brownian S) (Y : J → RV ι)
    {A : Set (Sample ι)} (m : MeasurableSet[sees Y] A)
    (Z : RV ι) (z0 z1 : ℝ) (g : ℕ → ℝ)
    (gc : ∀ k ∈ w.ticks, ∀ j, S.c (w.X k) (Y j) = g k * S.c Z (Y j))
    (g0 : ∀ k ∈ w.ticks, 0 ≤ g k)
    (g1 : ∀ k ∈ w.ticks, w.time k - ε ≤ g k * (z1 - z0)) :
    (1 - exp (-(h - ε)) - S.P.real {ω | z0 < Z ω}) * S.P.real A ≤
      S.P.real (w.pass h ∩ A) + S.P.real (A ∩ {ω | Z ω < z1}) := by
  -- Residual walk U independent of Y. Event B: pass if we use Z=z1.
  let U (k : (w.ticks : Set ℕ)) := w.X k.val - g k.val • Z
  let B : Set (Sample ι) := {ω | ∀ k, w.time k.val / 2 - h ≤ U k ω + g k.val * z1}
  have mb : MeasurableSet[sees U] B := by
    unfold B
    rw [ofPred_forall]
    exact .iInter (fun k =>
      measurableSet_le measurable_const ((sees_eval _ k).add measurable_const))
  calc
    _ ≤ S.P.real B * S.P.real A := by
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rw [sub_le_iff_le_add]
      -- Pass under unit drift with offset h-ε, and Z≤z0, suffice for B.
      apply (power_unit _ hw).trans
      apply le_trans _ (measureReal_union_le ..)
      refine measureReal_mono ?_
      intro ω p
      by_cases z : z0 < Z ω
      · exact Or.inr z
      left
      rintro ⟨k, hk⟩
      have r := p k hk
      rw [S.eval_shift, hw _ hk _ w.last (w.mem_ticks.mp hk).2] at r
      simp only [U, RV.sub_eval, RV.smul_eval]
      linarith [g1 k hk, mul_le_mul_of_nonneg_left (not_lt.mp z) (g0 k hk)]
    _ = S.P.real (B ∩ A) := by
      symm
      refine S.independent U Y ?_ mb m
      rintro ⟨k, hk⟩ j
      simp [U, gc k hk j]
    _ ≤ _ := by
      apply le_trans _ (measureReal_union_le ..)
      refine measureReal_mono ?_
      rintro ω ⟨b, a⟩
      by_cases z : Z ω < z1
      · exact Or.inr ⟨a, z⟩
      refine Or.inl ⟨?_, a⟩
      intro k hk
      have r := b ⟨k, hk⟩
      simp only [U, RV.sub_eval, RV.smul_eval] at r
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp z) (g0 k hk)]

end Walk
end OAI.NumberTheory.HeckeWeil.M

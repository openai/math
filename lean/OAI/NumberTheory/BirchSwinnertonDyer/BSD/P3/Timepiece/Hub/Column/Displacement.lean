module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Core

/-!
# Digit approximation detects maximal displacement on the parameter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
open Filter Topology

open Cyc Common.Hodge
variable {p : Nat.Primes}

namespace Column
open IsUltrametricDist
variable {H K : Level p} {C : Column p} {σ : J p} {b : ℕ} {t x : C.F}

/-- Relative displacement bound on one element. -/
private def Shifts (σ : J p) (r : ℝ) (x : C.F) : Prop :=
  ‖σ • x - x‖ ≤ ‖x‖ * r

section

variable {r : ℝ}

private lemma shift_mul {x y : C.F} (hx : Shifts σ r x) (hy : Shifts σ r y) :
    Shifts σ r (x * y) := by
  unfold Shifts
  rw [smul_mul', ← sub_add_sub_cancel (σ • x * (σ • y)) (σ • x * y), norm_mul]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [← mul_sub, norm_mul, norm_act, mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  · rw [← sub_mul, norm_mul, mul_right_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma shift_fixed (hr : 0 ≤ r) {x : C.F} (h : σ • x = x) :
    Shifts σ r x := by
  unfold Shifts
  rw [h, sub_self, norm_zero]
  exact mul_nonneg (norm_nonneg _) hr

private lemma shift_inv {x : C.F} (hx : Shifts σ r x) :
    Shifts σ r x⁻¹ := by
  unfold Shifts
  by_cases h : x = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have h' : σ • x ≠ 0 := norm_pos_iff.mp (by rwa [norm_act])
  rw [smul_inv'', inv_sub_inv h' h, norm_div, norm_mul, norm_act, norm_inv,
    div_le_iff₀ (mul_pos hp hp), norm_sub_rev]
  field_simp
  exact hx

private lemma shift_zpow (hr : 0 ≤ r) {x : C.F} (hx : Shifts σ r x) (n : ℤ) :
    Shifts σ r (x ^ n) := by
  have hn (m : ℕ) : Shifts σ r (x ^ m) := by
    induction m with
    | zero => exact shift_fixed hr (by simp)
    | succ m ih =>
      rw [pow_succ]
      exact shift_mul ih hx
  cases n with
  | ofNat n => simpa using hn n
  | negSucc n => rw [zpow_negSucc]; exact shift_inv (hn (n+1))

/-- Extract the leading digit and estimate its displacement; the rest costs one
more power of the radius. -/
private lemma shift_bound (ht : t ∈ C.layer K) (ht' : ‖t‖ = ρ K) (hr : 0 ≤ r)
    (hts : Shifts σ r t) (hx : x ∈ C.layer K) (n : ℕ) :
    Shifts σ (max r (ρ K ^ n)) x := by
  induction n generalizing x with
  | zero =>
    have h : ‖σ • x - x‖ ≤ ‖x‖ := by
      rw [sub_eq_add_neg]
      exact (norm_add_le_max ..).trans (by simp)
    exact h.trans (le_mul_of_one_le_right (norm_nonneg _) (by simp))
  | succ n ih =>
    by_cases h0 : x = 0
    · simp [h0, Shifts]
    obtain ⟨z, hz⟩ := C.discrete K _ hx h0
    have hn : ‖t^z‖ = ‖x‖ := by rw [norm_zpow, ht', hz]
    have hv : ‖x / t^z‖ ≤ 1 := by
      rw [norm_div, hn, div_self ((norm_pos_iff.mpr h0).ne')]
    obtain ⟨a, ha⟩ := C.residue hv
    let w := C.κ a * t^z
    have hy : x - w ∈ C.layer K :=
      (C.layer K).sub_mem hx ((C.layer K).mul_mem (C.κ_mem_layer _ _)
        ((C.layer K).zpow_mem ht z))
    have hw : ‖w‖ ≤ ‖x‖ := by
      unfold w
      rw [← hn, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (C.norm_κ_le _)
    have hwy : ‖x - w‖ ≤ ‖x‖ * ρ K := by
      have hp : 0 < ‖t ^ z‖ := hn.symm ▸ norm_pos_iff.mpr h0
      rw [hz, ← zpow_add_one₀ (ρ_pos K).ne']
      apply C.le_next hy
      rw [← hz, ← hn, ← div_lt_one hp, ← norm_div, sub_div]
      unfold w
      rwa [mul_div_cancel_right₀ _ (norm_pos_iff.mp hp)]
    unfold Shifts
    rw [show σ • x - x = (σ • (x-w) - (x-w)) + (σ • w - w) by rw [smul_sub]; abel]
    refine (norm_add_le_max ..).trans (max_le ?_ ?_)
    · have hr' : 0 ≤ max r (ρ K ^ n) := hr.trans (le_max_left ..)
      refine le_trans (ih hy)
        ((mul_le_mul_of_nonneg_right hwy hr').trans ?_)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [pow_succ', mul_max_of_nonneg _ _ (ρ_pos K).le]
      exact max_le_max (mul_le_of_le_one_left hr (ρ_lt_one K).le) le_rfl
    · have h : Shifts σ r w :=
        shift_mul (shift_fixed hr (C.smul_κ ..)) (shift_zpow hr hts _)
      exact le_trans h (mul_le_mul hw (le_max_left ..) hr (norm_nonneg _))

private lemma shift_uniform (ht : t ∈ C.layer K) (ht' : ‖t‖ = ρ K) (hr : 0 ≤ r)
    (hts : Shifts σ r t) (hx : x ∈ C.layer K) : Shifts σ r x := by
  have h : Tendsto (fun n : ℕ => ‖x‖ * max r (ρ K ^ n)) atTop (𝓝 (‖x‖ * max r 0)) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.max
      (tendsto_pow_atTop_nhds_zero_of_lt_one (ρ_pos K).le (ρ_lt_one K)))
  rw [max_eq_left hr] at h
  exact ge_of_tendsto h (Eventually.of_forall (shift_bound ht ht' hr hts hx))

end

/-- Maximal relative displacement at level K. Attained on any uniformizer. -/
def jump (C : Column p) (K : Level p) (σ : J p) : ℝ :=
  let t := (C.parameter K).choose
  ‖σ • t - t‖ / ρ K

lemma jump_nonneg (C : Column p) (K) (σ) : 0 ≤ C.jump K σ :=
  div_nonneg (norm_nonneg _) (ρ_pos K).le

lemma norm_act_sub_le (hx : x ∈ C.layer K) (σ : J p) :
    ‖σ • x - x‖ ≤ ‖x‖ * C.jump K σ := by
  obtain ⟨ht, hn⟩ := (C.parameter K).choose_spec
  apply shift_uniform ht hn (C.jump_nonneg ..) _ hx
  unfold Shifts
  rw [hn]
  exact (mul_div_cancel₀ _ (ρ_pos K).ne').symm.le

private lemma jump_le {r : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ C.layer K) (hn : ‖t‖ = ρ K)
    (hs : Shifts σ r t) : C.jump K σ ≤ r := by
  obtain ⟨hx, hn'⟩ := (C.parameter K).choose_spec
  change _ / ρ K ≤ r
  have h := shift_uniform ht hn hr hs hx
  unfold Shifts at h
  rw [hn', ← div_le_iff₀' (ρ_pos K)] at h
  exact h

lemma norm_act_sub (ht : t ∈ C.layer K) (hn : ‖t‖ = ρ K) (σ : J p) :
    ‖σ • t - t‖ = ρ K * C.jump K σ := by
  refine le_antisymm ((norm_act_sub_le ht σ).trans (by rw [hn])) ?_
  rw [← le_div_iff₀' (ρ_pos K)]
  apply jump_le (div_nonneg (norm_nonneg _) (ρ_pos K).le) ht hn
  unfold Shifts
  rw [hn]
  exact (mul_div_cancel₀ _ (ρ_pos K).ne').symm.le

lemma lower_iff_jump : C.Lower K σ b ↔ C.jump K σ = ρ K ^ b := by
  constructor
  · rintro ⟨t, ht, hn, he⟩
    rw [norm_act_sub ht hn, pow_succ'] at he
    exact mul_left_cancel₀ (ρ_pos K).ne' he
  · intro h
    obtain ⟨t, ht, hn⟩ := C.parameter K
    exact ⟨_, ht, hn, by rw [norm_act_sub ht hn, h, pow_succ']⟩

lemma Lower.displacement (h : C.Lower K σ b) (ht : t ∈ C.layer K) (hn : ‖t‖ = ρ K) :
    ‖σ • t - t‖ = ρ K ^ (b + 1) := by
  rw [norm_act_sub ht hn, lower_iff_jump.mp h, pow_succ']

lemma Lower.unique {b' : ℕ} (h : C.Lower K σ b) (h' : C.Lower K σ b') : b = b' :=
  (pow_right_strictAnti₀ (ρ_pos K) (ρ_lt_one K)).injective
    ((lower_iff_jump.mp h).symm.trans (lower_iff_jump.mp h'))

lemma jump_of_mem (C : Column p) (hs : σ ∈ K) : C.jump K σ = 0 := by
  obtain ⟨ht, -⟩ := (C.parameter K).choose_spec
  simp [jump, ht σ hs]

lemma jump_mul (C : Column p) (K) (σ τ : J p) :
    C.jump K (σ * τ) ≤ max (C.jump K σ) (C.jump K τ) := by
  obtain ⟨t, ht, hn⟩ := C.parameter K
  apply jump_le ((C.jump_nonneg ..).trans (le_max_left ..)) ht hn
  unfold Shifts
  rw [hn, mul_smul, ← sub_add_sub_cancel (σ • (τ • t)) (σ • t)]
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [← smul_sub, norm_act, norm_act_sub ht hn]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (ρ_pos K).le
  · rw [norm_act_sub ht hn]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (ρ_pos K).le

lemma jump_inv (C : Column p) (K) (σ : J p) :
    C.jump K σ⁻¹ = C.jump K σ := by
  unfold jump
  dsimp
  rw [← C.norm_act σ, smul_sub, smul_inv_smul, norm_sub_rev]

lemma jump_pow (C : Column p) (K) (σ : J p) (n : ℕ) :
    C.jump K (σ ^ n) ≤ C.jump K σ := by
  induction n with
  | zero => rw [pow_zero, C.jump_of_mem K.one_mem]; exact C.jump_nonneg ..
  | succ n ih => rw [pow_succ]; exact (C.jump_mul ..).trans (max_le ih le_rfl)

/-- A displacement can also be read relatively on any element whose order is
coprime to that of some fixed element. -/
lemma norm_act_sub_coprime {y : C.F} {m n : ℤ}
    (hx : x ∈ C.layer K) (hy : y ∈ C.layer K)
    (hm : ‖x‖ = ρ K ^ m) (hn : ‖y‖ = ρ K ^ n)
    (hcop : IsCoprime m n) (h : σ • y = y) :
    ‖σ • x - x‖ = ‖x‖ * C.jump K σ := by
  refine le_antisymm (norm_act_sub_le hx σ) ?_
  have hp : 0 < ‖x‖ := hm.symm ▸ zpow_pos (ρ_pos K) _
  rw [← le_div_iff₀' hp]
  have hr : 0 ≤ ‖σ • x - x‖ / ‖x‖ := div_nonneg (norm_nonneg _) hp.le
  obtain ⟨a, b, he⟩ := hcop
  refine jump_le hr ((C.layer K).mul_mem ((C.layer K).zpow_mem hx a)
    ((C.layer K).zpow_mem hy b)) ?_
      (shift_mul (shift_zpow hr ?_ _) (shift_zpow hr (shift_fixed hr h) _))
  · rw [norm_mul, norm_zpow, norm_zpow, hm, hn, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (ρ_pos K).ne', mul_comm m, mul_comm n, he, zpow_one]
  · exact (mul_div_cancel₀ _ hp.ne').symm.le

lemma jump_le_one (C : Column p) (K) (σ : J p) : C.jump K σ ≤ 1 := by
  obtain ⟨t, ht, hn⟩ := C.parameter K
  apply jump_le zero_le_one ht hn
  unfold Shifts
  rw [mul_one, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (by simp)

end Column
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub

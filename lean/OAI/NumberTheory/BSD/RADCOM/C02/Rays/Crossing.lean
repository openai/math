module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Side
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Cross

/-!
# Passage to crossed asymptotics

A criterion for the needed `Cross`. At each index, supply the
exact price formulas in terms of the excess of oriented kernels.
Then it suffices to establish pointwise convergence of the
(one-dimensional) total directed lengths, at the scaled
values x = n v; also eventual bounded support in v.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open MeasureTheory Set Filter Topology CT Fan

/-! ## Integration of monotone functions and arbitrary filters -/

lemma tendsto_integral_anti {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ι} [l.NeBot]
    {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ᶠ i in l, AntitoneOn (f i) (Ici 0) ∧ ∀ x, C ≤ x → f i x = 0)
    (ht : ∀ x, 0 ≤ x → Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x in Ioi (0:ℝ), f i x) l (𝓝 (∫ x in Ioi (0:ℝ), g x)) := by
  have gm : AntitoneOn g (Ici 0) :=
    fun _ hx _ hy h => le_of_tendsto_of_tendsto (ht _ hy) (ht _ hx)
      (hm.mono (fun _ hm => hm.1 hx hy h))
  have gz (x) (hx : C ≤ x) : g x = 0 :=
    tendsto_nhds_unique (ht x (hc.trans hx)) (tendsto_const_nhds.congr'
      (hm.mono (fun _ hm => (hm.2 x hx).symm)))
  have int {f : ℝ → ℝ} (h : AntitoneOn f (Ici 0)) {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    (h.mono (by rw [uIcc_of_le hab]; exact fun _ hx => ha.trans hx.1)).intervalIntegrable
  have bounds {f : ℝ → ℝ} (h : AntitoneOn f (Ici 0)) {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
      (∫ x in a..b, f x) ∈ Icc ((b-a)*f b) ((b-a)*f a) := by
    constructor
    · simpa using intervalIntegral.integral_mono_on hab intervalIntegrable_const (int h ha hab)
        (fun x hx => h (ha.trans hx.1) (ha.trans hab) hx.2)
    · simpa using intervalIntegral.integral_mono_on hab (int h ha hab) intervalIntegrable_const
        (fun x hx => h ha (ha.trans hx.1) hx.1)
  have mid (n : ℕ) {a b} (ha : 0 ≤ a) (hab : a ≤ b) {ε : ℝ} (hp : 0 < ε) :
      ∀ᶠ i in l, |(∫ x in a..b, f i x) - ∫ x in a..b, g x| <
        ((b-a) / 2^n) * (g a - g b) + ε := by
    induction n generalizing a b ε with
    | zero =>
      filter_upwards [hm, ((ht a ha).const_mul (b-a)).eventually_lt_const (lt_add_of_pos_right _ hp),
        ((ht b (ha.trans hab)).const_mul (b-a)).eventually_const_lt (sub_lt_self _ hp)] with i h u v
      rw [abs_lt, pow_zero, div_one]
      obtain ⟨_,_⟩ := bounds h.1 ha hab
      obtain ⟨_,_⟩ := bounds gm ha hab
      constructor <;> linarith
    | succ n ih =>
      let c := (a+b)/2
      have h₁ : a ≤ c := by dsimp [c]; linarith
      have h₂ : c ≤ b := by dsimp [c]; linarith
      filter_upwards [hm, ih ha h₁ (half_pos hp), ih (ha.trans h₁) h₂ (half_pos hp)] with i h u v
      rw [← intervalIntegral.integral_add_adjacent_intervals (int h.1 ha h₁) (int h.1 (ha.trans h₁) h₂),
        ← intervalIntegral.integral_add_adjacent_intervals (int gm ha h₁) (int gm (ha.trans h₁) h₂),
        add_sub_add_comm]
      refine (abs_add_le ..).trans_lt ((add_lt_add u v).trans_eq ?_)
      dsimp only [c]
      rw [pow_succ, div_mul_eq_div_div]
      ring
  have eq {f : ℝ → ℝ} (h : ∀ x, C ≤ x → f x = 0) :
      (∫ x in Ioi (0:ℝ), f x) = ∫ x in 0..C, f x := by
    rw [intervalIntegral.integral_of_le hc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun x hx => h _ (le_of_not_ge (fun e => hx.2 ⟨hx.1,e⟩)))
  refine Metric.tendsto_nhds.mpr (fun ε hp => ?_)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C-0)*(g 0-g C)/(ε/2)) one_lt_two
  filter_upwards [hm, mid n le_rfl hc (half_pos hp)] with i h hi
  rw [Real.dist_eq, eq h.2, eq gz]
  apply hi.trans
  rw [← lt_sub_iff_add_lt, sub_half, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm (ε/2)]
  exact (div_lt_iff₀ (half_pos hp)).mp hn

/-! ## Scaling a kernel -/

variable {M : Tape.WeightPlan}

namespace Side

/-- Convergence with bounded supports. -/
structure Runs (M : Tape.WeightPlan) (K : ℕ → Side) (g : ℝ → ℝ) : Prop where
  good : ∀ᶠ n in Tape.limFilter, (K n).Good
  cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in Tape.limFilter, ∀ v, C ≤ v → (K n).total (Tape.n n * v) = 0
  total (v : ℝ) (hv : 0 ≤ v) :
    Tendsto (fun n => (K n).total (Tape.n n * v) / ((Tape.n n : ℝ)^2 * M.val n))
      Tape.limFilter (𝓝 (g v))

lemma scale (K : Side) (M : Tape.WeightPlan) (n : ℕ) {J : ℝ} (hj : 0 < J) :
    (N n : ℝ) * (K.excess (J * U M n) / U M n) =
      (∫ v in Ioi (0:ℝ),
        K.total (Tape.n n * v) / ((Tape.n n : ℝ)^2 * M.val n) *
        speed (Tape.n n / (J * U M n) * v)) / J := by
  have hu := U_pos M n
  have ht := Tape.n_pos_real n
  have hm := M.pos_real n
  rw [excess, density_slope measurableSet_Ioi]
  have h := integral_comp_mul_left_Ioi (fun y => speed y / 2 * K.total (J * U M n * y)) 0
    (div_pos ht (mul_pos hj hu))
  rw [mul_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by positivity)] at h
  rw [← h, ← integral_const_mul, ← integral_div, ← integral_const_mul, ← integral_div]
  congr 1; ext v
  have e : (N n : ℝ) = U M n ^ 2 * 2 / ((Tape.n n : ℝ)^3 * M.val n) := by rw [U_sq]; field_simp
  rw [← mul_assoc (J * U M n), mul_div_cancel₀ _ (by positivity), e]
  field_simp

lemma speed_anti {a b} (ha : 0 ≤ a) (h : a ≤ b) : speed b ≤ speed a := by
  unfold speed; gcongr

lemma Runs.tendsto {K : ℕ → Side} {g} (h : Runs M K g) {J} (hj : 0 < J) :
    Tendsto (fun n => N n * ((K n).excess (J * U M n) / U M n)) Tape.limFilter
      (𝓝 ((∫ v in Ioi (0:ℝ), g v) / J)) := by
  obtain ⟨C,hc,hz⟩ := h.cutoff
  simp_rw [scale _ _ _ hj]
  refine (tendsto_integral_anti hc ?_ ?_).div_const _
  · filter_upwards [h.good, hz] with n k z
    refine ⟨?_, fun v hv => by rw [z v hv, zero_div, zero_mul]⟩
    have t := (Tape.n_pos_real n).le
    have a := div_nonneg t (mul_pos hj (U_pos M n)).le
    intro x hx y hy hxy
    exact mul_le_mul (div_le_div_of_nonneg_right
      (k.total_anti (mul_nonneg t hx) (mul_nonneg t hy)
        (mul_le_mul_of_nonneg_left hxy t)) (by positivity))
      (speed_anti (mul_nonneg a hx) (mul_le_mul_of_nonneg_left hxy a))
      (speed_pos _).le (div_nonneg (k.total_nn (mul_nonneg t hx)) (by positivity))
  · intro x hx
    have s : Tendsto (fun n => Tape.n n / (J * U M n) * x) Tape.limFilter (𝓝 0) := by
      simp_rw [mul_comm J, div_mul_eq_div_div]
      simpa using ((tends_height M).div_const J).mul_const x
    have l := (h.total x hx).mul ((continuous_speed.tendsto _).comp s)
    rwa [show speed 0 = 1 by simp [speed], mul_one] at l

end Side

variable {D : TPM.Deck E} {p : Nat.Primes} {A : Rows ℕ}

/-- Asymptotic formula from raw oriented kernels and their limits. -/
lemma cross_of_side {x y : Vox p A} {K L : ℕ → Side} {g g' : ℝ → ℝ}
    (k : Side.Runs M K g) (l : Side.Runs M L g')
    (price : ∀ᶠ n in Tape.limFilter, ∀ d ι H, 0 < H →
      Vox.price D x y n d ι H = ↑(H * logCard (A n) + ((K n).excess H + (L n).excess H))) :
    x.Cross D M N y (2 * ((∫ v in Ioi (0:ℝ), g v) + ∫ v in Ioi (0:ℝ), g' v)) := by
  intro J hj
  refine ⟨fun n => ((K n).excess (J * U M n) + (L n).excess (J * U M n)) / U M n, ?_, ?_⟩
  · rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [add_div, mul_add]
    exact (k.tendsto hj).add (l.tendsto hj)
  · filter_upwards [price] with n h d ι
    rw [h _ _ _ (mul_pos hj (U_pos _ _)), mul_add, mul_div_cancel₀ _ (U_pos M n).ne']
    congr 2
    ring

end OAI.NumberTheory.BSD.RADCOM.Rays

module

public import OAI.NumberTheory.BSD.RADCOM.C14.Param

/-!
# Numerical estimates for the archimedean separating cut

Use two copies of the large parameter: a fixed one q chosen sufficiently
large relative to the literal constants, then the outer parameter p
running through `OAI.NumberTheory.ShaFiniteness.large`. In particular the inner dyadic sensitivity
argument can start at q-dependent depth and run up to p.D uniformly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open OAI.NumberTheory.ShaFiniteness Filter Real

/-- Bin count per coordinate. -/
@[money_unfold] def H (q : Param) : ℕ := q.r ^ q.t

/-- Starting grid denominator and also sensitivity digit count. -/
@[money_unfold] def B (q : Param) : ℕ := H q * q.r

/-- Grid denominator at step j. -/
@[money_unfold] def N (q : Param) (j : ℕ) : ℕ := B q * 2 ^ j

/-- Detection packet width. -/
@[money_unfold] def f (q : Param) : ℕ := B q ^ 16

def h₀ (q : Param) : ℚ := 1 / f q

/-- Standard deviation divisor for all Gaussian inputs. The full reading
at grid B has standard deviation 10⁻⁸ after division. -/
@[money_unfold] def β (q : Param) : ℝ := 1e8 * √(log ((B q : ℝ)^2))

variable (q : Param)

instance : NeZero (H q) := by unfold H; infer_instance
instance : NeZero (B q) := by unfold B; infer_instance
instance (j : ℕ) : NeZero (N q j) := by unfold N; infer_instance
instance : NeZero (f q) := by unfold f; infer_instance

def initialExp (q : Param) : ℕ := q.t * q.t + q.t

lemma B_dyadic : B q = 2 ^ initialExp q := by rw [B, H, q.r_eq, initialExp, pow_add, pow_mul]
lemma H_dyadic : H q = 2 ^ (q.t * q.t) := by rw [H, q.r_eq, pow_mul]
lemma N_dyadic (j : ℕ) : N q j = 2 ^ (initialExp q + j) := by rw [N, B_dyadic, pow_add]

lemma N_zero : N q 0 = B q := by simp [N]
lemma N_succ (j : ℕ) : N q (j+1) = 2 * N q j := by simp [N, pow_succ]; ring

lemma H_dvd_B : H q ∣ B q := dvd_mul_right ..
lemma B_dvd_N (j) : B q ∣ N q j := dvd_mul_right ..
lemma N_dvd {j k} (h : j ≤ k) : N q j ∣ N q k :=
  mul_dvd_mul_left _ (pow_dvd_pow _ h)

lemma h₀_real : (h₀ q : ℝ) = 1 / f q := by unfold h₀; push_cast; rfl

lemma h₀_bounds : 0 < (h₀ q : ℝ) ∧ (h₀ q : ℝ) < 0.01 := by rw [h₀_real]; money

lemma β_lower : 1e40 ≤ β q := by money

lemma β_one : 1 ≤ β q := le_trans (by norm_num) (β_lower q)
lemma β_pos : 0 < β q := lt_of_lt_of_le zero_lt_one (β_one q)

lemma base_var : (β q)⁻¹ ^ 2 * log ((B q : ℝ)^2) = 1e-16 := by
  have hl : 0 < log ((B q : ℝ)^2) := by money
  rw [β, inv_pow, mul_pow, sq_sqrt hl.le]
  field_simp
  norm_num

lemma bin_var : (β q)⁻¹ ^ 2 * log ((H q : ℝ)^2) ≤ 1e-16 := by
  rw [← base_var q]
  have : 0 < H q := NeZero.pos _
  gcongr
  exact Nat.le_of_dvd (NeZero.pos _) (H_dvd_B q)

lemma refine_error :
    (β q)⁻¹ ^ 2 * (log ((B q : ℝ)^2) - log ((H q : ℝ)^2)) ≤ 1e-52 := by
  have : log ((B q : ℝ)^2) - log ((H q : ℝ)^2) = log ((q.r : ℝ)^2) := by
    have h₁ : 0 < H q := NeZero.pos _
    have h₂ := q.r_pos
    rw [B, Nat.cast_mul, mul_pow, log_mul (by positivity) (by positivity)]
    ring
  rw [this]
  money

/-- Gaussian tail scale coefficient, before multiplying by fourth root
of torus distance (and extra factor 16 for calls at that strike). -/
@[money_unfold] def scale (q : Param) (d b : ℝ) : ℝ :=
  1000 * (log ((H q : ℝ)^2) + 1) * √√(4*H q*d*b)

/-- Chaining charge for joins. J is a literal-service constant (≥1)
dominating the diameter constant. -/
@[money_unfold] def eta (q : Param) (J d b w : ℝ) : ℝ :=
  36*d * (16 * scale q d b * √√(4*J/√w))

/-- Total slope allowance on any packet rectangle of total depth ≤a.
J dominates packet cost constant as well. -/
@[money_unfold] def loss (J d w a : ℝ) : ℝ := J * a * (1+log (2*d*w/a))

/-- Total depth on a grid. -/
@[money_unfold] def depth (d w n : ℝ) : ℝ := d * (w/n^2)

/-- Bound on d₁ difference between synthesized flag and grid direct sum. -/
@[money_unfold] def fee (q : Param) (J d b w n : ℝ) : ℝ :=
  eta q J d b w + 2 * loss J d w (depth d w n)

lemma scale_one {d b : ℝ} (hd : 1 ≤ d) (hb : 1 ≤ b) : 1 ≤ scale q d b := by money

lemma eta_nonneg {J d b w : ℝ} (hd : 1 ≤ d) (hb : 1 ≤ b) : 0 ≤ eta q J d b w := by
  have : 0 ≤ scale q d b := zero_le_one.trans (scale_one _ hd hb)
  have : 0 ≤ d := zero_le_one.trans hd
  unfold eta; positivity

lemma log_nonneg₂ {d w a : ℝ} (hd : 1 ≤ d) (hw : 1 ≤ w) (ha : a ∈ Set.Ioc 0 1) :
    0 ≤ log (2*d*w/a) := by money

lemma loss_nonneg {J d w a : ℝ} (hJ : 0 ≤ J) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (ha : a ∈ Set.Ioc 0 1) : 0 ≤ loss J d w a := by
  have := log_nonneg₂ hd hw ha
  have := ha.1
  unfold loss; positivity

lemma sum_loss {J w a : ℝ} (hJ : 0 ≤ J) {d : ℕ} (hd : 1 ≤ (d:ℝ)) (hw : 1 ≤ w)
    (ha : a ∈ Set.Ioc 0 1) (b : Fin d → ℝ) (hb : ∀ i, 0 < b i) (hs : ∑ i, b i ≤ a) :
    ∑ i, J * b i * log (2*w/b i) ≤ loss J d w a := by
  let l := log (2*d*w/a)
  simp_rw [mul_assoc J, ← Finset.mul_sum]
  rw [loss, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hJ
  have hd' : 0 < (d:ℝ) := zero_lt_one.trans_le hd
  refine le_trans (b := ∑ i, (b i * l + a/d)) (Finset.sum_le_sum ?_) ?_
  · intro i _
    have hw' := zero_lt_one.trans_le hw
    have ha' := ha.1
    have hi := hb i
    rw [show 2*w/b i = 2*d*w/a * (a/d/b i) by field_simp,
      log_mul (by positivity) (by positivity), mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_comm, ← le_div_iff₀ hi]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne']
    unfold l
    linarith [mul_le_mul_of_nonneg_right hs (log_nonneg₂ hd hw ha)]

/-- Width used in passing from N to 2N. -/
@[money_unfold] def width (q : Param) (j : ℕ) : ℝ := (N q j : ℝ)^2 / (q.X * 2^j)

lemma width_one (j : ℕ) : 1 ≤ width q j := by money
lemma depth_step (j : ℕ) : depth 4 (width q j) (N q j) ∈ Set.Ioc 0 0.1 := by
  constructor <;> money

lemma fee_step (j : ℕ) {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    4 * fee q J 4 1 (width q j) (N q j) ≤ 1e-23 / ((j+1)*(j+2)) := by
  have hj : j + 2 ≤ (q.X * 2^j)^(0.01:ℝ) := by
    rcases le_total j q.t with h|h <;> money only [h]
  let S := q.X * 2^j
  have hN : (N q j : ℝ) = H q * S := by
    unfold N B S Param.X; push_cast; ring
  unfold fee eta scale width
  rw [hN]
  have hS : exp 1e100 ≤ S := by money only []
  have hJ' : J ≤ S^(0.001:ℝ) := by money only [hJ]
  have hH : 2 ≤ (H q : ℝ) := by money only []
  have hl : log (H q) ≤ S^(0.001:ℝ) := by money only []
  dsimp only [S] at *
  generalize q.X * 2^j = s at *
  generalize (H q : ℝ) = y at *
  money (budget := 500000) only [hS,hJ.1,hJ',hH,hl,hj]

/-- Numerical conditions for final uses of synthesis. -/
structure Fits (q : Param) (J d b w n a err : ℝ) : Prop where
  width : 1 ≤ w
  grid : depth d w n ∈ Set.Ioc 0 0.1
  deep : a ∈ Set.Ioc 0 0.1
  low : loss J d w a ≤ 1
  small : ∃ r : ℝ, 0 < r ∧
    (1e-21:ℝ)⁻¹ * (loss J d w a + r) + fee q J d b w n / r ≤ err

lemma eta_detect {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    eta q J 1 (B q) (f q) ≤ 1e-100 := by money

lemma loss_detect {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    loss J 1 (f q) (2 * (h₀ q : ℝ)) ≤ 1e-100 := by rw [h₀_real]; money

lemma loss_detect_grid (p : Param) {w J : ℝ}
    (hw : w ∈ Set.Icc 1 (p.t : ℝ)) (hJ : J ∈ Set.Icc 1 (p.t : ℝ)) :
    depth 1 w p.D ∈ Set.Ioc 0 0.1 ∧ loss J 1 w (depth 1 w p.D) ≤ 1e-100 := by
  exact ⟨⟨by money, by money⟩, by money⟩

lemma detect (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ))
    (hp : (f q : ℝ) ≤ p.t) (hp' : J ≤ p.t) :
    Fits q J 1 (B q) (f q) p.D (2 * (h₀ q : ℝ)) (1e-21 / 2) := by
  have hw : 1 ≤ (f q : ℝ) := by exact_mod_cast NeZero.pos (f q)
  obtain ⟨grid, loss⟩ := loss_detect_grid p ⟨hw, hp⟩ ⟨hJ.1, hp'⟩
  have ha := h₀_bounds q
  have low := loss_detect q hJ
  refine ⟨hw, grid, ⟨by linarith [ha.1], by linarith [ha.2]⟩, low.trans (by norm_num),
    1e-50, by norm_num, ?_⟩
  rw [fee]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add low le_rfl) (by positivity))
    (div_le_div_of_nonneg_right (add_le_add (eta_detect q hJ)
      (mul_le_mul_of_nonneg_left loss (by norm_num))) (by positivity))).trans ?_
  norm_num

lemma high (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ))
    (hp : (H q : ℝ) ≤ p.t) {w : ℝ} (hw : w ∈ Set.Icc (p.A0/2 : ℝ) (2*(p.A0:ℝ))) :
    Fits q J p.d p.W w p.D (p.P^(-0.2:ℝ)) (p.P^(-0.1:ℝ)) := by
  refine ⟨by money only [hw], ⟨by money only [hw], by money only [hw]⟩,
    ⟨by money only [], by money only []⟩, by money only [hw, hJ],
    p.P^(-0.2:ℝ), by money only [], ?_⟩
  unfold fee eta scale
  have h : 2 ≤ (H q : ℝ) := by money only []
  generalize (H q : ℝ) = z at *
  money (budget := 500000)

lemma outer (J : ℝ) (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    ∀ᶠ p : Param in large,
      (∃ j, N q j = p.D) ∧
      Fits q J 1 (B q) (f q) p.D (2 * (h₀ q : ℝ)) (1e-21 / 2) ∧
      ∀ w ∈ Set.Icc (p.A0/2 : ℝ) (2*(p.A0:ℝ)),
        Fits q J p.d p.W w p.D (p.P^(-0.2:ℝ)) (p.P^(-0.1:ℝ)) := by
  have et (a : ℝ) : ∀ᶠ p : Param in large, a ≤ p.t :=
    (tendsto_natCast_atTop_atTop.comp Param.tendsto_t).eventually (eventually_ge_atTop a)
  filter_upwards [Param.tendsto_t.eventually (eventually_ge_atTop (initialExp q)),
    et (f q), et J, et (H q)] with p h₁ h₂ h₃ h₄
  refine ⟨?_, detect q p hJ h₂ h₃, fun _ => high q p ⟨hJ.1,h₃⟩ h₄⟩
  have h : initialExp q ≤ 100*Param.B*p.t :=
    h₁.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨_, by rw [N_dyadic, p.D_dyadic, Nat.add_sub_of_le h]⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon

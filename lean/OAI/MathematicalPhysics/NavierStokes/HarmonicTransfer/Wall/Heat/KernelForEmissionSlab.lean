module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.TwoSidedDuhamelOperators

/-!
# Heat kernel for the emission slab

Two-sided Green symbol (`standard`) for
`∂t − c (-i∂z)^n` (one factor of the column operator of II.A12.3).
We construct kernels satisfying a few key properties (`Kernel`)
used to realize the solver as a Duhamel operator.
-/

open OAI.Analysis AsymptoticField.FourierTransform
open AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wall.Heat

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- Integration endpoint, in signed lag coordinates `d = t - v`. -/
def Side.stop : Side → 𝓡
  | .past => 22 * emissionTimescale - Time.start
  | .future => -(22 * emissionTimescale - Time.start)

def Side.interval (b : Side) : Set 𝓡 := uIcc 0 b.stop

def ball : Set 𝓡 := {y | ‖y‖ ≤ ‖emissionTimescale‖}

/-- Parabolic cutoff (in bounds only). -/
def gate (n : ℕ) (c d k : 𝓡) : ℝ :=
  if ‖d‖ * ‖c‖ * ‖k‖ ^ n ≤ 1 then 1 else 0

/-- The solution will be the sum over the two sides of the integral from
`d = 0` to `d = b.stop` of the spatial multiplier `sym b (t-d) d` applied
to the extended source at time `t-d`.

`jet` gives joint time-frequency symbol bounds with lag held fixed; `ode`
handles differentiation in lag with source time held fixed. -/
structure Kernel (n : ℕ) (c : 𝓡) where
  sym : Side → 𝓡 → 𝓡 → 𝓡 → 𝓒
  family (b) : TestOn (fun x => sym b x.1 x.2) (ball ×ˢ ball)
  jet (b) {v d} (hv : v ∈ ball) (hd : d ∈ ball) (k) :
    JetBound (ball ×ˢ {u | ‖u‖ ≤ ‖k‖}) (fun x => sym b x.1 d x.2) (v, k) (gate n c d k)
  jump (v) {k} (hk : ‖k‖ ≤ ‖K‖) :
    sym .past v 0 k + sym .future v 0 k = 1
  ode {b v d} (ht : v + d ∈ timeTile.dom) (hd : d ∈ b.interval) (k) :
    HasDerivAt (fun y => sym b v y k) ((c * k ^ n) • sym b v d k) d
  early {b v d} (hv : v ≤ 21 * emissionTimescale) (hd : d ∈ b.interval)
    (h : Early (v + d)) (hne : ¬ Early v) :
    sym b v d = 0

variable {v d t : 𝓡}

lemma Tpos : 0 < emissionTimescale := cpowN_pos _
lemma nTpos : 0 < ‖emissionTimescale‖ := norm_pos_iff.mpr Tpos.ne'

lemma time_bounds (ht : t ∈ timeTile.dom) :
    Time.start - emissionTimescale ≤ t ∧ t ≤ 21 * emissionTimescale := by
  obtain ⟨s, ⟨lo, hi⟩, h⟩ := ht
  obtain ⟨hl, hr⟩ := abs_le.mp (col_abs_lt Tpos.le (h.trans_lt Time.radius_lt)).le
  constructor
  · exact (sub_le_sub_right lo emissionTimescale).trans (by rwa [sub_le_comm, ← neg_sub t s, neg_le])
  · rw [show (21 : 𝓡) = 1 + 20 by norm_num, add_mul, one_mul]
    exact (sub_le_iff_le_add.mp hr).trans (add_le_add le_rfl hi)

lemma ball_dom (ht : t ∈ timeTile.dom) : t ∈ ball := Time.norm_le ht

lemma ball_zero : (0 : 𝓡) ∈ ball := (norm_zero.trans_le (norm_nonneg emissionTimescale))

lemma ball_sub (hv : v ∈ ball) (hd : d ∈ ball) : v - d ∈ ball :=
  sub_eq_add_neg v d ▸
    (IsUltrametricDist.norm_add_le_max v (-d)).trans (max_le hv ((norm_neg _).trans_le hd))

lemma ball_open : IsOpen ball := by
  simpa only [ball, Metric.closedBall, dist_zero_right] using
    IsUltrametricDist.isOpen_closedBall (0 : 𝓡) nTpos.ne'

namespace Side

lemma stop_ball (b : Side) : b.stop ∈ ball := by
  have h : ‖past.stop‖ ≤ ‖emissionTimescale‖ :=
    ball_sub (by
      change ‖22 * emissionTimescale‖ ≤ ‖emissionTimescale‖
      rw [norm_mul, norm_ofNat_col, one_mul]) Time.norm_start.le
  cases b
  · exact h
  · exact (norm_neg _).trans_le h

lemma interval_ball (b : Side) (hd : d ∈ b.interval) : d ∈ ball := by
  rcases mem_uIcc.mp hd with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact (AsymptoticField.norm_mono hl hr).trans b.stop_ball
  · have h := AsymptoticField.norm_mono (neg_nonneg.mpr hr) (neg_le_neg hl)
    rw [norm_neg, norm_neg] at h
    exact h.trans b.stop_ball

private lemma stop_pos : 0 < past.stop :=
  sub_pos.mpr (Time.start_neg.trans (mul_pos (by norm_num) Tpos))

lemma past_nonneg (hd : d ∈ past.interval) : 0 ≤ d := by
  rw [interval, uIcc_of_le stop_pos.le] at hd
  exact hd.1

lemma future_nonpos (hd : d ∈ future.interval) : d ≤ 0 := by
  have h : future.stop ≤ 0 := neg_nonpos.mpr stop_pos.le
  rw [interval, uIcc_of_ge h] at hd
  exact hd.2

lemma past_endpoint (ht : t ∈ timeTile.dom) : t - past.stop ≤ Time.start - emissionTimescale := by
  rw [stop, sub_le_comm, sub_sub_eq_add_sub]
  rw [show (22 : 𝓡) = 21 + 1 by norm_num, add_mul, one_mul]
  exact sub_le_sub (add_le_add (time_bounds ht).2 le_rfl) le_rfl

lemma future_endpoint (ht : t ∈ timeTile.dom) : 21 * emissionTimescale ≤ t - future.stop := by
  rw [stop, sub_neg_eq_add, ← sub_le_iff_le_add]
  apply le_trans _ (time_bounds ht).1
  rw [show (22 : 𝓡) = 21 + 1 by norm_num, add_mul, one_mul,
    add_sub_assoc, sub_add_eq_sub_sub, sub_self, zero_sub, neg_sub]

end Side

lemma gate_le_one (n : ℕ) (c d k : 𝓡) : gate n c d k ≤ 1 := by
  unfold gate
  split
  · exact le_rfl
  · exact zero_le_one

end HarmonicTransfer.Wall.Heat

end


noncomputable section

namespace HarmonicTransfer.Wall.Heat

open AsymptoticField Set Filter
open scoped FastCol Topology

namespace Symbol

variable [Scale] {v d k : 𝓡}

/-! ## Delay scale

We need a time window at source `v`, at least the delay to
the future end. It should be smooth positive even off the slab,
but for non-early sources it stays short of the early cut.
-/

def D (v : 𝓡) := 22 * emissionTimescale + v ^ 2 / emissionTimescale

lemma D_ge (v : 𝓡) : emissionTimescale ≤ D v :=
  le_add_of_le_of_nonneg
    (le_mul_of_one_le_left Tpos.le (by norm_num)) (div_nonneg (sq_nonneg _) Tpos.le)

lemma D_pos (v : 𝓡) : 0 < D v := Tpos.trans_le (D_ge v)

lemma jet_D (hv : v ∈ ball) : JetBound ball D v ‖emissionTimescale‖ := by
  have hj : JetBound ball (fun v => v) v ‖emissionTimescale‖ := JetBound.id hv (fun _ h => h)
  refine ((JetBound.const _).add ((hj.pow 2).div (JetBound.const _) Tpos.ne' le_rfl)).mono ?_
  rw [norm_mul, norm_ofNat_col, one_mul, sq, mul_div_cancel_right₀ _ nTpos.ne', max_self]

lemma norm_D (hv : v ∈ ball) : ‖D v‖ = ‖emissionTimescale‖ :=
  (jet_D hv).norm.antisymm (AsymptoticField.norm_mono Tpos.le (D_ge v))

lemma delay (ht : v + d ∈ timeTile.dom) : d ≤ D v := by
  apply le_trans (le_sub_iff_add_le'.mpr (time_bounds ht).2)
  rw [D, ← sub_le_iff_le_add', le_div_iff₀ Tpos]
  linarith only [sq_nonneg (v + emissionTimescale), sq_nonneg v, sq_nonneg emissionTimescale]

open Time (base base_pos base_gt base_sq)

lemma base_large (j) : 22 ≤ base j :=
  le_trans (by simpa using (natCast_lt_clogN 22).le)
    (by simpa using (base_gt j 1).le : clogN ≤ base j)

lemma moderate (hv : v ≤ 21 * emissionTimescale)
    (hne : ¬ Early v) (j) : D v ≤ base j * emissionTimescale := by
  rw [Early.iff] at hne
  push Not at hne
  have ab : |v| ≤ base (j + 1 + 1) * emissionTimescale := by
    refine abs_le.mpr ⟨(hne _).le, hv.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (base_large _)) Tpos.le
  have sqle : v ^ 2 / emissionTimescale ≤ base (j + 1) * emissionTimescale := by
    rw [← base_sq (j + 1), div_le_iff₀ Tpos, mul_assoc, ← sq, ← mul_pow, ← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) ab _
  refine (add_le_add (mul_le_mul_of_nonneg_right (base_large (j + 1)) Tpos.le) sqle).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (Time.double_base j) Tpos.le

lemma no_late_tail {p : 𝓡} (hd : d ≤ 0) (hv : v ≤ 21 * emissionTimescale)
    (h : Early (v + d)) (hne : ¬ Early v)
    (hp : 1 < p * D v) : E (p * d) = 0 := by
  by_contra nz
  obtain ⟨j, hj⟩ := Early.iff.mp h
  have hpp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans hp) (D_pos v).le
  have hw : -d ≤ base (j + 1) * emissionTimescale := by
    refine (le_mul_of_one_le_left (neg_nonneg.mpr hd) hp.le).trans ?_
    rw [mul_comm p, mul_assoc, mul_neg, ← base_sq (j + 1), sq, mul_right_comm _ _ emissionTimescale]
    exact mul_le_mul (moderate hv hne _) ((not_too_late
      (mul_nonpos_of_nonneg_of_nonpos hpp.le hd) nz).trans (base_gt _ _).le)
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hpp.le hd))
      (mul_nonneg (base_pos _).le Tpos.le)
  apply hne
  exact Early.slide hj (by rwa [sub_add_eq_sub_sub, sub_self, zero_sub])

/-! ## The kernel -/

lemma growth {b p} (ht : v + d ∈ timeTile.dom) (hd : d ∈ b.interval)
    (hb : branch b (p * D v) ≠ 0) : p * d < 2 := by
  cases b
  · rcases le_total p 0 with hp | hp
    · exact (mul_nonpos_of_nonpos_of_nonneg hp (Side.past_nonneg hd)).trans_lt zero_lt_two
    refine (mul_le_mul_of_nonneg_left (delay ht) hp).trans_lt ?_
    exact lt_of_not_ge fun h => hb (near_zero h)
  · have h : 1 < p * D v := lt_of_not_ge fun h => hb (far_zero h)
    have hp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans h) (D_pos v).le
    exact (mul_nonpos_of_nonneg_of_nonpos hp.le (Side.future_nonpos hd)).trans_lt zero_lt_two

lemma cut_one (hk : ‖k‖ ≤ ‖K‖) : ccut emissionTimescale k = 1 := by
  refine ccut_eq_one_of_lt Tpos (hk.trans_lt ?_)
  rw [K, emissionTimescale, norm_cpowN, norm_cpowN, Real.exp_lt_exp]
  norm_num

lemma cut_zero (hk : ‖emissionTimescale‖ < ‖k‖) : ccut emissionTimescale k = 0 :=
  short_ccut Tpos hk

variable (n : ℕ) (c : 𝓡)

-- `ccut` is an auxiliary high-frequency cutoff for the Fourier API.
-- `E` is the fundamental solution, smoothly clipped so the kernel is
-- regular even off the region of interest; on the relevant branch
-- the clip is inactive by `growth`.
def sym (b : Side) (v d k : 𝓡) : 𝓒 :=
  (ccut emissionTimescale k * branch b (c * k ^ n * D v) * E (c * k ^ n * d) : 𝓡)

lemma conjugate (b : Side) (v d k) :
    star (sym n c b v d (-k)) = sym n (c * (-1) ^ n) b v d k := by
  unfold sym
  rw [ccut_neg, ← neg_one_mul k, mul_pow, ← mul_assoc c]
  simp

lemma jump (v) (hk : ‖k‖ ≤ ‖K‖) :
    sym n c .past v 0 k + sym n c .future v 0 k = 1 := by
  unfold sym
  rw [cut_one hk, mul_zero, E_cexp zero_le_two, cexp_zero, one_mul, one_mul, mul_one, mul_one]
  simp [branch, near]

lemma ode_E {p : 𝓡} (h : p * d < 2) :
    HasDerivAt (fun y => E (p * y)) (p * E (p * d)) d := by
  have hi : HasDerivAt (fun y => p * y) p d := by
    simpa only [mul_one] using (hasDerivAt_id' d).const_mul p
  rw [mul_comm p (E _)]
  exact (deriv_E h).comp d hi

lemma ode {b} (ht : v + d ∈ timeTile.dom) (hd : d ∈ b.interval) (k) :
    HasDerivAt (fun y => sym n c b v y k) ((c * k ^ n) • sym n c b v d k) d := by
  unfold sym
  by_cases hb : branch b (c * k ^ n * D v) = 0
  · simp only [hb, mul_zero, zero_mul, map_zero, smul_zero]
    exact hasDerivAt_const _ _
  rw [Algebra.smul_def, ← map_mul, mul_left_comm]
  exact (Algebra.linearMap 𝓡 𝓒).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt d
    ((ode_E (growth ht hd hb)).const_mul _)

lemma early {b} (hv : v ≤ 21 * emissionTimescale) (hd : d ∈ b.interval)
    (h : Early (v + d)) (hne : ¬ Early v) : sym n c b v d = 0 := by
  cases b
  · exact (hne (h.mono (le_add_of_nonneg_right (Side.past_nonneg hd)))).elim
  funext k
  rw [sym, branch, Pi.zero_apply]
  rcases le_or_gt (c * k ^ n * D v) 1 with hp | hp
  · rw [far_zero hp, mul_zero, zero_mul, map_zero]
  rw [no_late_tail (Side.future_nonpos hd) hv h hne hp, mul_zero, map_zero]

/-! ## Symbol estimates -/

lemma reg (b) : RegularOn (fun x => sym n c b x.1.1 x.1.2 x.2) ((ball ×ˢ ball) ×ˢ univ) := by
  unfold sym
  apply RegularOn.ofReal
  refine RegularOn.mul (RegularOn.mul ?_ ((regular_branch b).after ?_)) (regular_E.after ?_)
  · exact (regular_ccut _).after (by fun_prop)
  · unfold D
    fun_prop (disch := exact fun _ _ => Tpos.ne')
  · fun_prop

variable {M : ℝ}

lemma jet_last (d k : 𝓡) :
    JetBound (testBall (rad (c * k ^ n * d))) E (c * k ^ n * d) (gate n c d k) := by
  unfold gate
  rw [mul_assoc ‖d‖, mul_comm ‖d‖, ← norm_pow, ← norm_mul, ← norm_mul]
  split
  · exact jet_E_small ‹_›
  · exact jet_E_large (not_le.mp ‹_›)

/-- Joint symbol estimates in (source time, frequency) at fixed lag.
We allow frequency radius slightly larger than `‖k‖` at low frequency
in order to satisfy the band limit required by the Fourier API. -/
lemma jet (b) (hv : v ∈ ball) (hd : d ∈ ball) (hk : ‖k‖ ≤ M)
    (hM : M = ‖k‖ ∨ M ≤ ‖emissionTimescale‖ ∧ ‖c‖ * M ^ n * ‖emissionTimescale‖ ≤ 1) :
    JetBound (ball ×ˢ testBall M) (fun x => sym n c b x.1 d x.2) (v, k) (gate n c d k) := by
  have hm0 := (norm_nonneg _).trans hk
  have size {x} (hx : x ∈ ball) : ‖c‖ * M ^ n * ‖x‖ ≤ rad (c * k ^ n * x) := by
    rcases hM with rfl | h
    · rw [rad, norm_mul (c * _), norm_mul c, norm_pow]
      exact le_max_right _ _
    exact le_max_of_le_left ((mul_le_mul_of_nonneg_left hx (by positivity)).trans h.2)
  let P := ball ×ˢ testBall M
  have hr : JetBound P Prod.snd (v, k) M := by
    refine PositiveOrderJetBound.cjet ?_ hk
    exact positiveOrderJetBound_snd (norm_zero.trans_le hm0) (fun _ h => h.2)
  have hdj := (jet_D hv).comp_fst (p := (v, k)) (R := P) (fun _ h => h.1)
  rw [← norm_D hv] at hdj
  have hp := (JetBound.const c).mul (hr.pow n)
  have hb := (jet_branch b _).comp_ball ((hp.mul hdj).mono (size (norm_D hv).le))
  have he := (jet_last n c d k).comp_ball (x := (v, k))
    ((hp.mul (JetBound.const d)).mono (size hd))
  have hmc : M ≤ max ‖k‖ ‖emissionTimescale‖ := hM.elim
    (fun h => le_max_of_le_left h.le) (fun h => le_max_of_le_right h.1)
  have hc := (cjet_ccut Tpos k).comp_ball (hr.mono hmc)
  exact ((hc.mul hb).mul he).ofReal.mono (by rw [one_mul, one_mul])

lemma exists_radius (hn : 0 < n) : ∃ r : ℝ, 0 < r ∧ r ≤
    ‖emissionTimescale‖ ∧ ‖c‖ * r ^ n * ‖emissionTimescale‖ ≤ 1 := by
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  have h : ContinuousAt (fun r => ‖c‖ * r ^ n * ‖emissionTimescale‖) 0 := by fun_prop
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds nTpos),
    mem_nhdsWithin_of_mem_nhds (h.eventually (gt_mem_nhds (a := 1) (by simp [zero_pow hn.ne'])))]
      with r hr hs he
  exact ⟨hr, (mem_Iio.mp hs).le, (mem_Iio.mp he).le⟩

lemma family (hn : 0 < n) (b) : TestOn (fun x => sym n c b x.1 x.2) (ball ×ˢ ball) := by
  refine ⟨reg n c b, ⟨‖emissionTimescale‖, ?_⟩, ?_⟩
  · intro _ _ k hk
    rw [sym, cut_zero hk, zero_mul, zero_mul, map_zero]
  obtain ⟨r, hr, small⟩ := exists_radius n c hn
  refine ⟨r⁻¹, ?_⟩
  rintro ⟨v, d⟩ ⟨hv, hd⟩
  refine ⟨1, fun k => ?_⟩
  have hj := jet n c b hv hd (le_max_left ‖k‖ r)
    (by rcases max_choice ‖k‖ r with h | h
        · exact .inl h
        · rw [h]
          exact .inr small)
  refine (hj.mono (gate_le_one ..)).right
    (fun x (hx : ‖x‖ * r⁻¹ ≤ 1) => ⟨ball_zero, ?_⟩)
  rw [← div_eq_mul_inv, div_le_one hr] at hx
  exact le_max_of_le_right hx

end Symbol

variable [Scale] {n : ℕ}

open Symbol

/-- Delayed-splitting kernel. -/
public def standard (hn : 0 < n) (c) : Kernel n c where
  sym := sym n c
  family := family n c hn
  jet b _ _ hv hd _ := jet n c b hv hd le_rfl (.inl rfl)
  jump v := jump n c v
  ode := ode n c
  early := early n c

public lemma star_standard (hn : 0 < n) (c b v d k) :
    star ((standard hn c).sym b v d (-k)) = (standard hn (c * (-1) ^ n)).sym b v d k :=
  conjugate n c b v d k

end HarmonicTransfer.Wall.Heat

end

end OAI.MathematicalPhysics.NavierStokes

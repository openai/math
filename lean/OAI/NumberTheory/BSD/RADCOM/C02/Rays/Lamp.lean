module
import Mathlib.MeasureTheory.Order.Group.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Path
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Pulse
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Crossing
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Active

/-!
# Pulse profile for caption ranges

We use a common radial tent profile in the open reciprocal band, independent
of the finite place. At every interior radius the profile tends to that radius.
The finite slopes (of order n) suffice; we will use the exact same tents for
the eventual packet shear, without requiring a rate of approximation to an
ideal lattice at the scale of printer temperatures.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open CT Fan Set MeasureTheory Filter Topology OAI.NumberTheory.RankCircuits

abbrev beam (I : Band) := Ioo I.nuHi⁻¹ I.nuLo⁻¹

lemma beam_pos {I : Band} {r} (h : r ∈ beam I) : 0 < r :=
  lt_trans (by positivity) h.1

lemma beam_int (I : Band) : IntegrableOn (fun r => r) (beam I) dR :=
  (int_radius (by positivity)).mono_set Ioo_subset_Ico_self

structure Lamp (I : Band) where
  ψ : ℕ → Profile I
  pulse (n) : Pulse (Tape.n n) (ψ n).val
  tendsto {r} : r ∈ beam I → Tendsto (fun n => ψ n r) atTop (𝓝 r)

lemma lamp_exists (I : Band) : Nonempty (Lamp I) := by
  let δ (n) : ℝ := I.nuLo⁻¹ / (Tape.n n)
  have aux (n) :
      ∃ ψ : Profile I, Pulse (Tape.n n) ψ.val ∧
        ∀ r ∈ Icc (I.nuHi⁻¹ + δ n) (I.nuLo⁻¹ - δ n), r - ψ r ≤ δ n := by
    have s := Tape.n_pos_real n
    have one : 1 ≤ (Tape.n n : ℝ) := by exact_mod_cast Tape.n_pos n
    have d : 0 < δ n := by unfold δ; positivity
    have hi (r) (hr : r ∈ beam I) : r ≤ Tape.n n * δ n := by
      refine le_trans hr.2.le (le_of_eq ?_)
      dsimp [δ]
      field_simp
    obtain ⟨f,h,b,c⟩ := pulse_envelope (by positivity) s d d continuous_id'
      (fun _ hr => (beam_pos hr).le) hi
      (fun x y => (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) one))
    have j := h.radial
    refine ⟨⟨f,j.meas,j.nonneg, ?_, ?_⟩,h,c⟩
    · intro r hr; simpa [indicator_of_mem hr] using b r
    · intro r hr
      exact le_antisymm (by simpa [indicator_of_notMem hr] using b r) (j.nonneg r)
  choose ψ h e using aux
  refine ⟨⟨ψ,h,?_⟩⟩
  intro r hr
  have hn : Tendsto Tape.n atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => (Nat.le_succ n).trans (Nat.self_le_factorial _))
      tendsto_id
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have err : Tendsto (fun n => r - ψ n r) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => sub_nonneg.mpr ((ψ n).le hr)) ?_ hd
    filter_upwards [hd.eventually_le_const (sub_pos.mpr hr.1),
      hd.eventually_le_const (sub_pos.mpr hr.2)] with n h₁ h₂
    exact e n r ⟨by linarith, by linarith⟩
  simpa using err.const_sub r

lemma beam_mass (I : Band) : (∫ r in beam I, r ∂dR) = I.ell := by
  rw [beam, ← integral_Ico_eq_integral_Ioo,
    integral_radius (by positivity)
      ((inv_strictAnti₀ (by positivity) I.nuLo_lt_nuHi).le)]
  rw [Real.log_div (by positivity) (by positivity)]
  simp only [Band.nuLo,Band.nuHi,Band.ell, Real.log_inv, Real.log_exp]
  ring

lemma beam_width (I : Band) (p : Nat.Primes) :
    I.nuLo⁻¹ ≤ p.val * I.nuHi⁻¹ := by
  have h : Real.exp (I.hi-I.lo) ≤ 2 :=
    (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [I.small, Real.log_two_gt_d9])
  rw [Real.exp_sub] at h
  have k : I.nuHi / I.nuLo ≤ p.val :=
    h.trans (by exact_mod_cast p.prop.two_le)
  field_simp at k ⊢
  exact k

namespace Lamp
variable {I : Band} (L : Lamp I)

lemma error : Tendsto (fun n => (L.ψ n).error) Tape.limFilter (𝓝 0) := by
  unfold Profile.error
  refine Tendsto.mono_left ?_ Tape.limFilter_le
  rw [show 0 = ∫ _ in beam I, (0 : ℝ) ∂dR by simp]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (measurable_id'.sub (L.ψ n).measurable).aestronglyMeasurable) (beam_int _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((L.ψ n).le hr))]
    exact sub_le_self _ ((L.ψ n).nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simpa using (L.tendsto hr).const_sub r

lemma le_abs (n) (r) : L.ψ n r ≤ |r| := by
  by_cases h : r ∈ beam I
  · exact ((L.ψ n).le h).trans (le_abs_self _)
  · rw [(L.ψ n).zero h]
    exact abs_nonneg _

def depth (t : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Tape.n n * t * L.ψ n r

abbrev slope (t : ℝ) (n : ℕ) : ℝ := Tape.n n * t * Tape.n n

variable {t : ℝ}

lemma pulse_depth (ht : 0 ≤ t) (n) : Pulse (slope t n) (L.depth t n) :=
  (L.pulse n).mul (by positivity)

lemma slope_le (t : ℝ) :
    ∀ᶠ n in Tape.limFilter, slope t n ≤ (Tape.n n : ℝ)^5 := by
  filter_upwards [((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp Tape.tendsto_n_real).eventually
    (eventually_ge_atTop t)] with n hn
  calc
    _ ≤ Tape.n n * (Tape.n n : ℝ)^3 * Tape.n n := by unfold slope; gcongr; exact hn
    _ = _ := by ring

lemma radial (ht : 0 ≤ t) (n) : Radial (L.depth t n) :=
  (L.pulse_depth ht n).radial

lemma depth_out (t) (n) {r} (hr : r ∉ beam I) : L.depth t n r = 0 := by
  simp [depth, (L.ψ n).zero hr]

lemma depth_cap (ht : 0 ≤ t) (n) (r) :
    L.depth t n r ≤ Tape.n n * t / I.nuLo := by
  rw [div_eq_mul_inv]
  by_cases h : r ∈ beam I
  · exact mul_le_mul_of_nonneg_left (((L.ψ n).le h).trans h.2.le) (by positivity)
  · rw [L.depth_out t n h]; positivity

def side (t u : ℝ) (n : ℕ) (w : ℝ) : Side where
  h r := w * L.depth u n r
  g r x := w * (L.depth t n r - L.depth u n r - x * |r|)⁺

variable {u : ℝ}

lemma side_good (ht : 0 ≤ t) (hu : 0 ≤ u) (n) {w} (hw : 0 ≤ w) :
    (L.side t u n w).Good := by
  have a := L.radial ht n
  have b := L.radial hu n
  have mg : Measurable (Function.uncurry (L.side t u n w).g) :=
    measurable_const.mul ((((a.meas.sub b.meas).comp measurable_fst).sub
      (measurable_snd.mul measurable_fst.norm)).posPart)
  refine ⟨(b.mul hw).meas, (b.mul hw).int, mg, fun _ _ _ => mul_nonneg hw (posPart_nonneg _),
    ?_, ?_⟩
  · intro r x _ y _ h
    unfold side
    dsimp
    refine mul_le_mul_of_nonneg_left (sup_le_sup ?_ le_rfl) hw
    gcongr
  · intro x hx
    apply (a.mul hw).int.mono'
      ((mg.comp (measurable_id'.prodMk (measurable_const (a := x)))).aestronglyMeasurable)
    filter_upwards with r
    change ‖w * _‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (posPart_nonneg _))]
    refine mul_le_mul_of_nonneg_left (sup_le ?_ (a.nonneg _)) hw
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (b.nonneg _))

lemma side_cutoff (ht : 0 ≤ t) (hu : 0 ≤ u) (n) (w) {v} (hv : t ≤ v) :
    (L.side t u n w).total (Tape.n n * v) = 0 := by
  unfold Side.total
  have h (r) : L.depth t n r - L.depth u n r - Tape.n n * v * |r| ≤ 0 := by
    apply sub_nonpos.mpr
    refine (sub_le_self _ ((L.radial hu n).nonneg r)).trans ?_
    unfold depth
    have : 0 ≤ v := ht.trans hv
    exact mul_le_mul (by gcongr) (L.le_abs n r) ((L.ψ n).nonneg _) (by positivity)
  simp [side, posPart_eq_zero.mpr (h _)]

private def amount (t u v : ℝ) (n : ℕ) : ℝ :=
  ∫ r in beam I, ((t-u) * L.ψ n r - v * |r|)⁺ ∂dR

private lemma pos_left_mul {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    a * x⁺ = (a*x)⁺ := by
  change a * max x 0 = max _ _
  rw [mul_max_of_nonneg _ _ ha, mul_zero]

private lemma total_eq (t u) (n) (w) {v} (hv : 0 ≤ v) :
    (L.side t u n w).total (Tape.n n * v) = w * Tape.n n * L.amount t u v n := by
  unfold amount Side.total
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp [side]
  by_cases hr : r ∈ beam I
  · rw [indicator_of_mem hr, mul_assoc w, Lamp.pos_left_mul (Tape.n_pos_real n).le]
    unfold depth
    ring_nf
  · rw [indicator_of_notMem hr, L.depth_out t n hr, L.depth_out u n hr,
      sub_zero, posPart_eq_zero.mpr (sub_nonpos.mpr (by positivity)), mul_zero]

private lemma amount_tendsto (ht : 0 ≤ t) (hu : 0 ≤ u) {v} (hv : 0 ≤ v) :
    Tendsto (L.amount t u v) Tape.limFilter (𝓝 ((t-u-v)⁺ * I.ell)) := by
  rw [← beam_mass, ← integral_const_mul]
  unfold amount
  refine Tendsto.mono_left ?_ Tape.limFilter_le
  refine tendsto_integral_of_dominated_convergence (fun r => t * r)
    (fun n => (((measurable_const.mul (L.ψ n).measurable).sub
      (measurable_const.mul measurable_id'.norm)).posPart).aestronglyMeasurable)
    ((beam_int I).const_mul _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
    exact sup_le ((sub_le_self _ (by positivity)).trans
      (mul_le_mul (sub_le_self _ hu) ((L.ψ n).le hr) ((L.ψ n).nonneg _) ht))
      (mul_nonneg ht (beam_pos hr).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [mul_comm _ r, pos_left_mul (beam_pos hr).le,
      show r * (t-u-v) = (t-u)*r-v*|r| by rw [abs_of_pos (beam_pos hr)]; ring]
    exact (((L.tendsto hr).const_mul _).sub_const _).max tendsto_const_nhds

end Lamp

variable {F : NF} {M : Tape.WeightPlan}

abbrev candle (R : Tape.Request F M) (n : ℕ) : ℝ :=
  Fintype.card (R.d.idx n) * (layers R.B n : ℝ)

lemma lamp_runs (R : Tape.Request F M) (L : Lamp R.B.band)
    {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Side.Runs M (fun n => L.side t u n (candle R n))
      (fun v => R.mass * (t-u-v)⁺) where
  good := .of_forall fun n => L.side_good ht hu n (by unfold candle; positivity)
  cutoff := ⟨t,ht,.of_forall fun _ _ => L.side_cutoff ht hu _ _⟩
  total v hv := by
    rw [show R.mass * (t-u-v)⁺ = R.d.ratio * R.B.h * ((t-u-v)⁺ * R.B.ell) by
      unfold Tape.Request.mass Box.mass; ring]
    have height : Tendsto (fun n => layers R.B n / (Tape.n n : ℝ))
        Tape.limFilter (𝓝 R.B.h) := Witt.tendsto_layers R.B
    refine ((R.d.tendsto_ratio.mul height).mul (L.amount_tendsto ht hu hv)).congr' ?_
    filter_upwards with n
    rw [L.total_eq _ _ _ _ hv]
    unfold candle
    have := Tape.n_pos_real n
    have := M.pos_real n
    field_simp

end OAI.NumberTheory.BSD.RADCOM.Rays

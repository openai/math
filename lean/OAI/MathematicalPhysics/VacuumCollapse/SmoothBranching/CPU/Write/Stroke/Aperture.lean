module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Stroke.Stroke
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Writing terminal: from the spectrum back to the temporal waveforms

Cr3–4. The aim is to read off *values*
of the fields sent through the writing terminals, through high cost.

Here we develop the estimates through recoding. Even though the
actual moment operations are aperture-limited, we can use the formal
differential model for the payloads we will send.

Recall `Band` means a spectrum with a main frequency window and
negligible tails.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Stroke

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.UPar
open Spec Ultra Param Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate

/-! ## Extra localization of spectra -/

def Inside (z : ℝ) (f : Spec1) : Prop :=
  ∀ q, z < |q-1| → f q = 0

namespace Inside

variable {z : ℝ} {f : Spec1}

lemma compact (hf : Inside z f) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (1 : ℝ) z)
    (fun q hq => Metric.mem_closedBall.mpr (by
      rw [Real.dist_eq]
      exact le_of_not_gt fun h => hq (hf q h)))

lemma germ (hf : Inside z f) {q : ℝ} (hq : z < |q-1|) :
    f =ᶠ[𝓝 q] fun _ => 0 :=
  (((continuous_id.sub continuous_const).abs).continuousAt.eventually
    (lt_mem_nhds hq)).mono fun _ => hf _

lemma deriv (hf : Inside z f) (g : ℂ) (n : ℕ) :
    Inside z (D g n f) := by
  intro q hq
  rw [D_const_of_germ _ _ (hf.germ hq), ite_self]

lemma mon (hf : Inside z f) (g : ℝ) (r : Key) : Inside z (mon z g r f) := by
  intro q hq
  rw [Stroke.mon, hf.deriv _ _ q hq, mul_zero]

lemma decode (hf : Inside z f) (J : ℕ) (g : ℝ) (c) :
    Inside z (decode J z g c f) := by
  intro q hq
  exact Finset.sum_eq_zero fun r _ => by rw [hf.mon g r q hq, mul_zero]

end Inside

section

variable [Scale]

/-- Condition imposed out through all YY orders.
This is one way of handling the aperture error in terminal recoding. -/
structure Tight (z g : Hy ℝ) (f : Hy Spec1) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  inside : Ev (Inside z f)
  jet {n : Hy ℕ} : Std YY n → ∀ q : Hy ℝ, Cost 0 (D g n f q)

structure Link (z g : Hy ℝ) (F : Hy Frame) : Prop extends Ratios z g F where
  frame : FrameOK F
  width : ExactCost β z
  pitch : ExactCost (1 - 0.82*δ) g
  ratio (i : Fin 4) : Cost (0.01*δ) (F.hIn / g / F.HIn i)
  no_d : Ev (F.d = 0)
  no_ξ : Ev (F.ξ = 0)

namespace Tight

variable {z g : Hy ℝ} {f : Hy Spec1} (hf : Tight z g f)
include hf

lemma app (q : Hy ℝ) : Cost 0 (f q) := by
  simpa only [D_zero] using hf.jet (.const 0) q

lemma compact : Ev (HasCompactSupport f) := hf.inside.mono Inside.compact

lemma deriv {n : Hy ℕ} (hn : Std YY n) : Tight z g (D g n f) := by
  refine ⟨hf.smooth.mono (D_smooth _ _), hf.inside.mono (fun h => h.deriv _ _), ?_⟩
  intro k hk q
  simp only [D_comp]
  exact hf.jet (hk.map₂ hn (·+·)) q

lemma mon_bound (hz : Ev (0 < z)) {r : Hy Key} (hr : Std YY r) (q : Hy ℝ) :
    Cost 0 (mon z g r f q) := by
  by_cases hq : Ev (z < |q-1|)
  · refine .of_zero ?_
    filter_upwards [hf.inside, hq] with _ h hq using h.mon _ _ _ hq
  have e : Cost 0 (X z q) := by
    refine (Cost.const (1 : ℝ)).of_le ?_
    filter_upwards [hz, ev_not.mpr hq] with _ hz hq
    rw [X, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz]
    exact (div_le_one hz).mpr (le_of_not_gt hq)
  exact (e.pow_zero_cost (hr.map Prod.fst)).mul_right (hf.jet (hr.map Prod.snd) q)

lemma decode (hz : Ev (0 < z)) (hg : Cost 0 ((g : ℂ)/z)) {c : Hy (Key → ℂ)}
    (hc : ∀ s : Hy Key, Ev (s ∈ box cpOrder) → Cost 0 (c s)) :
    Tight z g (decode cpOrder z g c f) := by
  refine ⟨hf.smooth.mono (decode_smooth cpOrder z g c),
    hf.inside.mono (fun h => h.decode _ _ _), ?_⟩
  intro n hn q
  have hs : Std YY (splits cpOrder n) :=
    (cpStd.mono (by decide)).map₂ hn splits
  have eq : Ev (D g n (Stroke.decode cpOrder z g c f) q =
      ∑ s ∈ splits cpOrder n, c s.1 * entry z g n s * mon z g (nextKey n s) f q) :=
    hf.smooth.mono fun h => D_decode _ _ _ _ _ h _
  refine Cost.of_eq (Cost.sum hs fun s hs' => ?_) eq
  have hs := fin_std hs hs'
  refine ((hc s.1 (hs'.mono fun h => (Finset.mem_product.mp h).1)).mul_right
    ?_).mul_right (hf.mon_bound hz (hn.map₂ hs nextKey) q)
  exact ((Cost.std (by ustd [hn, hs])).mul_right (hg.pow_zero_cost (hs.map Prod.snd))).mul_right
    (.std (by ustd [hs]))

lemma band [Fact Scale.Ok] (hz : ExactCost β z) : Band 0 f where
  rapid := (ev_and.mpr ⟨hf.smooth, hf.compact⟩).mono fun h =>
    Rapid.compact h.1.continuous h.2
  bound q := (hf.app q).bound
  tails q off j _ := by
    have hq : Ev (z < |q-1|) := by
      by_contra h
      refine off ((hz.cost.mono (show Ev (e ≤ β) by upar)).of_le ?_).real
      exact (ev_not.mpr h).mono fun h => le_of_not_gt h
    intro h
    have nz := h.nz (.of_forall one_ne_zero)
    have bad : Ev False := by
      filter_upwards [nz, hf.inside, hq] with _ nz hf hq
      exact nz (by rw [hf q hq, norm_zero, zero_mul])
    exact ev_const.mp bad

end Tight
end

/-! ## A suppression lemma

We use this consequence of integration by parts (uniform tails from
a family of moment estimates) also in preparing the payloads.
-/

lemma norm_lag (h g u : ℝ) : ‖lag h g u‖ = |g| / |h| * |u| := by
  simp [lag, Complex.norm_real]

section
variable [Scale] [Fact Scale.Ok]

private lemma suppress {b v w y : Hy ℝ} (hb : Std YY b) (hb' : Ev (0 < b))
    (hv : Ev (v ≠ 0)) (hs : Cost b v⁻¹) (hw : Cost 0 (w/v))
    (mom : ∀ k : Hy ℕ, Std YY k → Cost 0 (v^k * y))
    {a : Hy ℝ} (ha : Std YY a) {j : Hy ℕ} (hj : Std YY j) :
    Cost a (y * w^j) := by
  let n : Hy ℕ := ⌈a / b⌉₊
  have hn : Std YY n := by unfold n; ustd [ha, hb]
  have e : Ev (a ≤ b * n) :=
    hb'.mono fun hp => (div_le_iff₀' hp).mp (Nat.le_ceil _)
  have t := ((hs.pow hn).mul_right (mom (n+j) (by ustd [hn, hj]))).mono e
  refine (t.mul_right (hw.pow_zero_cost hj)).congr ?_
  filter_upwards [hv] with i hi
  rw [pow_add, inv_pow, mul_assoc (v^n), inv_mul_cancel_left₀ (pow_ne_zero _ hi),
    div_pow, mul_comm _ y, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hi)]

lemma suppress_lag {b h g H u x : Hy ℝ} (hb : Std YY b) (hb' : Ev (0 < b))
    (h₁ : Ev (0 < h)) (hg : Ev (0 < g)) (hp : Ev (0 < H)) (hH : Cost 0 H)
    (hr : Cost b (h/g/H))
    (hu : Ev (H ≤ |u|)) (hx : Cost 0 (x-u))
    {y : Hy ℂ} (mom : ∀ k : Hy ℕ, Std YY k → Cost 0 (lag h g u ^ k * y))
    {a : Hy ℝ} (ha : Std YY a) {j : Hy ℕ} (hj : Std YY j) :
    Cost a (‖y‖ * (1+|x|)^j) := by
  let v : Hy ℝ := ‖lag h g u‖
  have hv : Ev (v ≠ 0 ∧ v⁻¹ = h/g/|u|) := by
    filter_upwards [h₁, hg, hp, hu] with i h₁ hg hp hu
    have hu := hp.trans_le hu
    rw [show v = _ from norm_lag h g u, abs_of_pos h₁, abs_of_pos hg]
    exact ⟨(mul_pos (div_pos hg h₁) hu).ne', by rw [mul_inv, inv_div, div_eq_mul_inv _ |u|]⟩
  have hs : Cost b v⁻¹ := by
    refine hr.of_le ?_
    filter_upwards [hv, h₁, hg, hp, hu] with i hv h₁ hg hp hu
    rw [hv.2, Real.norm_of_nonneg (div_nonneg (div_pos h₁ hg).le (abs_nonneg _))]
    exact div_le_div_of_nonneg_left (div_pos h₁ hg).le hp hu
  have hw : Cost 0 ((1+|x|)/v) := by
    have t : Cost b ((1+|x-u|) * v⁻¹ + (h/g/H) * H) :=
      (((Cost.const _).add hx.abs).mul_left hs).add (hr.mul_right hH)
    refine (t.mono (hb'.mono le_of_lt)).of_le ?_
    filter_upwards [hv,h₁,hg,hp,hu] with i hv h₁ hg hp hu
    have hu := hp.trans_le hu
    have hn := (div_pos (div_pos h₁ hg) hu).le
    rw [div_mul_cancel₀ _ hp.ne', div_eq_mul_inv _ v, hv.2,
      Real.norm_of_nonneg (mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) hn)]
    have he : h/g = |u| * (h/g/|u|) := (mul_div_cancel₀ _ hu.ne').symm
    conv_rhs => rhs; rw [he]
    rw [← add_mul, add_assoc]
    refine mul_le_mul_of_nonneg_right (by
      gcongr
      simpa only [sub_add_cancel] using abs_add_le (x-u) u) hn
  refine suppress hb hb' (hv.mono And.left) hs hw (fun k hk => ?_) ha hj
  exact (mom k hk).norm.congr (.of_forall (by intro; simp only [norm_mul, norm_pow, v]))

end

section
variable [Scale] [Fact Scale.Ok]

lemma band_flat {f : Hy Spec1} (hr : Ev (Rapid f))
    (hf : ∀ u : Hy ℝ, ∀ {a : Hy ℝ} {j : Hy ℕ}, Std YY a → Std YY j →
      Cost a (‖f u‖ * (1+|u|)^j))
    {a : Hy ℝ} (ha : Std YY a) : Band a f where
  rapid := hr
  bound u := by simpa only [pow_zero, mul_one] using (hf u ha (.const 0)).real
  tails u _ _ hj := (Fact.out : Scale.Ok).negl_iff.mpr fun _ hb => (hf u hb hj).real

lemma proj_bound [Band.Laws] {h : Hy ℝ} (hw : WaveOK h)
    {a : Hy ℝ} (ha : Std YY a) {f : Hy Spec1} (hf : Band (1+a) f) (q : Hy ℝ) :
    Cost a (proj h f q) := by
  simp only [proj_eq, Pi.smul_apply, smul_eq_mul]
  have hs : Cost (1+a) (syn (-h) f q) := .of_bound (hf.syn_bound (by ustd [ha]) _ _)
  have hh : ExactCost 1 h := .mk' hw.pos (by simpa only [Real.rpow_one] using hw.size)
  have hh' : Cost (-1) (h : ℂ)⁻¹ := by
    simpa only [Complex.ofReal_inv] using hh.inv.cost.ofReal
  simp only [mul_inv]
  exact (((Cost.const _).mul_left hh').mul hs).mono
    (.of_forall (by intro; rw [neg_add_cancel_left]))
end

/-! ## Aperture error -/

lemma norm_win (x : ℝ) : ‖win x‖ ≤ 1 := by
  rw [win, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma rapid_syn_compact {f : Spec1} {h : ℝ} (hh : h ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Rapid (syn h f) :=
  rapid_syn hh hf fun n =>
    Rapid.integrable (.compact (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top))
      (compact_iteratedDeriv hc n))

def tail (h H : ℝ) (f : Spec1) (u : ℝ) : ℂ :=
  (win (u/H) - 1) * syn h f u

lemma tail_rapid {f : Spec1} {h : ℝ} (hh : h ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (H : ℝ) :
    Rapid (tail h H f) := by
  have r := rapid_syn_compact hh hf hc
  refine r.mono ?_ 0 (C := 2) (by norm_num) fun u => ?_
  · exact Measurable.mul
      ((win_smooth.continuous.comp (continuous_id.div_const H)).measurable.sub_const 1)
      r.meas
  · rw [pow_zero, mul_one, tail, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans ?_) (norm_nonneg _)
    rw [norm_one, show (2 : ℝ) = 1+1 by norm_num]
    gcongr
    exact norm_win _

private lemma mu_lag (F : Frame) {g : ℝ} (hg : g ≠ 0) (hh : F.hIn ≠ 0)
    (i : Fin 4) (u : ℝ) :
    mu F g i * lag F.hIn g u = ↑(u / F.HIn i) := by
  have hg' := Complex.ofReal_ne_zero.mpr hg
  have hh' := Complex.ofReal_ne_zero.mpr hh
  rw [mu, lag, Complex.ofReal_div, ← mul_assoc, div_mul_div_comm]
  rw [div_mul_eq_mul_div (Complex.I * _), div_right_comm,
    mul_mul_mul_comm Complex.I, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul, mul_comm (F.hIn : ℂ), div_self (mul_ne_zero hg' hh'),
    div_mul_eq_mul_div, one_mul]

lemma moment_error (F : Frame) (hh : 0 < F.hIn) {g : ℝ} (hg : g ≠ 0)
    (i : Fin 4) (n : ℕ) {f : Spec1} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    mask F.hIn (F.HIn i) (moment n) f - mu F g i ^ n • D g n f =
    mu F g i ^ n • proj F.hIn (tail F.hIn (F.HIn i) (D g n f)) := by
  have inv : proj F.hIn (syn F.hIn (D g n f)) = D g n f :=
    proj_syn hh (D_smooth g n hf).continuous
      (Rapid.integrable (.compact (D_smooth g n hf).continuous (D_compact g n hc)))
      (rapid_syn_compact hh.ne' (D_smooth g n hf) (D_compact g n hc)).integrable
  conv_lhs => rhs; rw [← inv]
  rw [mask_apply, ← map_smul (proj _), ← map_smul (proj _), ← map_sub]
  refine congrArg (proj _) (funext fun u => ?_)
  rw [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    Pi.smul_apply, smul_eq_mul, tail, syn_D _ _ _ hf hc, sub_mul, one_mul]
  rw [mul_sub]
  refine congrArg (· - _) ?_
  rw [moment, ← mu_lag F hg hh.ne', mul_pow, mul_right_comm _ _ (win _), mul_assoc]
  rw [mul_assoc]

section
variable [Scale] [Fact Scale.Ok] [SpecTheory]
namespace Link

variable {z g : Hy ℝ} {F : Hy Frame} (h : Link z g F)
include h

lemma tail_band (i : Fin 4) {f : Hy Spec1} (hf : Tight z g f)
    {a : Hy ℝ} (ha : Std YY a) :
    Band a (tail F.hIn (F.HIn i) f) := by
  refine band_flat ?_ ?_ ha
  · filter_upwards [h.frame.waveIn.pos, hf.smooth, hf.compact] with _ hp hd hc
      using tail_rapid hp.ne' hd hc _
  intro u b j hb hj
  have hh := h.frame.aperIn i
  by_cases hu : Ev (F.HIn i ≤ |u|)
  · refine suppress_lag (by upar) (by upar) h.frame.waveIn.pos h.pitch.pos hh.pos
      (.of_real_one hh.upper) (h.ratio i) hu (.diff_of_eq (.of_forall rfl)) ?_ hb hj
    intro k hk
    have h₁ : Cost 0 (win (u / F.HIn i) - 1) :=
      Cost.sub ((Cost.const (1 : ℝ)).of_le (.of_forall (norm_win _))) (.const 1)
    have h₂ := ((hf.deriv hk).band h.width).syn_bound (.const _) F.hIn u
    refine (h₁.mul_right (.of_bound h₂)).congr ?_
    filter_upwards [hf.smooth, hf.compact] with _ hd hc
    rw [syn_D _ _ _ hd hc, tail, mul_left_comm]
  · refine .of_zero ?_
    filter_upwards [ev_not.mpr hu, hh.pos] with _ hu hp
    have e : |u / F.HIn i| ≤ 1 := by
      rw [abs_div, abs_of_pos hp, div_le_one hp]
      exact le_of_not_ge hu
    rw [tail, win_one e, sub_self, zero_mul, norm_zero, zero_mul]

end Link
end

/-! ## Through a single pulse -/

structure BandClose [Scale] (a : Hy ℝ) (f g : Hy Spec1) : Prop where
  left : Band 0 f
  right : Band 0 g
  gap : Band a (f-g)

section
variable [Scale]

namespace BandClose
variable {a : Hy ℝ} {f g f' g' : Hy Spec1}

lemma star (h : BandClose a f g) :
    BandClose a (star f) (star g) :=
  ⟨h.left.star, h.right.star, h.gap.star.congr (.of_forall (star_sub ..))⟩

variable [Band.Laws]

lemma mul (h : BandClose a f g) (h' : BandClose a f' g') :
    BandClose a (f*f') (g*g') := by
  constructor
  · simpa only [add_zero] using h.left.mul h'.left
  · simpa only [add_zero] using h.right.mul h'.right
  · have t₁ := h.gap.mul h'.right
    have t₂ := h.left.mul h'.gap
    simp only [zero_add, add_zero] at t₁ t₂
    exact (t₂.add t₁).congr (.of_forall (by
      intro; rw [mul_sub, sub_mul, sub_add_sub_cancel]))

lemma quad {f g : Hy (Fin 4 → Spec1)}
    (h : ∀ i : Fin 4, BandClose a (f i) (g i)) :
    BandClose a (fun q => quad fun i => f i q) (fun q => quad fun i => g i q) :=
  (((h 0).mul (h 1)).mul (h 2).star).mul (h 3).star

end BandClose

namespace Link

variable [Fact Scale.Ok] [SpecTheory]
variable {z g : Hy ℝ} {F : Hy Frame} (h : Link z g F)
include h

lemma slot_close (i : Fin 4) {f : Hy Spec1} (hf : Tight z g f)
    {n : Hy ℕ} (hn : Std YY n) {a : Hy ℝ} (ha : Std YY a) :
    BandClose a (mask F.hIn (F.HIn i) (moment n) f)
      (mu F g i ^ n • D g n f) := by
  have hm := (h.mu i).pow_zero_cost hn
  have r := ((hf.deriv hn).band h.width).smul₀ hm.bound_one
  have l := (hf.band h.width).mask_moment (.const _)
    h.frame.waveIn (h.frame.aperIn i) hn
  refine ⟨l, r, (l.sub r).price (fun q => Cost.bound ?_)⟩
  have t := proj_bound h.frame.waveIn ha (h.tail_band i (hf.deriv hn) (by ustd [ha])) q
  refine (hm.mul_left t).of_eq ?_
  filter_upwards [h.frame.waveIn.pos, h.pitch.pos, hf.smooth, hf.compact] with _ hh hg hd hc
  rw [moment_error F hh hg.ne' i n hd hc, Pi.smul_apply, smul_eq_mul]

lemma pulse_gap {f : Hy (Fin 4 → Spec1)} (hf : ∀ i : Fin 4, Tight z g (f i))
    {p : Hy Powers} (hp : Std YY p) {a : Hy ℝ} (ha : Std YY a) :
    Band a (F.pulse p f - ideal F g p f) := by
  have d := BandClose.quad (fun i => h.slot_close i (hf i) (hp.map (fun p => p.1 i)) ha)
  refine (h.frame.mul_X_pow ha (hp.map Prod.snd) d.gap).congr ?_
  filter_upwards [h.no_d, h.no_ξ] with _ hd hξ
  rw [mul_sub, Frame.pulse, hd, hξ]
  funext q
  rw [Pi.sub_apply, Pi.sub_apply, warp_apply]
  simp only [add_zero, Complex.ofReal_one, inv_one, mul_zero, zero_div, Micro.cis,
    Complex.ofReal_zero, Complex.exp_zero, div_one, one_mul, ideal, Pi.mul_apply,
    Pi.pow_apply, Pi.smul_apply, smul_eq_mul]

omit h in
lemma mask_cost {k : Hy ℕ} (hk : Std YY k) {a : Hy ℝ} {m : Hy Mask}
    (hm : Shell k a m) (v : Hy ℝ) : Cost a (m.1 v) :=
  (Cost.of_real (hm.weight hk v)).of_le (.of_forall (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (le_max_left ..))))

lemma term_gap {f : Hy (Fin 4 → Spec1)} (hf : ∀ i : Hy (Fin 4), Tight z g (f i))
    {p : Hy Powers} (hp : Std YY p) {k : Hy ℕ} (hk : Std YY k) (hk' : Ev (2 ≤ k))
    {m : Hy Mask} (hm : Shell k 0 m)
    {a : Hy ℝ} (ha : Std YY a) (u : Hy ℝ) :
    Cost a (syn F.h (F.term p m f) u - m.1 (u/F.H) * syn F.h (ideal F g p f) u) := by
  have b := h.frame.pulse (.const 0) hp fun i => (hf i).band h.width
  have t := (h.pulse_gap (fun i => hf i) hp ha).syn_bound ha F.h u
  refine ((mask_cost hk hm (u/F.H)).mul_left (.of_bound t)).of_eq ?_
  filter_upwards [b.rapid, h.frame.wave.pos, h.frame.aper.pos, hm.fit, hk']
    with _ hr hh hH hm hk'
  rw [Frame.term, hr.syn_mask hm hk' hh hH, map_sub, Pi.mul_apply, Pi.sub_apply, mul_sub]

/-- Synthesis at an output channel, up to arbitrary costs, using
the aggregated stroke table. -/
lemma play_recode
    {f : Hy (Fin 4 → Spec1)} (hf : ∀ i : Hy (Fin 4), Tight z g (f i))
    (hp : Ev (Plateau f))
    {d : Hy (Fin 4 → Chan → Key → ℂ)}
    (hd : ∀ (i : Hy (Fin 4)) (c : Hy Chan), Ev (c ∈ channels) →
      ∀ s : Hy Key, Ev (s ∈ box cpOrder) → Cost 0 (d i c s))
    {k : Hy ℕ} (hk : Std YY k) (hk' : Ev (2 ≤ k))
    {m : Hy Table} (hm : TableOK k 0 m) {c : Hy Chan} (hc : Ev (c ∈ channels))
    {a : Hy ℝ} (ha : Std YY a) (u : Hy ℝ) :
    Cost a (syn F.h (play F m
        (fun i c => decode cpOrder z g (d i c) (f i)) c) u -
      ∑ r ∈ keys cpOrder order,
        (tally cpOrder z g F (m c) (fun j i => d i (j i)) r).1 (u/F.H) *
          syn F.h (mon z g r (f 0)) u) := by
  have eq : Ev
      ((∑ r ∈ keys cpOrder order,
        (tally cpOrder z g F (m c) (fun j i => d i (j i)) r).1 (u/F.H) *
          syn F.h (mon z g r (f 0)) u) =
        ∑ j ∈ inputs, ∑ p ∈ powers order, (m c j p).1 (u/F.H) *
          syn F.h (ideal F g p (fun i => decode cpOrder z g (d i (j i)) (f i))) u) := by
    have hfs : Ev (∀ i, ContDiff ℝ ∞ (f i)) :=
      ev_forall.mpr fun i => (hf i).smooth
    filter_upwards [hfs, hp, h.width.pos] with _ hfs hp hz
    rw [tally_syn cpOrder hz.ne' g F _ _ hfs hp u]
  refine Cost.of_eq ?_ (eq.mono fun e => congrArg (_ - ·) e)
  simp only [play, map_sum, Finset.sum_apply]
  refine Cost.sum_diff std_inputs fun j hj => Cost.sum_diff std_powers fun p hp' => ?_
  refine h.term_gap (fun i => ?_) (std_power hp') hk hk' (hm _ hc _ hj _ hp') ha u
  exact (hf i).decode h.width.pos h.diff (hd i _ (hj.mono fun e => (mem_inputs _).mp e i))

end Link
end

/-! ## To temporal waveforms -/

open Micro (cis)

lemma demod_sub (h z g : ℝ) (r : Key) {T T' : Spec1}
    (ht : ContDiff ℝ ∞ T) (ht' : ContDiff ℝ ∞ T') (u : ℝ) :
    demod h z g r (T-T') u = demod h z g r T u - demod h z g r T' u := by
  let a (S : Spec1) (x : ℝ) := lag h g x ^ r.2 * (cis (-(x/h)) * S x)
  have cd {S : Spec1} (hs : ContDiff ℝ ∞ S) : ContDiffAt ℝ r.1 (a S) u :=
    ((((lag_smooth h g).pow r.2).mul
      ((Micro.contDiff_cis.comp (contDiff_id.div_const h).neg).mul hs)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have eq : a (T-T') = a T - a T' := by
    funext x
    simp only [a, Pi.sub_apply, mul_sub]
  unfold demod D
  change _ * (_ * iteratedDeriv _ (a (T-T')) u) = _
  rw [eq, iteratedDeriv_sub (cd ht) (cd ht'), mul_sub, mul_sub]

section
variable [Scale]

/-- Flat through all derivatives. -/
structure Quiet (T : Hy Spec1) (u : Hy ℝ) : Prop where
  smooth : Ev (ContDiff ℝ ∞ T)
  jet {k : Hy ℕ} {a : Hy ℝ} : Std YY k → Std YY a → Cost a (iteratedDeriv k T u)

namespace Quiet
variable [Fact Scale.Ok] {u : Hy ℝ} {T : Hy Spec1}

lemma mul_left {f : Hy Spec1} (hq : Quiet T u) (hf : Ev (ContDiff ℝ ∞ f))
    (scale : ∀ i : Hy ℕ, Std YY i →
      ∃ b : Hy ℝ, Std YY b ∧ Cost b (iteratedDeriv i f u)) :
    Quiet (fun u => f u * T u) u := by
  refine ⟨(ev_and.mpr ⟨hf, hq.smooth⟩).mono (fun h => h.1.mul h.2), ?_⟩
  intro k a hk ha
  have eq : Ev (iteratedDeriv k (fun u => f u * T u) u =
      ∑ i ∈ Finset.range (k+1), (k.choose i : ℂ) *
        iteratedDeriv i f u * iteratedDeriv (k-i) T u) := by
    filter_upwards [hf, hq.smooth] with _ hf ht
    exact iteratedDeriv_mul
      (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      (ht.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hs : Std YY (Finset.range (k+1)) := by ustd [hk]
  refine Cost.of_eq (Cost.sum hs fun i hi => ?_) eq
  have hi := fin_std hs hi
  obtain ⟨b, hb, t⟩ := scale i hi
  refine (((Cost.std ?_).mul_left t).mul
    (hq.jet (a := a-b) (by ustd [hk,hi]) (by ustd [ha,hb]))).mono ?_
  · ustd [hk,hi]
  · exact .of_forall (by intro; rw [add_sub_cancel])

omit [Fact Scale.Ok] in
private lemma cis_cost (x : Hy ℝ) : Cost 0 (cis x) :=
  (Cost.const (1 : ℂ)).of_norm_eq (.of_forall (by intro; rw [Micro.norm_cis, norm_one]))

lemma phase (hq : Quiet T u) {h : Hy ℝ} (hh : ExactCost 1 h) :
    Quiet (fun u => cis (-(u/h)) * T u) u := by
  refine hq.mul_left (.of_forall
    (Micro.contDiff_cis.comp (contDiff_id.div_const h).neg)) fun i hi => ?_
  refine ⟨-1*i, by ustd [hi], ?_⟩
  have t : Cost (-1) (((-(1/h) : ℝ) : ℂ) * Complex.I) := by
    simp only [one_div]
    exact hh.inv.cost.neg.ofReal.mul_right (.const _)
  refine ((cis_cost (-(u/h))).mul_left (t.pow hi)).of_eq (.of_forall ?_)
  intro
  simpa only [D, one_mul, one_pow, Pi.neg_apply] using
    D_cis (fun x => ((hasDerivAt_id' x).div_const h).neg) 1 i u

lemma mul_lag (hq : Quiet T u) (hu : Cost 0 u)
    {h g : Hy ℝ} (hh : ExactCost 1 h) (hg : Cost 0 g)
    {m : Hy ℕ} (hm : Std YY m) :
    Quiet (fun u => lag h g u ^ m * T u) u := by
  refine hq.mul_left (.of_forall ((lag_smooth _ _).pow _)) fun i hi => ?_
  have d := ((Cost.const (-Complex.I)).mul_right hg.ofReal).div_ofReal hh
  have t : Cost (0-1) (lag h g u) := d.mul_right hu.ofReal
  refine ⟨(0-1)*i + (0-1)*((m-i : ℕ) : ℝ), by ustd [hm,hi], ?_⟩
  have r : Cost 0 (id (m.descFactorial i : ℂ)) := .std (by ustd [hm,hi])
  have l : Std YY (m-i) := by ustd [hm,hi]
  refine (((d.pow hi).mul_right r).mul (t.pow l)).of_eq (.of_forall ?_)
  intro
  have hd (x) : HasDerivAt (lag h g) (-Complex.I * g / h) x := by
    have e := (hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I * g / h)
    rw [Complex.ofReal_one, mul_one] at e
    exact e
  simpa only [D, one_pow, one_mul, id] using D_affine_pow 1 i hd m u

lemma demod (hq : Quiet T u) (hu : Cost 0 u)
    {h z g : Hy ℝ} (hh : ExactCost 1 h) (hz : ExactCost β z) (hg : Cost 0 g)
    {r : Hy Key} (hr : Std YY r) {a : Hy ℝ} (ha : Std YY a) :
    Cost a (demod h z g r T u) := by
  have d : Cost 0 (step h z) :=
    (((Cost.const _).mul_left hh.cost.ofReal).div_ofReal hz).mono (by upar)
  have q := (hq.phase hh).mul_lag hu hh hg (hr.map Prod.snd)
  exact (cis_cost _).mul_left
    ((d.pow_zero_cost (hr.map Prod.fst)).mul_left (q.jet (hr.map Prod.fst) ha))

omit [Fact Scale.Ok] in
lemma syn [Band.Laws] {h : Hy ℝ} (hw : WaveOK h) {f : Hy Spec1}
    (hf : ∀ a : Hy ℝ, Std YY a → Band a f) (u : Hy ℝ) : Quiet (syn h f) u := by
  refine ⟨(hf _ (.const 0)).rapid.mono (fun hr => hr.syn_smooth _), ?_⟩
  intro k a hk ha
  have b : Std YY (a+k) := by ustd [ha,hk]
  simpa only [add_sub_cancel_right] using Cost.of_bound ((hf _ b).syn_deriv b hw hk u)

end Quiet

namespace Link

variable [Fact Scale.Ok] [SpecTheory]
variable {z g : Hy ℝ} {F : Hy Frame} (h : Link z g F)
include h

omit [SpecTheory] in
lemma demod_gap {u : Hy ℝ} (hu : Cost 0 u)
    {f : Hy Spec1} (hf : Tight z g f) {r : Hy Key} (hr : Std YY r)
    {T : Hy Spec1} (hq : Quiet (syn F.h f - T) u)
    {a : Hy ℝ} (ha : Std YY a) :
    Cost a (syn F.h (mon z g r f) u - demod F.h z g r T u) := by
  have hw : ExactCost 1 F.h := .mk' h.frame.wave.pos (by
    simpa only [Real.rpow_one] using h.frame.wave.size)
  refine (hq.demod hu hw h.width (h.pitch.cost.mono (by upar)) hr ha).of_eq ?_
  filter_upwards [hw.pos, hf.smooth, hf.compact, hq.smooth]
    with _ hp hd hc hq
  have s := (Rapid.compact hd.continuous hc).syn_smooth F.h
  have t : ContDiff ℝ ∞ T := by simpa only [Pi.sub_apply, sub_sub_cancel] using s.sub hq
  rw [syn_mon hp.ne' z g r hd hc, demod_sub _ _ _ _ s t]

/-- Back to a temporal waveform `T`, such as a superposition of
the `row`s in the recoding file. -/
lemma play_wave
    {f : Hy (Fin 4 → Spec1)} (hf : ∀ i : Hy (Fin 4), Tight z g (f i))
    (hp : Ev (Plateau f))
    {d : Hy (Fin 4 → Chan → Key → ℂ)}
    (hd : ∀ (i : Hy (Fin 4)) (c : Hy Chan), Ev (c ∈ channels) →
      ∀ s : Hy Key, Ev (s ∈ box cpOrder) → Cost 0 (d i c s))
    {k : Hy ℕ} (hk : Std YY k) (hk' : Ev (2 ≤ k))
    {m : Hy Table} (hm : TableOK k 0 m) {c : Hy Chan} (hc : Ev (c ∈ channels))
    {a : Hy ℝ} (ha : Std YY a) {u : Hy ℝ} (hu : Cost 0 u)
    {T : Hy Spec1} (hq : Quiet (syn F.h (f 0) - T) u) :
    Cost a (syn F.h (play F m
        (fun i c => decode cpOrder z g (d i c) (f i)) c) u -
      ∑ r ∈ keys cpOrder order,
        (tally cpOrder z g F (m c) (fun j i => d i (j i)) r).1 (u/F.H) *
          demod F.h z g r T u) := by
  refine (h.play_recode hf hp hd hk hk' hm hc ha u).tri ?_
  refine Cost.sum_diff (keysStd.mono (by decide)) fun r hr => ?_
  have hr := fin_std keysStd hr
  simp only [← mul_sub]
  refine (mask_cost hk (h.toRatios.shell (hm c hc) ?_ hr) _).mul_left
    (h.demod_gap hu (hf 0) (hr.mono (by decide)) hq ha)
  exact fun j hj i => hd i _ (hj.mono fun e => (mem_inputs _).mp e i)

end Link
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Stroke

module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.QA
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

open Set Filter Metric
open scoped Topology Asymptotics

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Watson

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {p : ℂ → B} {m : ℕ} {α β b r s R C : ℝ}

local notation "tip" => 𝓝[>] (0 : ℝ)

/-! ## Reformulations -/

@[expose] public section

/-- Exponential error at order m. -/
noncomputable def decay (m : ℕ) (b r : ℝ) : ℝ := Real.exp (-b / r^m)

namespace decay

lemma pos : 0 < decay m b r := Real.exp_pos _

lemma anti (hr : 0 < r) (h : b ≤ β) : decay m β r ≤ decay m b r :=
  Real.exp_monotone (div_le_div_of_nonneg_right (neg_le_neg h) (pow_nonneg hr.le m))

lemma mono (hb : 0 < b) (hs : 0 < s) (hsr : s ≤ r) : decay m b s ≤ decay m b r := by
  unfold decay
  rw [neg_div, neg_div]
  exact Real.exp_monotone (neg_le_neg (div_le_div_of_nonneg_left hb.le (pow_pos hs _)
    (pow_le_pow_left₀ hs.le hsr _)))

lemma le_one (hb : 0 < b) (hr : 0 < r) : decay m b r ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (pow_pos hr _).le)

end decay

lemma tip_pos : ∀ᶠ r in tip, 0 < r := self_mem_nhdsWithin

lemma tip_lim : Tendsto (fun r => r) tip (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds

lemma tip_mul (hb : 0 < b) : Tendsto (fun r => b * r) tip tip :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using tip_lim.const_mul b,
    tip_pos.mono fun _ => mul_pos hb⟩

lemma tip_pow (hm : 0 < m) : Tendsto (fun r => r^m) tip tip :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_pow hm.ne'] using tip_lim.pow m,
    tip_pos.mono fun _ hr => pow_pos hr _⟩

lemma decay.tendsto (hm : 0 < m) (hb : 0 < b) : Tendsto (decay m b) tip (𝓝 0) := by
  unfold decay
  simp only [neg_mul, div_eq_mul_inv]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_inv_nhdsGT_zero.comp (tip_pow hm)).const_mul_atTop hb))

lemma decay.absorb (hm : 0 < m) (h : b < β) (C : ℝ) :
    ∀ᶠ r in tip, C * decay m β r ≤ decay m b r := by
  have ht := (tendsto hm (sub_pos.mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with r hr
  have e : decay m β r = decay m (β - b) r * decay m b r := by
    rw [decay, decay, decay, ← Real.exp_add, ← add_div, ← neg_add, sub_add_cancel]
  rw [e, ← mul_assoc]
  exact mul_le_of_le_one_left pos.le hr

/-- Aperture condition. -/
structure Wide (m : ℕ) (α : ℝ) : Prop where
  two : 2 ≤ m
  lower : Real.pi / (2 * m) < α
  upper : α < Real.pi

lemma Wide.pos (h : Wide m α) : 0 < α :=
  lt_of_le_of_lt (by positivity) h.lower

lemma Wide.mpos (h : Wide m α) : 0 < m := lt_of_lt_of_le (by decide) h.two

/-- Holomorphy off the sector tip. -/
def Sectorial (α : ℝ) (p : ℂ → B) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), |z.arg| < α → AnalyticAt ℂ p z

/-- Single-scale disk estimate on disk radius R with sector error ε. -/
structure Est (α : ℝ) (p f : ℂ → B) (R C ε : ℝ) : Prop where
  hol : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ f z
  bound : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ C
  close : ∀ z, ‖z‖ ≤ R → |z.arg| < α → dist (p z) (f z) ≤ ε

lemma Est.weaken {f : ℂ → B} {D ε ε' : ℝ} (h : Est α p f R C ε)
    (ha : β ≤ α) (hr : r ≤ R) (hc : C ≤ D) (he : ε ≤ ε') :
    Est β p f r D ε' :=
  ⟨fun z hz => h.hol z (hz.trans hr),
    fun z hz => (h.bound z (hz.trans hr)).trans hc,
    fun z hz hu => (h.close z (hz.trans hr) (hu.trans_le ha)).trans he⟩

lemma path_of_est {c : ℝ} (hw : Wide m α) (hs : Sectorial α p)
    (hc : 0 < c) (hb : 0 < b)
    (h : ∀ᶠ r in tip, ∃ f, Est α p f (c * r) C (decay m b r)) :
    Path m p := by
  classical
  let P (r : ℝ) (f : ℂ → B) := Est α p f (c * r) C (decay m b r)
  choose! f hf using (fun r (hr : ∃ f, P r f) => hr)
  refine ⟨f, hw.two, α, hw.lower, hw.upper, hs, c, hc, b, hb, C, ?_⟩
  filter_upwards [h] with r hr z hz
  have e := hf r hr
  exact ⟨e.hol z hz, e.bound z hz, fun ha => by rw [← dist_eq_norm]; exact e.close z hz ha⟩

private lemma raw (hp : Path m p) :
    ∃ α, Wide m α ∧ Sectorial α p ∧ ∀ A : ℝ, 0 < A →
      ∃ b > 0, ∃ C ≥ 2, ∃ f : ℝ → ℂ → B,
        ∀ᶠ r in tip, Est α p (f r) (A * r) C (decay m b r) := by
  obtain ⟨f, hm, α, h₁, h₂, hs, c, hc, b, hb, C, hf⟩ := hp
  refine ⟨α, ⟨hm, h₁, h₂⟩, hs, fun A hA => ?_⟩
  let a := A / c
  have ha := div_pos hA hc
  refine ⟨b / a^m, div_pos hb (pow_pos ha _), max C 2, le_max_right ..,
    fun r => f (a*r), ?_⟩
  filter_upwards [(tip_mul ha).eventually hf] with r hr
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at hr
  exact ⟨fun z hz => (hr z hz).1, fun z hz => (hr z hz).2.1.trans (le_max_left ..),
    fun z hz ha => by
      rw [dist_eq_norm, decay, ← neg_div, div_div, ← mul_pow]
      exact (hr z hz).2.2 ha⟩

end

/-! ## Overlap and continuity -/

section Barrier

lemma barrier {K : Set ℂ} (hc : IsClosed K) (hb : Bornology.IsBounded K)
    (hd : ∀ z ∈ K, DifferentiableAt ℂ p z)
    (φ : ℂ → ℂ) (hdφ : ∀ z ∈ K, DifferentiableAt ℂ φ z)
    (T : ℝ)
    (bd : ∀ z ∈ K, K ∉ 𝓝 z → ‖p z‖ ≤ C * Real.exp (- (T * (φ z).re))) :
    ∀ z ∈ K, ‖p z‖ ≤ C * Real.exp (- (T * (φ z).re)) := by
  let f : ℂ → B := fun z => Complex.exp (T * φ z) • p z
  have iff z : ‖f z‖ ≤ C ↔ ‖p z‖ ≤ C * Real.exp (- (T * (φ z).re)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    dsimp only [f]
    rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hf : DifferentiableOn ℂ f K := fun z hz =>
    (((hdφ z hz).const_mul _).cexp.smul (hd z hz)).differentiableWithinAt
  intro z hz
  refine (iff z).mp (Complex.norm_le_of_forall_mem_frontier_norm_le hb
    ⟨hf, hc.closure_eq.symm ▸ hf.continuousOn⟩ ?_ (subset_closure hz))
  exact fun w hw => (iff w).mpr (bd _ (hc.frontier_subset hw)
    (fun h => hw.2 (mem_interior_iff_mem_nhds.mpr h)))

lemma ring_bound (p : ℂ → B) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hc : 0 ≤ C)
    (hd : ∀ z, ‖z‖ ≤ 6 → DifferentiableAt ℂ p z)
    (hb : ∀ z, ‖z‖ ≤ 6 → ‖p z‖ ≤ C)
    (hi : ∀ z, ‖z‖ = δ → ‖p z‖ ≤ C * Real.exp (-t))
    (u : ℂ) (hu : δ ≤ ‖u‖) (hu' : ‖u‖ ≤ 3) :
    ‖p u‖ ≤ C * Real.exp (- (δ / 6 * t)) := by
  let K : Set ℂ := {z | ‖z‖ ∈ Icc δ 6}
  have huK : u ∈ K := ⟨hu, hu'.trans (by norm_num)⟩
  have c : IsClosed K := isClosed_Icc.preimage continuous_norm
  have b : Bornology.IsBounded K :=
    isBounded_iff_forall_norm_le.mpr ⟨6, fun _ h => h.2⟩
  have ne z (hz : z ∈ K) := norm_pos_iff.mp (hδ.trans_le hz.1)
  let φ : ℂ → ℂ := fun z => (2*u)/z - 1
  have e : (φ u).re = 1 := by
    dsimp only [φ]
    rw [mul_div_cancel_right₀ _ (ne _ huK), Complex.sub_re]
    norm_num
  rw [← mul_one (δ / 6 * t), ← e]
  refine barrier c b (fun z hz => hd z hz.2) φ (fun z hz => ?_) _ ?_ _ huK
  · exact ((differentiableAt_const _).div differentiableAt_id (ne _ hz)).sub_const _
  intro z hz hn
  have hr : (φ z).re ≤ 6 / ‖z‖ - 1 := by
    dsimp only [φ]
    rw [Complex.sub_re, Complex.one_re]
    refine sub_le_sub_right ((Complex.re_le_norm _).trans ?_) _
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hu' (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num))
      (norm_nonneg _)
  rcases hz.2.eq_or_lt with he | hlt
  · rw [he, div_self (by norm_num : (6 : ℝ) ≠ 0), sub_self] at hr
    refine (hb _ hz.2).trans (le_mul_of_one_le_right hc (Real.one_le_exp ?_))
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr)
  rcases hz.1.eq_or_lt with he | hgt
  · rw [← he] at hr
    refine (hi _ he.symm).trans (mul_le_mul_of_nonneg_left
      (Real.exp_monotone (neg_le_neg ?_)) hc)
    rw [mul_right_comm]
    refine mul_le_of_le_one_left ht.le ?_
    exact (mul_le_mul_of_nonneg_left (hr.trans (sub_le_self _ zero_le_one))
      (by positivity)).trans (by rw [div_mul_div_cancel₀ (by norm_num), div_self hδ.ne'])
  · exact (hn (continuous_norm.continuousAt (Icc_mem_nhds hgt hlt))).elim

-- Propagate exponential smallness from a sector to a smaller full disk.
lemma bridge (ha : 0 < α) :
    ∃ θ ∈ Ioc (0 : ℝ) 1, ∀ (p : ℂ → B) (s t C : ℝ), 0 < s → 0 < t → 0 ≤ C →
      (∀ z, ‖z‖ ≤ 8*s → DifferentiableAt ℂ p z) →
      (∀ z, ‖z‖ ≤ 8*s → ‖p z‖ ≤ C) →
      (∀ z, ‖z‖ ≤ 8*s → |z.arg| < α → ‖p z‖ ≤ C * Real.exp (-t)) →
      ∀ z, ‖z‖ ≤ s → ‖p z‖ ≤ C * Real.exp (- (θ * t)) := by
  have c : ContinuousAt Complex.arg 2 := Complex.continuousAt_arg (Or.inl (by norm_num))
  have e : (2 : ℂ).arg = 0 := by
    simpa only [Complex.ofReal_ofNat] using Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨d, hd, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.abs (gt_mem_nhds (by rwa [e, abs_zero] : |(2 : ℂ).arg| < α)))
  let δ := min 1 d
  have hδ : 0 < δ := lt_min zero_lt_one hd
  have le : δ ≤ 1 := min_le_left _ _
  refine ⟨δ / 6, ⟨by positivity, (div_le_self hδ.le (by norm_num)).trans le⟩, ?_⟩
  intro p s t C hs ht hc hd hb hi z hz
  have he : ‖(s : ℂ)‖ = s := Complex.norm_of_nonneg hs.le
  have hz' : ‖z / s‖ ≤ 1 := by rwa [norm_div, he, div_le_one hs]
  let l (w : ℂ) := (s : ℂ) * (2 - w)
  have hl w (hw : ‖w‖ ≤ 6) : ‖l w‖ ≤ 8*s := by
    dsimp only [l]
    rw [norm_mul, he, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans ?_) hs.le
    exact (add_le_add_right hw _).trans (by norm_num)
  have eq : l (2 - z / s) = z := by
    dsimp only [l]
    rw [sub_sub_cancel, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  rw [← eq]
  refine ring_bound (p ∘ l) hδ ht hc (fun w hw => (hd _ (hl w hw)).comp _ ?_)
    (fun w hw => hb _ (hl w hw)) ?_ _ ?_ ?_
  · exact (differentiableAt_id.const_sub _).const_mul _
  · intro w hw
    refine hi _ (hl _ ((hw.le.trans le).trans (by norm_num))) ?_
    dsimp only [l]
    rw [Complex.arg_real_mul _ hs]
    apply hsub
    rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, hw]
    exact min_le_right ..
  · refine le.trans (le_trans ?_ (norm_sub_norm_le ..))
    exact (le_trans (by norm_num) (sub_le_sub_left hz' _))
  · exact (norm_sub_le ..).trans ((add_le_add_right hz' _).trans (by norm_num))

end Barrier

@[expose] public section

/-- Work with scale-normalized estimates up to R, with disk overlap. -/
structure Good (m : ℕ) (α b R C : ℝ) (p : ℂ → B) (f : ℝ → ℂ → B) : Prop where
  wide : Wide m α
  br : 0 < b
  pos : 0 < R
  two : 2 ≤ C
  sectorial : Sectorial α p
  disk : ∀ ⦃r⦄, r ∈ Ioc 0 R → Est α p (f r) r C (decay m b r)
  overlap : ∀ ⦃r⦄, r ∈ Ioc 0 R → ∀ ⦃s⦄, s ∈ Ioc 0 r →
    ∀ z, ‖z‖ ≤ s → dist (f s z) (f r z) ≤ decay m b r

variable {f : ℝ → ℂ → B}

lemma Good.ev (h : Good m α b R C p f) : ∀ᶠ r in tip, r ∈ Ioc 0 R := Ioc_mem_nhdsGT h.pos

lemma Good.path (h : Good m α b R C p f) : Path m p := by
  refine path_of_est h.wide h.sectorial zero_lt_one h.br (C := C) ?_
  filter_upwards [h.ev] with r hr
  rw [one_mul]
  exact ⟨_, h.disk hr⟩

lemma Path.good (hp : Path m p) : ∃ α b R C f, Good m α b R C p f := by
  obtain ⟨α, hw, hs, raw⟩ := raw hp
  obtain ⟨b, hb, C, hc, f, hf⟩ := raw 8 (by norm_num)
  obtain ⟨θ, ⟨hθ, hle⟩, hg⟩ := bridge (B := B) hw.pos
  have hc0 : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans hc
  obtain ⟨d, hd, hlt⟩ := exists_between (mul_pos hθ hb)
  obtain ⟨R, hR, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hf.and (decay.absorb hw.mpos hlt (C + C)))
  refine ⟨α, d, R, C, f, hw, hd, hR, hc, hs, ?_, ?_⟩
  · intro r hr
    exact (h hr).1.weaken le_rfl (le_mul_of_one_le_left hr.1.le (by norm_num)) le_rfl
      (decay.anti hr.1 (hlt.le.trans (mul_le_of_le_one_left hb.le hle)))
  · intro r hr s hs z hz
    obtain ⟨er, abs⟩ := h hr
    have es := (h (show s ∈ Ioc 0 R from ⟨hs.1, hs.2.trans hr.2⟩)).1
    have le := mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0 : ℝ) ≤ 8)
    rw [dist_eq_norm]
    refine le_trans ?_ abs
    rw [decay, neg_div, mul_div_assoc]
    refine hg (fun z => f s z - f r z) _ _ _ hs.1 (div_pos hb (pow_pos hr.1 _))
      (add_nonneg hc0 hc0) ?_ ?_ ?_ _ hz
    · exact fun w hw => ((es.hol w hw).sub (er.hol w (hw.trans le))).differentiableAt
    · exact fun w hw => (norm_sub_le ..).trans
        (add_le_add (es.bound w hw) (er.bound w (hw.trans le)))
    · intro w hw ha
      rw [← dist_eq_norm, add_mul, ← neg_div]
      have hm : decay m b r ≤ C * decay m b r :=
        le_mul_of_one_le_left decay.pos.le (one_le_two.trans hc)
      refine (dist_triangle _ (p w) _).trans (add_le_add ?_
        ((er.close w (hw.trans le) ha).trans hm))
      rw [dist_comm]
      exact (es.close w hw ha).trans ((decay.mono hb hs.1 hs.2).trans hm)

lemma Wide.arg_zero (h : Wide m α) : |(0 : ℂ).arg| < α := by
  rw [Complex.arg_zero, abs_zero]
  exact h.pos

lemma Wide.arg_real (h : Wide m α) (hr : 0 ≤ r) : |(r : ℂ).arg| < α := by
  rw [Complex.arg_ofReal_of_nonneg hr, abs_zero]
  exact h.pos

lemma Good.small (h : Good m α b R C p f) {U : Set B} (hU : U ∈ 𝓝 (p 0)) :
    (∀ᶠ z in 𝓝 (0 : ℂ), |z.arg| < α → p z ∈ U) ∧
    (∀ᶠ r in tip, ∀ z, ‖z‖ ≤ r → f r z ∈ U) := by
  obtain ⟨ε, he, hU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r, hr, hr'⟩ := (h.ev.and ((decay.tendsto h.wide.mpos h.br).eventually
    (gt_mem_nhds (half_pos he)))).exists
  have h0 : ‖(0 : ℂ)‖ ≤ r := (norm_zero.trans_le hr.1.le)
  have hm := (h.disk hr).close _ h0 h.wide.arg_zero
  rw [dist_comm] at hm
  have hc := ((h.disk hr).hol _ h0).continuousAt
  obtain ⟨δ, hd, hh⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc (isOpen_ball.mem_nhds (mem_ball.mpr (hm.trans_lt hr'))))
  have sub z (hz : ‖z‖ ≤ δ) y (hy : dist y (f r z) ≤ decay m b r) : y ∈ U :=
    hU (ball_half_subset _ (hh (mem_closedBall_zero_iff.mpr hz)) (mem_ball.mpr (hy.trans_lt hr')))
  constructor
  · filter_upwards [closedBall_mem_nhds _ (lt_min hd hr.1)] with z hz ha
    obtain ⟨hd, hr'⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hz)
    exact sub z hd _ ((h.disk hr).close _ hr' ha)
  · filter_upwards [Ioc_mem_nhdsGT (lt_min hd hr.1)] with s hs z hz
    obtain ⟨hd, hr'⟩ := le_min_iff.mp hs.2
    exact sub z (hz.trans hd) _ (h.overlap hr ⟨hs.1, hr'⟩ _ hz)

lemma real_lim : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto 0

lemma Path.tendsto (hp : Path m p) : Tendsto (fun x : ℝ => p x) (𝓝[≥] 0) (𝓝 (p 0)) := by
  obtain ⟨_, _, _, _, _, h⟩ := hp.good
  intro U hU
  change ∀ᶠ x : ℝ in 𝓝[≥] 0, p x ∈ U
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (real_lim.eventually (h.small hU).1)]
    with x hx hm using hm (h.wide.arg_real hx)

lemma Path.analytic (hp : Path m p) :
    ∀ᶠ x : ℝ in tip, AnalyticAt ℂ p (x : ℂ) := by
  obtain ⟨_, _, _, _, _, h⟩ := hp.good
  have ht : Tendsto Complex.ofReal tip (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨real_lim.mono_left nhdsWithin_le_nhds, tip_pos.mono fun _ hx =>
      Complex.ofReal_ne_zero.mpr hx.ne'⟩
  filter_upwards [tip_pos, ht.eventually h.sectorial] with x hx ha using ha (h.wide.arg_real hx.le)

end

/-! ## Division -/

section divide

lemma decay.reserve (hm : 0 < m) (hr : r ∈ Ioc 0 R) :
    R * decay m (b + R^m) r ≤ r * decay m b r := by
  have he : decay m b r = Real.exp ((R/r)^m) * decay m (b + R^m) r := by
    rw [decay, decay, ← Real.exp_add, div_pow, ← add_div, neg_add_rev,
      ← add_assoc, add_neg_cancel, zero_add]
  rw [he, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ pos.le
  rw [mul_comm, ← div_le_iff₀ hr.1]
  exact le_trans (le_self_pow₀ ((one_le_div hr.1).mpr hr.2) hm.ne')
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

lemma half_le_half {x y : ℝ} (h : x ≤ y) : x/2 ≤ y/2 := by gcongr

lemma decay.half (hm : 0 < m) (hr : 0 < r) (h : r^m ≤ b) :
    decay m b (r/2) ≤ decay m b r / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 2 ≤ Real.exp 1 from le_trans (by norm_num) (Real.add_one_le_exp _)) pos.le) ?_
  rw [decay, decay, ← Real.exp_add, Real.exp_le_exp, div_pow, div_div_eq_mul_div,
    div_add_one (pow_pos hr m).ne', div_le_div_iff_of_pos_right (pow_pos hr m)]
  have hb := (pow_pos hr m).le.trans h
  refine (add_le_add (mul_le_mul_of_nonpos_left (le_self_pow₀ one_le_two hm.ne')
    (neg_nonpos.mpr hb)) h).trans ?_
  rw [mul_two, add_assoc, neg_add_cancel, add_zero]

omit [NormedSpace ℂ B] in
lemma telescope (hm : 0 < m) (hR : R^m ≤ b) (g : ℝ → ℂ → B)
    (adj : ∀ r ∈ Ioc 0 R, ∀ s ∈ Ioc 0 r, r/2 ≤ s →
      ∀ z, ‖z‖ ≤ s → dist (g s z) (g r z) ≤ decay m b r / 2 / 2)
    {r s : ℝ} (hr : r ∈ Ioc 0 R) (hs : s ∈ Ioc 0 r) (z : ℂ) (hz : ‖z‖ ≤ s) :
    dist (g s z) (g r z) ≤ decay m b r / 2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r/s) one_lt_two
  rw [div_lt_iff₀ hs.1] at hn
  induction n generalizing r with
  | zero => rw [pow_zero, one_mul] at hn; exact (not_lt_of_ge hs.2 hn).elim
  | succ n ih =>
    rcases le_total (r/2) s with h | h
    · exact (adj _ hr _ hs h _ hz).trans
        (half_le_self (half_pos decay.pos).le)
    have mem : r/2 ∈ Ioc 0 r := ⟨half_pos hr.1, half_le_self hr.1.le⟩
    have h₁ := ih (r := r/2) ⟨mem.1, mem.2.trans hr.2⟩ ⟨hs.1, h⟩ (by
      rwa [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_right_comm, ← pow_succ])
    have h₂ := adj _ hr _ mem le_rfl _ (hz.trans h)
    have half := decay.half hm hr.1
      ((pow_le_pow_left₀ hr.1.le hr.2 _).trans hR)
    exact (dist_triangle _ (g (r/2) z) _).trans
      ((add_le_add (h₁.trans (by gcongr)) h₂).trans (add_halves _).le)

omit [NormedSpace ℂ B] in
lemma find_tip [CompleteSpace B] (w : ℝ → ℝ) (g : ℝ → B)
    (hr : 0 < R) (hw : Tendsto w tip (𝓝 0))
    (h : ∀ r ∈ Ioc 0 R, ∀ s ∈ Ioc 0 r, dist (g s) (g r) ≤ w r) :
    ∃ x, ∀ r ∈ Ioc 0 R, dist x (g r) ≤ w r := by
  have c : Cauchy (map g tip) := by
    refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε he => ?_⟩
    obtain ⟨r, hwr, hr⟩ := ((hw.eventually (gt_mem_nhds (half_pos he))).and
      (show ∀ᶠ r in tip, r ∈ Ioc 0 R from Ioc_mem_nhdsGT hr)).exists
    refine ⟨ball (g r) (ε/2), ?_, fun x hx y hy => ?_⟩
    · exact mem_map.mpr (mem_of_superset (Ioc_mem_nhdsGT hr.1)
        (fun s hs => mem_ball.mpr ((h r hr s hs).trans_lt hwr)))
    · rw [mem_ball, dist_comm] at hy
      exact (dist_triangle _ (g r) _).trans_lt
        ((add_lt_add (mem_ball.mp hx) hy).trans_le (add_halves _).le)
  obtain ⟨x, hx⟩ := cauchy_iff_exists_le_nhds.mp c
  refine ⟨x, fun r hr => le_of_tendsto
    ((show Tendsto g tip (𝓝 x) from hx).dist tendsto_const_nhds) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr.1] with s hs using h _ hr _ hs

-- Scaled dslope. For the path p we choose the value at 0 separately.
def Step (R : ℝ) (p q : ℂ → B) : Prop :=
  ∀ z, z • q z = ((R/16 : ℝ) : ℂ) • (p z - p 0)

variable {q : ℂ → B}

-- Estimate at scale r away from 0; pass to the disk via maximum modulus.
lemma Step.bound (h : Step R p q) (hr : r ∈ Ioc 0 R)
    {M Y : ℝ} (hM : R * M ≤ r * Y) {z : ℂ} (hz : r/2 ≤ ‖z‖)
    (h₁ : ‖p z‖ ≤ M) (h₂ : ‖p 0‖ ≤ M) : ‖q z‖ ≤ Y/2/2 := by
  have hr' : 0 < R/16 := div_pos (hr.1.trans_le hr.2) (by norm_num)
  apply le_of_mul_le_mul_left _ (half_pos hr.1)
  calc
    r/2 * ‖q z‖ ≤ ‖z‖ * ‖q z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = R/16 * ‖p z - p 0‖ := by rw [← norm_smul, h, norm_smul, Complex.norm_of_nonneg hr'.le]
    _ ≤ R/16 * (M+M) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add h₁ h₂)) hr'.le
    _ ≤ r/2 * (Y/2/2) := by linear_combination hM/8

lemma Step.dist {p' q' : ℂ → B} (h : Step R p q) (h' : Step R p' q')
    (hr : r ∈ Ioc 0 R) {M Y : ℝ} (hM : R * M ≤ r * Y) {z : ℂ} (hz : r/2 ≤ ‖z‖)
    (h₁ : dist (p z) (p' z) ≤ M) (h₂ : dist (p 0) (p' 0) ≤ M) :
    dist (q z) (q' z) ≤ Y/2/2 := by
  have sub : Step R (fun w => p w - p' w) (fun w => q w - q' w) := by
    intro w
    rw [smul_sub, h, h', ← smul_sub, sub_sub_sub_comm]
  rw [dist_eq_norm] at h₁ h₂ ⊢
  exact sub.bound hr hM hz h₁ h₂

lemma disk_max (hol : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ p z)
    (h : ∀ z, ‖z‖ = r → ‖p z‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ r) : ‖p z‖ ≤ C := by
  have hd : DifferentiableOn ℂ p (closedBall 0 r) := fun w hw =>
    (hol _ (mem_closedBall_zero_iff.mp hw)).differentiableAt.differentiableWithinAt
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    ⟨hd, by rw [isClosed_closedBall.closure_eq]; exact hd.continuousOn⟩
    (fun w hw => h w (mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hw)))
    (subset_closure (mem_closedBall_zero_iff.mpr hz))

lemma Sectorial.step (h : Sectorial α p) (R : ℝ) (x : B) :
    ∃ q, Step R p q ∧ q 0 = x ∧ Sectorial α q := by
  classical
  let a : ℂ := (R/16 : ℝ)
  let q (z : ℂ) := if z = 0 then x else z⁻¹ • a • (p z - p 0)
  refine ⟨q, ?_, ite_eq_left rfl, ?_⟩
  · intro z
    by_cases hz : z = 0
    · rw [hz, zero_smul, sub_self, smul_zero]
    · dsimp only [q]
      rw [ite_eq_right hz, smul_inv_smul₀ hz]
  · filter_upwards [h, self_mem_nhdsWithin] with z hz ne ha
    have ne : z ≠ 0 := ne
    refine ((analyticAt_id.inv ne).smul
      ((analyticAt_const (v := a)).smul ((hz ha).sub (analyticAt_const (v := p 0))))).congr ?_
    filter_upwards [eventually_ne_nhds ne] with w hw using (ite_eq_right hw).symm

variable [CompleteSpace B]

lemma disk_step (R : ℝ) (p : ℂ → B) :
    ∃ q, Step R p q ∧
      (AnalyticAt ℂ p 0 → ∀ z, AnalyticAt ℂ p z → AnalyticAt ℂ q z) := by
  let a : ℂ := (R/16 : ℝ)
  refine ⟨fun z => a • dslope p 0 z, fun z => ?_, fun h z hz => ?_⟩
  · have e := sub_smul_dslope p 0 z
    rw [sub_zero] at e
    rw [smul_comm, e]
  · apply analyticAt_const.smul
    let s := {w | AnalyticAt ℂ p w}
    have op : IsOpen s := isOpen_analyticAt ℂ p
    have hd : DifferentiableOn ℂ p s := fun w hw =>
      (show AnalyticAt ℂ p w from hw).differentiableAt.differentiableWithinAt
    exact ((Complex.differentiableOn_dslope (op.mem_nhds h)).mpr hd).analyticAt (op.mem_nhds hz)

variable {f : ℝ → ℂ → B}

-- Charging exactly R^m to the exponential rate to divide once, at scale R.
lemma Good.step (h : Good m α (b + R^m) R C p f) (hb : R^m ≤ b) :
    ∃ q g, Step R p q ∧ Good m α b R C q g := by
  have bpos := (pow_pos h.pos m).trans_le hb
  choose g step hol using fun r => disk_step R (f r)
  have zero r (hr : 0 < r) : ‖(0 : ℂ)‖ ≤ r := norm_zero.trans_le hr.le
  have dg r (hr : r ∈ Ioc 0 R) z (hz : ‖z‖ ≤ r) :=
    hol r ((h.disk hr).hol _ (zero r hr.1)) _ ((h.disk hr).hol _ hz)
  have close {r s} (hr : r ∈ Ioc 0 R) (hs : s ∈ Ioc 0 r) :=
    telescope h.wide.mpos hb g (by
      intro r hr s hs hrs z hz
      have hsR : s ∈ Ioc 0 R := ⟨hs.1, hs.2.trans hr.2⟩
      rw [dist_eq_norm]
      refine disk_max (fun w hw => (dg s hsR w hw).sub (dg r hr w (hw.trans hs.2)))
        ?_ z hz
      intro w hw
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (step s).dist (step r) hr (decay.reserve h.wide.mpos hr)
        (hw.symm ▸ hrs) (h.overlap hr hs _ hw.le) (h.overlap hr hs _ (zero _ hs.1))) hr hs
  obtain ⟨x, hx⟩ := find_tip _ (fun r => g r 0) h.pos
    (show Tendsto (fun r => decay m b r / 2) tip (𝓝 0) from by
      simpa only [zero_div] using (decay.tendsto h.wide.mpos bpos).div_const 2)
    (fun r hr s hs => close hr hs _ (zero _ hs.1))
  obtain ⟨q, stepq, q0, hq⟩ := h.sectorial.step R x
  refine ⟨q, g, stepq, h.wide, bpos, h.pos, h.two, hq, ?_,
    fun _ hr _ hs z hz => (close hr hs z hz).trans (half_le_self decay.pos.le)⟩
  intro r hr
  refine ⟨dg r hr, ?_, ?_⟩
  · -- bound at R plus overlap
    intro z hz
    have hR : R ∈ Ioc 0 R := ⟨h.pos, le_rfl⟩
    have hc : 1 ≤ C := one_le_two.trans h.two
    have bound : ‖g R z‖ ≤ C/2/2 := by
      refine disk_max (dg R hR) ?_ z (hz.trans hr.2)
      intro w hw
      exact (step R).bound hR le_rfl
        (hw.symm ▸ half_le_self h.pos.le)
        ((h.disk hR).bound w hw.le) ((h.disk hR).bound _ (zero _ h.pos))
    have c0 : 0 ≤ C := zero_le_one.trans hc
    refine (norm_le_norm_add_norm_sub (g R z) (g r z)).trans ?_
    calc
      _ ≤ C/2 + C/2 := add_le_add
        (bound.trans (half_le_self (div_nonneg c0 (by norm_num))))
        (by rw [← dist_eq_norm, dist_comm]
            exact (close hR hr z hz).trans
              (half_le_half ((decay.le_one bpos h.pos).trans hc)))
      _ = C := add_halves C
  · -- use the estimate at radius ‖z‖ and transfer back
    intro z hz ha
    by_cases he : z = 0
    · rw [he, q0]
      exact (hx r hr).trans (half_le_self decay.pos.le)
    have zp := norm_pos_iff.mpr he
    have hs : ‖z‖ ∈ Ioc 0 R := ⟨zp, hz.trans hr.2⟩
    have hd := stepq.dist (step ‖z‖) hs (decay.reserve (b := b) h.wide.mpos hs)
      (half_le_self zp.le)
      ((h.disk hs).close _ le_rfl ha) ((h.disk hs).close _ (zero _ zp) h.wide.arg_zero)
    have le := hd.trans ((half_le_self (half_pos decay.pos).le).trans
      (half_le_half (decay.mono bpos zp hz)))
    exact (dist_triangle _ (g ‖z‖ z) _).trans
      ((add_le_add le (close hr ⟨zp, hz⟩ z le_rfl)).trans (add_halves _).le)

lemma Good.down (h : Good m α b R C p f) (hb : R^m + R^m ≤ b) :
    ∃ q g, Step R p q ∧ Good m α (b - R^m) R C q g :=
  Good.step ((sub_add_cancel b (R^m)).symm ▸ h) (le_sub_iff_add_le.mpr hb)

omit [CompleteSpace B] in
lemma Good.shrink (h : Good m α b R C p f) (hr : r ∈ Ioc 0 R) :
    Good m α b r C p f :=
  {h with
    pos := hr.1
    disk := fun _ hs => h.disk ⟨hs.1, hs.2.trans hr.2⟩
    overlap := fun _ hs => h.overlap ⟨hs.1, hs.2.trans hr.2⟩ }

/-- Division after subtracting the constant, up to a positive factor. -/
public lemma Path.divide' (hp : Path m p) :
    ∃ a : ℝ, 0 < a ∧ ∃ q, Path m q ∧ ∀ z, z • q z = (a : ℂ) • (p z - p 0) := by
  obtain ⟨_, b, _, _, _, h⟩ := hp.good
  have sm := (tip_pow h.wide.mpos).eventually
    (nhdsWithin_le_nhds (ge_mem_nhds (half_pos h.br)))
  obtain ⟨r, hr, hle⟩ := (h.ev.and sm).exists
  have le : r^m ≤ b/2 := hle
  obtain ⟨q, _, e, hq⟩ := (h.shrink hr).down ((add_le_add le le).trans (add_halves _).le)
  exact ⟨_, div_pos hr.1 (by norm_num), q, hq.path, e⟩

end divide

/-! ## Flatness implies exponential smallness -/

section flat

/-- Flat on the positive real axis. -/
@[expose] public def Flat (p : ℂ → B) : Prop :=
  ∀ n : ℕ, (fun t : ℝ => p t) =O[tip] fun t => t^n

lemma Flat.tip_zero (h : Flat p) (hp : Path m p) : p 0 = 0 :=
  tendsto_nhds_unique
    (hp.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    ((h 1).trans_tendsto (by simpa only [pow_one] using tip_lim))

lemma Step.eq {q : ℂ → B} (h : Step R p q) (hR : 0 < R) (hp : p 0 = 0) (z : ℂ) :
    ‖z‖ * ‖q z‖ = R / 16 * ‖p z‖ := by
  rw [← norm_smul, h, hp, sub_zero, norm_smul, Complex.norm_of_nonneg (by positivity)]

lemma Flat.step {q : ℂ → B} (h : Flat p) (hR : 0 < R) (hp : p 0 = 0)
    (e : Step R p q) : Flat q := by
  intro n
  obtain ⟨C, _, hc⟩ := (h (n+1)).exists_pos
  apply Asymptotics.IsBigO.of_bound (R/16 * C)
  filter_upwards [hc.bound, tip_pos] with t ht ht'
  apply le_of_mul_le_mul_left _ (show 0 < ‖(t : ℂ)‖ by rwa [Complex.norm_of_nonneg ht'.le])
  rw [e.eq hR hp, mul_comm ‖(t : ℂ)‖, mul_assoc, Complex.norm_real, ← norm_mul,
    ← pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

variable [CompleteSpace B] {f : ℝ → ℂ → B}

lemma Good.exponential_nat (h : Good m α b R C p f) (hp : Flat p)
    {z : ℂ} (ha : |z.arg| < α) (hz : ‖z‖ ≤ (R/16) * Real.exp (-1))
    (n : ℕ) (hn : (n+1 : ℝ) * R^m ≤ b) :
    ‖p z‖ ≤ Real.exp (-n) * (C+1) := by
  have hR := h.pos
  have hr : 0 < R/16 := by positivity
  induction n generalizing p b f with
  | zero =>
    have hz : ‖z‖ ≤ R :=
      hz.trans ((mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (by norm_num))).trans
        (div_le_self hR.le (by norm_num)))
    have e := h.disk ⟨hR, le_rfl⟩
    rw [Nat.cast_zero, neg_zero, Real.exp_zero, one_mul]
    refine (norm_le_norm_add_norm_sub (f R z) _).trans (add_le_add (e.bound _ hz) ?_)
    rw [← dist_eq_norm, dist_comm]
    exact (e.close _ hz ha).trans (decay.le_one h.br hR)
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul] at hn
    have hb : R^m + R^m ≤ b :=
      le_trans (add_le_add_left (le_mul_of_one_le_left (pow_pos hR _).le
        (le_add_of_nonneg_left (Nat.cast_nonneg n))) _) hn
    obtain ⟨q, g, e, hq⟩ := h.down hb
    have h0 := hp.tip_zero h.path
    have hi := ih hq (hp.step hR h0 e) (le_sub_iff_add_le.mpr hn)
    apply le_of_mul_le_mul_left _ hr
    rw [← e.eq hR h0, Nat.cast_succ, neg_add_rev, Real.exp_add, mul_assoc (Real.exp _),
      ← mul_assoc]
    exact mul_le_mul hz hi (norm_nonneg _) ((norm_nonneg _).trans hz)

lemma Good.exponential (h : Good m α b R C p f) (hp : Flat p) :
    ∃ d > 0, ∃ M, ∀ᶠ z in 𝓝[≠] (0 : ℂ), |z.arg| < α → ‖p z‖ ≤ M * decay m d ‖z‖ := by
  let k := 16 * Real.exp 1
  have hk : 0 < k := by unfold k; positivity
  refine ⟨b/2 / k^m, div_pos (half_pos h.br) (pow_pos hk _), (C+1)*Real.exp 1, ?_⟩
  have t : Tendsto (fun z => k * ‖z‖) (𝓝[≠] (0 : ℂ)) tip :=
    (tip_mul hk).comp tendsto_norm_nhdsNE_zero
  have sm : ∀ᶠ r in tip, r^m ≤ b/2 :=
    (tip_pow h.wide.mpos).eventually (nhdsWithin_le_nhds (ge_mem_nhds (half_pos h.br)))
  filter_upwards [t.eventually h.ev, t.eventually sm] with z hr hs ha
  let r := k * ‖z‖
  have hpow : 0 < r^m := pow_pos hr.1 _
  let n := ⌊b / 2 / r^m⌋₊
  have hn : (n+1 : ℝ) * r^m ≤ b := by
    have hn : (n : ℝ) * r^m ≤ b/2 := (le_div_iff₀ hpow).mp
      (Nat.floor_le (div_nonneg (half_pos h.br).le hpow.le))
    rw [add_one_mul]
    exact (add_le_add hn hs).trans (add_halves _).le
  have hz : ‖z‖ ≤ r/16 * Real.exp (-1) := by
    dsimp only [r, k]
    rw [mul_assoc, mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0),
      mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ((h.shrink hr).exponential_nat hp ha hz n hn).trans ?_
  have hc : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans h.two
  rw [mul_assoc, mul_comm _ (C+1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [decay, ← Real.exp_add, Real.exp_le_exp, neg_div, div_div, ← mul_pow,
    ← sub_eq_add_neg, le_sub_comm, sub_neg_eq_add, add_comm]
  exact (Nat.lt_floor_add_one _).le

end flat

/-! ## Classical Watson uniqueness via a barrier -/

-- In log coordinates w = -log z, work on the strip |Im w| ≤ β to the right of A.
-- Our barrier function has real part nonpositive on the boundary there and grows
-- like exp(σ Re w), slower than the exponential in the assumed decay exponent.
-- Thus we can multiply the barrier exponent by T arbitrarily large: to apply on
-- a rectangle we just move the right edge sufficiently far out depending on T.
lemma strip {A μ σ : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hc : 0 ≤ C)
    (hβ : 0 < β) (hσ : 0 < σ) (he : σ * β = Real.pi / 2) (hlt : σ < μ)
    (hp : ∀ w : ℂ, A ≤ w.re → |w.im| ≤ β →
      DifferentiableAt ℂ p w ∧ ‖p w‖ ≤ C * Real.exp (- (b * Real.exp (μ * w.re))))
    (t : ℝ) (ht : A < t) : p t = 0 := by
  let φ := fun w : ℂ => Complex.exp (σ * w) - Real.exp (σ * A)
  have hd : Differentiable ℂ φ :=
    ((differentiable_id.const_mul _).cexp).sub_const _
  have re w : (φ w).re =
      Real.exp (σ * w.re) * Real.cos (σ * w.im) - Real.exp (σ * A) := by
    simp only [φ, Complex.sub_re, Complex.exp_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have pt : 0 < (φ t).re := by
    rw [re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.cos_zero, mul_one,
      sub_pos, Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_left ht hσ
  have lim : Tendsto (fun T => C * Real.exp (- (T * (φ t).re))) atTop (𝓝 0) := by
    have h : Tendsto (fun T => T * (φ t).re) atTop atTop :=
      tendsto_id.atTop_mul_const pt
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul C
  refine norm_le_zero_iff.mp (ge_of_tendsto lim ?_)
  filter_upwards [eventually_ge_atTop 0] with T hT
  have lim' : Tendsto (fun x => b * Real.exp ((μ-σ) * x)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hlt))).const_mul_atTop hb
  obtain ⟨L, hL, hlt⟩ :=
    ((eventually_ge_atTop t).and (lim'.eventually (eventually_ge_atTop T))).exists
  let K := {w : ℂ | w.re ∈ Icc A L ∧ |w.im| ≤ β}
  have cl : IsClosed K :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  have bd : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨L + β, fun w hw => ?_⟩
    exact (Complex.norm_le_abs_re_add_abs_im w).trans
      (add_le_add ((abs_of_nonneg (hA.trans hw.1.1)).trans_le hw.1.2) hw.2)
  refine barrier cl bd (fun w hw => (hp w hw.1.1 hw.2).1) φ (fun w _ => hd w)
    T ?_ t ⟨⟨ht.le, hL⟩, by simpa only [Complex.ofReal_im, abs_zero] using hβ.le⟩
  rintro w ⟨⟨wa, wl⟩, wi⟩ hn
  refine (hp w wa wi).2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (neg_le_neg ?_)) hc)
  rw [re]
  have cv := mul_le_of_le_one_right (Real.exp_pos (σ * w.re)).le (Real.cos_le_one (σ * w.im))
  rcases wl.eq_or_lt with rfl | wl
  · refine le_trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (Real.exp_pos _).le).trans cv) hT) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hlt (Real.exp_pos _).le) ?_
    rw [mul_assoc, ← Real.exp_add, sub_mul, sub_add_cancel]
  refine le_trans (mul_nonpos_of_nonneg_of_nonpos hT (sub_nonpos.mpr ?_))
    (mul_nonneg hb.le (Real.exp_pos _).le)
  rcases wa.eq_or_lt with rfl | wa
  · exact cv
  rcases wi.eq_or_lt with wi | wi
  · rw [← Real.cos_abs, abs_mul, abs_of_pos hσ, wi, he, Real.cos_pi_div_two, mul_zero]
    exact (Real.exp_pos _).le
  · exact (hn (inter_mem (Complex.continuous_re.continuousAt (Icc_mem_nhds wa wl))
      (Complex.continuous_im.abs.continuousAt (ge_mem_nhds wi)))).elim

/-- Quasianalytic uniqueness from flatness on the positive real axis. -/
public lemma Path.unique [CompleteSpace B] (hp : Path m p) (hf : Flat p) :
    ∀ᶠ x : ℝ in 𝓝[≥] 0, p x = 0 := by
  suffices h : ∀ᶠ x : ℝ in tip, p x = 0 by
    rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [h] with x hx hx'
    rcases (show 0 ≤ x from hx').eq_or_lt with rfl | h
    · rw [Complex.ofReal_zero, hf.tip_zero hp]
    · exact hx h
  obtain ⟨α, _, _, _, _, h⟩ := hp.good
  obtain ⟨b, hb, C, dec⟩ := h.exponential hf
  obtain ⟨β, hl, hlt⟩ := exists_between h.wide.lower
  have hβ : 0 < β := lt_of_le_of_lt (by positivity) hl
  let σ := Real.pi / 2 / β
  have hσ : 0 < σ := div_pos (half_pos Real.pi_pos) hβ
  have hl : σ < m := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr h.wide.mpos
    apply (div_lt_iff₀ hβ).mpr
    rwa [← div_div, div_lt_iff₀ hm, mul_comm] at hl
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (eventually_nhdsWithin_iff.mp (h.sectorial.and dec))
  obtain ⟨A, hA, small⟩ := ((eventually_ge_atTop 0).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hr))).exists
  have t : Tendsto (fun x => - Real.log x) tip atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [tip_pos, t.eventually (eventually_gt_atTop A)] with x hx ht
  have eq : Complex.exp (- ((- Real.log x : ℝ) : ℂ)) = x := by
    rw [Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp, Real.exp_log hx]
  rw [← eq]
  refine strip (p := fun w => p (Complex.exp (-w))) hA hb (le_max_right C 0) hβ hσ
    (div_mul_cancel₀ _ hβ.ne') hl ?_ _ ht
  intro w wa wi
  have mem : ‖Complex.exp (-w)‖ ≤ r := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact (Real.exp_monotone (neg_le_neg wa)).trans small
  obtain ⟨hd, bd⟩ := hsub (mem_closedBall_zero_iff.mpr mem) (Complex.exp_ne_zero _)
  have arg : |(Complex.exp (-w)).arg| < α := by
    have hi : |(-w).im| < α := by
      rw [Complex.neg_im, abs_neg]
      exact wi.trans_lt hlt
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (hi.trans h.wide.upper)
    rwa [← Complex.log_im, Complex.log_exp h₁ h₂.le]
  refine ⟨(hd arg).differentiableAt.comp w differentiableAt_id.neg.cexp, ?_⟩
  refine (bd arg).trans ?_
  rw [decay, Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul, mul_neg,
    Real.exp_neg, div_inv_eq_mul, neg_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le

end OAI.MathematicalPhysics.NewtonianGravity.Two.Watson

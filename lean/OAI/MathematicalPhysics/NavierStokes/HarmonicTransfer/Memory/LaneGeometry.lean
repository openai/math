module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Probe
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Memory

open Analysis.AsymptoticField Filter Set Topology
variable [Scale]

namespace Atlas

lemma deriv_lin (a : Atlas) (p : 𝓡) : HasDerivAt a.lin a.μ p := by
  simpa only [mul_one] using! (((hasDerivAt_id' p).const_mul a.μ).add_const a.offset)

/-- Characteristic offset for affine speed. -/
def A₀ (a : Atlas) (x : TZYQ) := x.1.1.2 - x.1.1.1 * a.lin x.2

lemma regularOn_A₀ (a : Atlas) (U : Set TZYQ) : RegularOn a.A₀ U := by
  unfold A₀ lin
  fun_prop

lemma A_eq (a : Atlas) {x : TZYQ} (hs : x.2 ∈ a.stripe) :
    a.A =ᶠ[𝓝 x] a.A₀ := by
  filter_upwards [continuous_snd.continuousAt.eventually (a.affine _ hs)] with y hy
  rw [A, A₀, hy]
  rfl

end Atlas

/-! ## Plateau cutoff -/

/-- Endpoint of the complete speed integral. -/
def End (p : 𝓡) : Prop := p = qBand.lo ∨ p = qBand.hi

lemma End.dom {p} (h : End p) : p ∈ qBand.dom :=
  h.elim (fun he => he.symm ▸ qBand.lo_mem) (fun he => he.symm ▸ qBand.hi_mem)

/-- Plateau cutoff. -/
def plate : 𝓡 → 𝓡 := cgate (1/2) 4 (1/200)

lemma regular_plate : Regular plate := cgate.reg _ _ _

lemma End.plate_eq {p} (h : End p) : plate p = 0 := by
  rcases h with rfl | rfl
  · exact cgate.zero_left (by norm_num) le_rfl
  · exact cgate.zero_right (by norm_num) le_rfl

lemma plate_one {a : Atlas} {p : 𝓡} (h : p ∈ a.stripe) :
    plate =ᶠ[𝓝 p] fun _ => 1 := by
  have hl : 1/2 + 1/200 < p := lt_of_lt_of_le (by norm_num) (a.interior h).1
  have hr : p < 4 - 1/200 := (a.interior h).2.trans_lt (by norm_num)
  filter_upwards [Ioo_mem_nhds hl hr] with q hq
  exact cgate.one (by norm_num) hq.1.le hq.2.le

lemma jet_plate (p : 𝓡) : JetBound {d | ‖d‖ ≤ 1} plate p 1 := cgate.jetNorm (by simp)

lemma deriv_plate (p : 𝓡) : ‖deriv plate p‖ ≤ 1 := by
  have h := ((jet_plate p).cd (v := 1) (by simp)).norm
  rw [dirDerivWithin_univ] at h
  exact h

/-! ## Phase extension -/

namespace Chart

variable (c : Chart)

/-- First sawtooth: regular smoothing of `bar` (identity for period zero). -/
def veil : 𝓡 → 𝓡 :=
  if c.per = 0 then id else csaw c.per

private lemma veil_ok :
    Regular c.veil ∧ ∀ z, ‖deriv c.veil z‖ ≤ 1 := by
  rcases c.per_big with h | ⟨h, _⟩
  · rw [veil, ite_eq_left h]; exact ⟨.id, fun z => by simp⟩
  · rw [veil, ite_eq_right h.ne']
    refine ⟨regular_csaw h, fun z => ?_⟩
    have hj := norm_dirDerivWithin_csaw h z
    rw [dirDerivWithin_univ] at hj
    exact hj

/-- Second sawtooth brings the range down to the T scale. -/
def clip := csaw (2000*emissionTimescale) ∘ c.veil

private lemma two_k : 0 < 2000*emissionTimescale := mul_pos (by tiny_linarith only) (cpowN_pos _)

private lemma regular_clip : Regular c.clip :=
  (regular_csaw two_k).after c.veil_ok.1

private lemma deriv_clip (z) : ‖deriv c.clip z‖ ≤ 1 := by
  have hj := norm_dirDerivWithin_csaw two_k (c.veil z)
  rw [dirDerivWithin_univ] at hj
  rw [clip, deriv_comp z ((regular_csaw two_k).regAt univ_mem).diff
    (c.veil_ok.1.regAt univ_mem).diff, norm_mul]
  exact ProductBound.le_one hj (norm_nonneg _) (c.veil_ok.2 z)

private lemma abs_clip (z) : |c.clip z| ≤ 1000*emissionTimescale :=
  (abs_csaw_le_half two_k _).trans_eq (by ring)

private lemma norm_clip (z) : ‖c.clip z‖ ≤ ‖emissionTimescale‖ := by
  have h := norm_mono (abs_nonneg _) (c.abs_clip z)
  rwa [norm_abs_eq_norm, norm_mul, norm_ofNat_col, one_mul] at h

private lemma veil_local {z} (h : ‖c.bar z‖ ≤ ‖emissionTimescale‖) :
    c.veil =ᶠ[𝓝 z] fun y => y + (c.bar z - z) := by
  rcases c.per_big with hp | ⟨hp, hp'⟩
  · rw [veil, ite_eq_left hp, bar, hp, cbar_zero, sub_self]
    exact Eventually.of_forall fun y => (add_zero y).symm
  · rw [veil, ite_eq_right hp.ne']
    have hz : |cbar c.per z| < 3*c.per/8 := by
      apply col_abs_lt (by positivity)
      rw [norm_div, norm_mul, norm_ofNat_col, norm_ofNat_col, one_mul, div_one]
      exact h.trans_lt ((show ‖emissionTimescale‖ ≤ ‖P‖ by tfast).trans_lt hp')
    have hloc := cbar_local (hz.trans (by tiny_linarith only [hp]))
    have he : |z + (cbar c.per z - z)| < 3*c.per/8 := by simpa
    filter_upwards [hloc, (continuousAt_id.add continuousAt_const).abs
      (gt_mem_nhds he)] with y hy he
    rw [csaw_eq_cbar hp (hy.symm ▸ he.le)]
    exact hy

private lemma clip_local {z} (h : ‖c.bar z‖ ≤ ‖emissionTimescale‖)
    (hz : |c.bar z| ≤ 400*emissionTimescale) :
    c.clip =ᶠ[𝓝 z] fun y => y + (c.bar z - z) := by
  have hloc := c.veil_local h
  have he : |c.veil z| < 3*(2000*emissionTimescale)/8 := by
    simp only [hloc.self_of_nhds, add_sub_cancel]
    exact hz.trans_lt (by tiny_linarith only [two_k])
  filter_upwards [hloc, (c.veil_ok.1.regAt univ_mem).diff.continuousAt.abs
    (gt_mem_nhds he)] with y hy he
  exact (csaw_eq two_k he.le).trans hy

variable (a : Atlas)

/-- This lane could potentially have hot points. -/
def Active := c.mode = none ∧ a.μ = 1

open Classical in
/-- On the lane, a smooth extension from hot points of b, also zero when the lane is inactive. -/
def shade (x : TZYQ) :=
  if c.Active a then c.clip (a.A₀ x) / x.2 else 0

lemma reg_shade (U : Set TZYQ) (hU : ∀ x ∈ U, x.2 ∈ qBand.dom) :
    RegularOn (c.shade a) U := by
  unfold shade
  by_cases h : c.Active a
  · simp only [ite_eq_left h]
    exact (c.regular_clip.after (a.regularOn_A₀ _)).div RegularOn.id.snd fun x hx =>
      qBand.ne (hU x hx)
  · simp only [ite_eq_right h]
    exact .const _

lemma abs_shade {x} (hx : x.2 ∈ qBand.dom) : |c.shade a x| ≤ 4000*emissionTimescale := by
  have ht : 0 ≤ 4000*emissionTimescale := mul_nonneg (by tiny_linarith only) (cpowN_pos _).le
  rw [shade]
  split
  · rw [abs_div, abs_of_pos (qBand.pos hx), div_le_iff₀ (qBand.pos hx)]
    refine (c.abs_clip _).trans ?_
    have hq : 1/4 ≤ x.2 := by tiny_linarith only [(qBand.bounds hx).1]
    tiny_linarith only [mul_le_mul_of_nonneg_left hq ht]
  · rwa [abs_zero]

lemma norm_shade {x} (hx : x.2 ∈ qBand.dom) : ‖c.shade a x‖ ≤ ‖emissionTimescale‖ := by
  rw [shade]
  split
  · rw [norm_div, norm_of_mem_qBand hx, div_one]
    exact c.norm_clip _
  · rw [norm_zero]; exact norm_nonneg _

variable {c a}

lemma Hot.active {x} (hh : c.Hot a x) : c.Active a := ⟨hh.mode, hh.μ⟩

lemma Hot.shade {x} (hh : c.Hot a x) :
    c.shade a =ᶠ[𝓝 x] c.branch a x := by
  have hx : |x.2| ≤ 4 := by
    rw [abs_of_pos (qBand.pos hh.dom)]
    exact (a.interior hh.stripe).2.trans (by tiny_linarith only)
  have hz : |c.bar (a.A x)| ≤ 400*emissionTimescale := by
    rw [← div_mul_cancel₀ (c.bar (a.A x)) (qBand.ne hh.dom), abs_mul]
    have hn : 0 ≤ 100*emissionTimescale := mul_nonneg (by tiny_linarith only) (cpowN_pos _).le
    exact (mul_le_mul hh.abs_b hx (abs_nonneg _) hn).trans_eq (by ring)
  filter_upwards [a.A_eq hh.stripe, (regularAt_A a x hh.dom).diff.continuousAt.eventually
    (c.clip_local hh.bar_A hz)] with y he hy
  rw [Chart.shade, ite_eq_left hh.active, ← he, hy]
  rfl

lemma Hot.shade_eq {x} (hh : c.Hot a x) : c.shade a x = c.b a x :=
  hh.shade.self_of_nhds.trans (c.branch_self ..)

lemma Active.deriv_A₀ (ha : c.Active a) (x : TZY) (p : 𝓡) :
    HasDerivAt (fun q => a.A₀ (x, q)) (-x.1.1) p := by
  simpa only [ha.2, mul_one] using! ((a.deriv_lin p).const_mul x.1.1).const_sub x.1.2

variable (c a)

lemma shade_deriv (x : TZY) {p : 𝓡} (hp : p ∈ qBand.dom) :
    ∃ d, HasDerivAt (fun q => c.shade a (x, q)) d p ∧ ‖d‖ ≤ c.S x.1.1 := by
  by_cases ha : c.Active a
  · simp only [shade, ite_eq_left ha]
    have hd := ((c.regular_clip.regAt univ_mem).diff.hasDerivAt.comp p
      (ha.deriv_A₀ x p)).div (hasDerivAt_id' p) (qBand.ne hp)
    refine ⟨_, hd, ?_⟩
    rw [norm_div, norm_pow, norm_of_mem_qBand hp, one_pow, div_one, mul_one]
    refine um_sub (um_mul_right ?_ (norm_of_mem_qBand hp).le)
      ((c.norm_clip _).trans (c.emissionTimescale_le_S _))
    exact um_mul_left (c.deriv_clip _) ((norm_neg _).trans_le (c.norm_le_S _))
  · simp only [shade, ite_eq_right ha]
    exact ⟨_, hasDerivAt_const _ _, norm_zero.trans_le (c.S_pos _).le⟩

/-- Common denominator, allowing varying time but frozen shade input. -/
def den (t : 𝓡) (x : TZYQ) := a.μ * t + c.shade a x

lemma near (x : TZY) :
    {y : TZY | ‖y.1.1 - x.1.1‖ < c.S x.1.1} ∈ 𝓝 x :=
  ((continuous_fst.comp continuous_fst).sub continuous_const).norm.continuousAt
    (gt_mem_nhds (by simpa using c.S_pos x.1.1))

section Den

variable {c a} {t : 𝓡}

lemma Good.norm_den (hc : c.Good t) (a : Atlas) (he : ‖t‖ = c.S t)
    {x} (hx : x.2 ∈ qBand.dom) :
    ‖c.den a t x‖ = ‖a.μ‖ * c.S t := by
  rw [den]
  by_cases ha : c.Active a
  · rw [ha.2, norm_one, one_mul, one_mul]
    refine le_antisymm (um_add he.le ((c.norm_shade _ hx).trans (c.emissionTimescale_le_S _))) ?_
    have hd : -t/2 ≤ -(t + c.shade a x) := by
      tiny_linarith only [hc.2 ha.1, two_k, (abs_le.mp (c.abs_shade a hx)).2]
    have h := norm_mono (div_nonneg (neg_nonneg.mpr (hc.neg ha.1).le) (by tiny_linarith only)) hd
    rwa [norm_div, norm_neg, norm_ofNat_col, div_one, he, norm_neg] at h
  · rw [shade, ite_eq_right ha, add_zero, norm_mul, he]

lemma Good.den_ne (hc : c.Good t) (a : Atlas) (he : ‖t‖ = c.S t)
    {s : 𝓡} (hs : ‖s - t‖ < c.S t)
    {x} (hx : x.2 ∈ qBand.dom) :
    c.den a s x ≠ 0 := by
  intro hz
  have h := mul_lt_mul_of_pos_left hs a.norm_μ_pos
  rw [← norm_mul, ← hc.norm_den a he hx] at h
  apply h.ne
  rw [show a.μ * (s - t) = c.den a s x - c.den a t x by unfold den; ring, hz, zero_sub, norm_neg]

end Den

/-- Regularity through horizontal parameters and integration variable. -/
lemma reg_den (U : Set TZYQ) {x : TZYQ → TZYQ} (hr : RegularOn x U)
    (h : ∀ y ∈ U, (x y).2 ∈ qBand.dom) :
    RegularOn (fun y => c.den a y.1.1.1 (x y)) U :=
  ((RegularOn.const _).mul RegularOn.id.fst.fst.fst).add
    ((c.reg_shade a (univ ×ˢ qBand.dom) (fun _ hy => hy.2)).comp hr
      (fun y hy => ⟨trivial, h y hy⟩))

/-! ## Affine slips -/

open Classical in
/-- Allowed cost of changes in `slip` when `x` is on the stripe. -/
def rate (x : TZYQ) : ℝ :=
  if c.Hot a x then ‖Om‖⁻¹ else c.width a x / c.B

/-- Memory observable for tests at `x`. ∆slip = ∆A − shade(x)∆q on stripe. -/
def slip (x y : TZYQ) : 𝓡 := a.A₀ y - c.shade a x * y.2

lemma rate_pos (x : TZYQ) : 0 < c.rate a x := by
  unfold rate
  split
  · exact inv_pos.mpr (by tfast)
  · exact div_pos (c.width_pos _ _) c.B_pos

variable {c a}

variable {x : TZYQ}

lemma Hot.branch_mul (hh : c.Hot a x) :
    (fun y => c.branch a x y * y.2) =ᶠ[𝓝 x]
      fun y => a.A₀ y + (c.bar (a.A x) - a.A x) := by
  filter_upwards [a.A_eq hh.stripe,
    continuous_snd.continuousAt.eventually_ne (qBand.ne hh.dom)] with y he hy
  rw [branch, div_mul_cancel₀ _ hy, he]

private lemma slip_hot (hh : c.Hot a x) :
    ∀ᶠ y in 𝓝 x, y.2 ≠ 0 ∧
      c.slip a x y - c.slip a x x =
      (c.branch a x y - c.branch a x x) * y.2 := by
  filter_upwards [hh.branch_mul, continuous_snd.continuousAt.eventually_ne (qBand.ne hh.dom)]
    with y he hy
  refine ⟨hy, ?_⟩
  rw [slip, slip, hh.shade_eq, ← c.branch_self]
  linear_combination hh.branch_mul.self_of_nhds - he

variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {D : Set E} {u : E} {g : E → TZYQ}

-- At cool points the new `shade · q` term already fits the allowance.
private lemma Path.correction (h : c.Path x D g u) (hs : x.2 ∈ a.stripe) :
    CJetOffset D (fun e => c.shade a x * (g e).2) u (c.width a x / c.B) :=
  (h.q.const_mul _).mono (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((c.norm_shade _ (a.stripe_dom hs)).trans (c.emissionTimescale_le_width _ _))
      (inv_nonneg.mpr c.B_pos.le))

lemma Probe.slip (h : c.Probe a x D g u)
    (hs : x.2 ∈ a.stripe) :
    CJetOffset D (c.slip a x ∘ g) u (c.rate a x) := by
  by_cases hh : c.Hot a x
  · rw [rate, ite_eq_left hh]
    have hj := (h.hot hh).offset.mul (h.jet_q hh.dom)
    rw [mul_one] at hj
    refine hj.congr ?_
    filter_upwards [h.tendsto.eventually (slip_hot hh)] with y he
    simpa only [Function.comp_apply, h.hit] using he.2
  · rw [rate, ite_eq_right hh]
    have hj := (h.cool hs hh).congr ((a.A_eq hs).symm.comp_tendsto h.tendsto)
    exact (hj.sub (h.correction hs)).mono (max_le le_rfl le_rfl)

lemma Path.of_slip (h : c.Path x D g u)
    (hs : x.2 ∈ a.stripe → CJetOffset D (c.slip a x ∘ g) u (c.rate a x)) :
    c.Probe a x D g u where
  toPath := h
  cool hh hc := by
    have hj := hs hh
    rw [rate, ite_eq_right hc] at hj
    refine ((hj.add (h.correction hh)).mono (max_le le_rfl le_rfl)).congr ?_
    simpa only [Function.comp_def, slip, sub_add_cancel] using (a.A_eq hh).comp_tendsto h.tendsto
  hot hh := by
    have hj := (hs hh.stripe).offset.mul (h.inv_q hh.dom)
    rw [rate, ite_eq_left hh, mul_one] at hj
    refine hj.congr ?_
    filter_upwards [h.tendsto.eventually (slip_hot hh)] with y he
    simp only [Function.comp_apply, h.hit, he.2, mul_inv_cancel_right₀ he.1]

private lemma slip_formula (y : TZYQ) :
    c.slip a x y = y.1.1.2 - y.1.1.1 * a.offset - c.den a y.1.1.1 x * y.2 := by
  simp only [slip, Atlas.A₀, Atlas.lin, den]
  ring

private lemma interpolate_jet {p q : E → 𝓡} {r : ℝ}
    (hp : CJetOffset D p u r) (hq : CJetOffset D q u r) {t : 𝓡}
    (ht : t ∈ uIcc 0 1) :
    CJetOffset D (fun e => p e + t * (q e - p e)) u r := by
  rw [uIcc_of_le zero_le_one] at ht
  have ht' : ‖t‖ ≤ 1 := by simpa using norm_mono ht.1 ht.2
  refine (hp.add ((hq.sub hp).const_mul t)).mono (max_le le_rfl ?_)
  rw [max_self]
  exact mul_le_of_le_one_left hp.nonneg ht'

/-- Interpolate memory probes in speed coordinate. -/
lemma Probe.interpolate {k : E → TZY} {p q : E → 𝓡}
    (hp : c.Probe a x D (fun e => (k e, p e)) u)
    (hq : c.Probe a x D (fun e => (k e, q e)) u)
    {t : 𝓡} (ht : t ∈ uIcc 0 1) :
    c.Probe a x D (fun e => (k e, p e + t * (q e - p e))) u := by
  refine Path.of_slip ⟨?_, hp.map.fst.prod (interpolate_jet hp.q hq.q ht).toMap⟩ (fun hs => ?_)
  · have he : q u = p u := congrArg Prod.snd (hq.hit.trans hp.hit.symm)
    rw [he, sub_self, mul_zero, add_zero, hp.hit]
  · refine (interpolate_jet (hp.slip hs) (hq.slip hs) ht).congr
      (Eventually.of_forall fun e => ?_)
    simp only [Function.comp_apply, slip_formula]
    ring

/-! ## Speed-direction differentiation -/

private lemma Path.den (h : c.Path x D g u) (hx : x.2 ∈ qBand.dom) (a : Atlas) :
    JetBound D (fun e => c.den a (g e).1.1.1 x) u (‖a.μ‖ * c.S x.1.1.1) :=
  (((JetBound.const _).mul h.jet_t).add (JetBound.const _)).mono
    (max_le le_rfl ((c.norm_shade _ hx).trans
      ((c.emissionTimescale_le_S _).trans (c.S_le_travel _ _))))

private lemma perturb_speed (h : c.Probe a x D g u)
    {p : E → 𝓡} {r : ℝ} (hp : p u = 0) (hj : JetBound D p u r)
    (hr : r ≤ c.B⁻¹) (hr' : ‖a.μ‖ * c.S x.1.1.1 * r ≤ c.rate a x) :
    c.Probe a x D (fun e => g e + p e • ((0, 1) : TZYQ)) u := by
  have he (e) : g e + p e • ((0, 1) : TZYQ) = ((g e).1, (g e).2 + p e) := Prod.ext
    (by simp) (by simp)
  simp only [he]
  refine Path.of_slip ⟨?_, h.map.fst.prod
    ((h.q.add hj.toOffset).mono (max_le le_rfl hr)).toMap⟩ (fun hs => ?_)
  · simp [hp, h.hit]
  · refine (((h.slip hs).sub ((h.den (a.stripe_dom hs) a).mul hj).toOffset).mono
      (max_le le_rfl hr')).congr (Eventually.of_forall fun e => ?_)
    simp only [Function.comp_apply, slip_formula]
    ring

open scoped FastPack

private lemma sees_dq {R : ℝ} {f : TZYQ → 𝓒} {m : ℝ}
    (h : (c.key a x).Sees f m)
    (hR : c.B ≤ R)
    (hcost : ‖a.μ‖ * c.S x.1.1.1 / c.rate a x ≤ R) :
    (c.key a x).Sees (dirDerivWithin univ (0, 1) f) (R * m) := by
  have hr := c.B_pos.trans_le hR
  rw [← Key.dem_zero_label (k := c.key a x) (dirDerivWithin univ (0, 1) f)]
  refine sees_dir 0 (by simpa) (fun _ => (0, 1)) h.reg (h.reg.cd _) EventuallyEq.rfl hr ?_
  intro _ _ _ _ _ _ _ _ _ hp ht hj
  refine ⟨perturb_speed hp ht hj ((inv_le_inv₀ hr c.B_pos).mpr hR) ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hr, mul_comm _ R]
    exact (div_le_iff₀ (c.rate_pos _ _)).mp hcost
  · simp only [map_zero, zero_mul]
    exact (CJetOffset.const _).mono zero_le_one

lemma sees_dq_flat {f : TZYQ → 𝓒} (h : (c.key a x).Sees f 0) :
    (c.key a x).Sees (dirDerivWithin univ (0, 1) f) 0 := by
  simpa only [mul_zero] using sees_dq h (le_max_left ..) (le_max_right ..)

/-- Even at hot points, differentiating an already probe-estimated quantity
(e.g., demodulated coefficient) costs S · ‖Om‖ rather than S. -/
lemma sees_dq_hot {f : TZYQ → 𝓒} {m : ℝ}
    (h : (c.key a x).Sees f m) (hh : c.Hot a x) :
    (c.key a x).Sees (dirDerivWithin univ (0, 1) f) (c.S x.1.1.1 * ‖Om‖ * m) := by
  refine sees_dq h ?_ ?_
  · exact c.B_le.trans ((by tfast : ‖Bc‖ ≤ ‖emissionTimescale‖ * ‖Om‖).trans
      (mul_le_mul_of_nonneg_right (c.emissionTimescale_le_S _) (norm_nonneg _)))
  · rw [hh.μ, norm_one, one_mul, rate, ite_eq_left hh, div_inv_eq_mul]

/-! ## When plain paths suffice -/

/-- Use a speed warp in this case; elsewhere plain probes suffice. -/
def Need (c : Chart) (a : Atlas) (z : TZ) : Prop :=
  ‖z.1‖ = c.S z.1 ∧ c.Z z ≤ ‖a.μ‖ * c.S z.1

private lemma need_hot (hh : c.Hot a x) (hc : c.Good x.1.1.1) :
    c.Need a x.1.1 := by
  refine ⟨(hc.S_eq hh.mode).symm, le_trans ?_ (c.S_le_travel a _)⟩
  rw [Z, hh.mode]
  exact max_le le_rfl ((min_le_right ..).trans hh.bar_z)

lemma Path.of_not_need (h : c.Path x D g u)
    (hc : c.Good x.1.1.1) (hn : ¬ c.Need a x.1.1) :
    c.Probe a x D g u := by
  refine h.exterior (fun hs => ⟨fun hh => hn (need_hot hh hc), ?_⟩)
  rcases le_or_gt (c.Z x.1.1) (‖a.μ‖ * c.S x.1.1.1) with hz | hz
  · rcases max_choice ‖x.1.1.1‖ c.base with ht | ht
    · exact (hn ⟨ht.symm, hz⟩).elim
    · rw [S, ht]
      exact (c.le_length a).trans (c.length_le_width a x)
  · have hw := (le_max_iff.mp (width_Z (c := c) hs)).resolve_left hz.not_ge
    exact hz.le.trans hw

end Chart
end HarmonicTransfer.Memory

end

end OAI.MathematicalPhysics.NavierStokes

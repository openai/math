module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Memory.LaneGeometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.Analysis.AsymptoticField.Ultrametric


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.JetLimit

open Analysis.AsymptoticField Filter Set Topology
open scoped FastPack

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {ι : Type*}
variable {l : Filter ι} {x : X} {f : ι → X → 𝓒} {g : X → 𝓒}

/-- Criterion using small errors in a fixed (possibly very narrow) box. -/
theorem of_rate {D : Set X} {m : ι → ℝ} (hg : RegularAt g x)
    (hD : D ∈ 𝓝 0) (hm : Tendsto m l (𝓝 0))
    (hf : ∀ i, JetBound D (fun y => g y - f i y) x (m i)) :
    JetLimit l x f g := by
  have hr i : RegularAt (f i) x := by simpa using hg.sub (hf i).reg
  refine ⟨hr, hg, fun vs => ?_⟩
  obtain ⟨C, hC⟩ := JetBound.word_bound (Y := 𝓒) hD vs
  have hlim : Tendsto (fun i => C * m i) l (𝓝 0) := by simpa using hm.const_mul C
  refine squeeze_norm_sub hlim ?_
  intro i
  rw [← hg.cdr.cds_sub (hr i).cdr]
  exact hC (hf i)

end HarmonicTransfer.JetLimit

namespace HarmonicTransfer.Memory

open Analysis.AsymptoticField Filter Set Topology
open scoped FastPack

section High

/-!
## Speed primitive for high labels

Repeated integration by parts. The inverse phase derivative on hot
spots is needed with a global extension; we use `shade` as in the
low-label calculation. Away from hot spots the fields vanish to
infinite order under the relevant probes, so the extension doesn't
matter. This avoids cutting around the front and having to integrate
transition terms.

Estimate remainder jets first in narrow directions at the target
point; enough to pass the limit after any given probe.
-/

namespace Chart
variable [Scale] (c : Chart) (a : Atlas) (i : Label)

open Classical in
/-- Reciprocal phase derivative, with cutoff. -/
private def multiplier (y : TZYQ) : 𝓒 :=
  if c.Active a then
    -(cI * Label.ω i)⁻¹ * ((plate y.2 * y.2 / c.den a y.1.1.1 y : 𝓡) : 𝓒)
  else 0

variable {c a i}

private def Through (f : TZYQ → 𝓒) (x : TZY) :=
  Across (fun y p => f (y, p)) x qBand.dom

private lemma Through.reg {f : TZYQ → 𝓒} {x : TZYQ}
    (hf : Through f x.1) (hx : x.2 ∈ qBand.dom) : RegularAt f x := by
  obtain ⟨_, ho, hx', hf⟩ := hf
  exact hf.regAt ((ho.prod qBand.tile.isOpen).mem_nhds ⟨hx', hx⟩)

private lemma multiplier_reg (a : Atlas) (i : Label) {x : TZY}
    (hc : c.Good x.1.1) : Through (c.multiplier a i) x := by
  unfold multiplier
  refine Across.of_mem (c.near x) ?_
  by_cases ha : c.Active a
  · simp only [ite_eq_left ha]
    refine (RegularOn.const _).mul (((regular_plate.after RegularOn.id.snd).mul RegularOn.id.snd).div
      (c.reg_den a _ .id fun _ hy => hy.2)
      (fun y hy => hc.den_ne a (hc.S_eq ha.1).symm hy.1 hy.2)).ofReal
  · simp only [ite_eq_right ha]
    exact .const _

private lemma multiplier_zero {x : TZYQ} (hx : End x.2) :
    c.multiplier a i x = 0 := by
  simp [multiplier, hx.plate_eq]

section Hot
variable {x : TZYQ}

private lemma den_norm (hc : c.Good x.1.1.1) (hh : c.Hot a x) :
    ‖c.den a x.1.1.1 x‖ = c.S x.1.1.1 := by
  rw [hc.norm_den a (hc.S_eq hh.mode).symm hh.dom, hh.μ, norm_one, one_mul]

private lemma den_ne (hc : c.Good x.1.1.1) (hh : c.Hot a x) :
    c.den a x.1.1.1 x ≠ 0 :=
  norm_pos_iff.mp (by rw [den_norm hc hh]; exact c.S_pos _)

private lemma sees_multiplier (hi : ¬ Label.low i)
    (hc : c.Good x.1.1.1) (hh : c.Hot a x) :
    (c.key a x).Sees (c.multiplier a i) (c.S x.1.1.1)⁻¹ := by
  refine .of_probe ((multiplier_reg a i hc).reg hh.dom) ?_
  intro E _ _ _ _ _ _ D g u _ hg
  have hd : JetBound D (fun e => c.den a (g e).1.1.1 (g e)) u (c.S x.1.1.1) := by
    have hb : JetBound D (c.branch a x ∘ g) u ‖emissionTimescale‖ :=
      ((hg.hot hh).mono (by tfast)).cjet (by simpa [hg.hit] using hh.norm_b)
    simp only [den, hh.μ, one_mul]
    exact (hg.jet_t.add (hb.congr (hh.shade.comp_tendsto hg.tendsto))).mono
      (max_le le_rfl (c.emissionTimescale_le_S _))
  have hi' : ‖-(cI * Label.ω i)⁻¹‖ ≤ 1 := by
    simpa [norm_mul] using inv_le_one_of_one_le₀ (Label.le_norm_ω hi)
  have hj := (JetBound.const_of hi').mul
    (((hg.jet_q hh.dom).mul (hd.inv (by simpa [hg.hit] using den_ne hc hh)
      (by simpa [hg.hit] using (den_norm hc hh).ge))).ofReal)
  rw [one_mul, one_mul] at hj
  refine hj.congr ?_
  filter_upwards [hg.tendsto.eventually
    (continuous_snd.continuousAt.eventually (plate_one hh.stripe))] with e he
  rw [multiplier, ite_eq_left hh.active, he, one_mul, div_eq_mul_inv]

private lemma phase_deriv (hh : c.Hot a x) :
    ∀ᶠ y in 𝓝 x, dirDerivWithin univ (0, 1) (c.key a x).phase y * y.2 = -c.den a y.1.1.1 y := by
  rw [c.phase_hot a hh]
  let d := c.bar (a.A x) - a.A x
  have he := hh.branch_mul
  filter_upwards [(c.regularAt_branch a x hh.dom).eventually, he.eventuallyEq_nhds, hh.shade]
    with y hr hy hd
  have ht : Tendsto (fun q => (y.1, q)) (𝓝 y.2) (𝓝 y) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have h := ((hasDerivAt_dirDerivWithin_right hr.diff).mul (hasDerivAt_id _)).unique
    (((hh.active.deriv_A₀ ..).add_const d).congr_of_eventuallyEq (hy.comp_tendsto ht))
  simp only [id, mul_one] at h
  rw [den, hd, hh.μ]
  linear_combination h

private lemma cancel_aux {I w q d k : 𝓒} (hi : I ≠ 0) (hw : w ≠ 0)
    (hd : d ≠ 0) (he : k * q = -d) (z : 𝓒) :
    I * -(w * k) * z * (-(I * w)⁻¹ * (q / d)) = -z := by
  rw [show I * -(w * k) * z * (-(I * w)⁻¹ * (q / d)) =
    (I * w * (I * w)⁻¹) * ((k * q) / d) * z by ring,
    mul_inv_cancel₀ (mul_ne_zero hi hw), he, neg_div, div_self hd]
  ring

private lemma cancel_multiplier (hi : ¬ Label.low i)
    (hc : c.Good x.1.1.1) (hh : c.Hot a x) :
    let d y := wave (-(Label.ω i * (c.key a x).phase y))
    ∀ᶠ y in 𝓝 x, dirDerivWithin univ (0, 1) d y * c.multiplier a i y = -d y := by
  have hr : RegularAt (c.key a x).phase x := (c.key a x).reg
  have hr' : RegularAt (fun y => c.den a y.1.1.1 y) x :=
    ((RegularAt.const _).mul RegularAt.id.fst.fst.fst).add
    ((c.regularAt_branch a x hh.dom).congr hh.shade)
  filter_upwards [phase_deriv hh, hr.eventually,
    continuous_snd.continuousAt.eventually (plate_one hh.stripe),
    hr'.diff.continuousAt.eventually_ne (den_ne hc hh)] with y hy hf hp hny
  rw [multiplier, ite_eq_left hh.active, hp, one_mul]
  have hg := (RegularAt.const (Label.ω i)).mul hf
  rw [hg.neg.cdr.dirDerivWithin_wave, hg.cdr.dirDerivWithin_neg, hf.cdr.dirDerivWithin_const_mul]
  have he := congrArg (algebraMap 𝓡 𝓒) hy
  have hn : (Label.ω i : 𝓒) ≠ 0 := by simp [hi]
  have hd : (c.den a y.1.1.1 y : 𝓒) ≠ 0 := by simp [hny]
  simp only [map_mul, map_neg, map_div₀] at he ⊢
  exact cancel_aux (norm_pos_iff.mp (by simp)) hn hd he _

end Hot

variable (c a i)

/-- Boundary ticket extracted in one integration by parts. -/
private def ticket (f : TZYQ → 𝓒) (y : TZYQ) := c.multiplier a i y * f y

/-- One-step remainder operator. -/
private def rest (f : TZYQ → 𝓒) (y : TZYQ) :=
  f y - dirDerivWithin univ (0, 1) (c.ticket a i f) y

/-- The probe estimate at one point; cost already includes label weight. -/
private abbrev Accept (f : TZYQ → 𝓒) (x : TZYQ) (m : ℝ) :=
  (c.key a x).Sees ((c.key a x).dem i f) m

variable {c a i} {f : TZYQ → 𝓒}

section Point
variable {x : TZYQ} {m : ℝ}

-- IBP cancellation in demodulated form. Demodulated rest is a plain dq of the
-- demodulated ticket (with sign), hence gains Om.
private lemma dem_rest (hi : ¬ Label.low i)
    (hc : c.Good x.1.1.1) (hh : c.Hot a x) (hf : RegularAt f x) :
    (c.key a x).dem i (c.rest a i f) =ᶠ[𝓝 x]
      fun y => -dirDerivWithin univ (0, 1) ((c.key a x).dem i (c.ticket a i f)) y := by
  have ht : RegularAt (c.ticket a i f) x :=
    ((multiplier_reg a i hc).reg hh.dom).mul hf
  filter_upwards [cancel_multiplier hi hc hh, ht.eventually,
    ((c.key a x).reg_demFactor i).eventually] with y he hty hw
  unfold Key.dem
  rw [rest, mul_sub, hw.cdr.dirDerivWithin_mul hty.cdr,
    ticket, ← mul_assoc, he]
  ring

private lemma one_step (hf : c.Accept a i f x m) (hr : RegularAt f x)
    (hi : ¬ Label.low i) (hc : c.Good x.1.1.1)
    (hx : x.2 ∈ qBand.dom) (hz : ¬ c.Hot a x → m = 0) :
    c.Accept a i (c.ticket a i f) x ((c.S x.1.1.1)⁻¹ * m) ∧
    c.Accept a i (c.rest a i f) x (‖Om‖ * m) := by
  by_cases hh : c.Hot a x
  · have ht : c.Accept a i (c.ticket a i f) x _ :=
      ((sees_multiplier hi hc hh).mul hf).congr
        (Eventually.of_forall fun _ => mul_left_comm ..)
    have hj := sees_dq_hot ht hh
    rw [mul_comm _ ‖Om‖, mul_assoc, mul_inv_cancel_left₀ (c.S_pos _).ne'] at hj
    exact ⟨ht, hj.neg.congr (dem_rest hi hc hh hr)⟩
  · simp only [Accept, hz hh, c.dem_cool _ hh, mul_zero] at hf ⊢
    have ht : (c.key a x).Sees (c.ticket a i f) 0 := by
      have hg := (multiplier_reg a i hc).reg hx
      exact .of_probe (hg.mul hf.reg) fun hD hp =>
        Asymptotic.CJet.mul_left_flat (hf.probe hD hp) ((hp.hit ▸ hg).comp hp.reg)
    exact ⟨ht, by simpa only [max_self] using! hf.sub (sees_dq_flat ht)⟩

end Point

/-! ## Through the whole speed interval -/

private def pri (l : 𝓡) (f : TZYQ → 𝓒) (y : TZYQ) :=
  intervalIntegral l y.2 (fun p => f (y.1, p))

variable {x : TZY} {l q : 𝓡}

private lemma Through.ticket
    (hf : Through f x) (hc : c.Good x.1.1) :
    Through (c.ticket a i f) x := by
  obtain ⟨_, ho, hx, hf⟩ := hf
  obtain ⟨_, ho', hx', hg⟩ := multiplier_reg a i hc
  exact ⟨_, ho.inter ho', ⟨hx, hx'⟩, (hg.mono (prod_mono inter_subset_right subset_rfl)).mul
    (hf.mono (prod_mono inter_subset_left subset_rfl))⟩

private lemma Through.rest
    (hf : Through f x) (hc : c.Good x.1.1) :
    Through (c.rest a i f) x := by
  obtain ⟨S, ho, hx, hg⟩ := hf.ticket (a := a) (i := i) hc
  have hoS := ho.prod qBand.tile.isOpen
  have hd : RegularOn (dirDerivWithin univ (0, 1) (c.ticket a i f)) (S ×ˢ qBand.dom) :=
    hg.cds_univ hoS [(0, 1)]
  obtain ⟨_, ho', hx', hf⟩ := hf
  exact ⟨_, ho.inter ho', ⟨hx, hx'⟩, (hf.mono (prod_mono inter_subset_right subset_rfl)).sub
    (hd.mono (prod_mono inter_subset_left subset_rfl))⟩

-- Primitive = ticket + primitive of rest. No ticket at fixed endpoint.
private lemma pri_step (a : Atlas) (i : Label)
    (hf : Through f x) (hc : c.Good x.1.1) (hl : End l) (hq : q ∈ qBand.dom) :
    ∀ᶠ y in 𝓝 (x, q), pri l f y - pri l (c.rest a i f) y = c.ticket a i f y := by
  have hr : Through (c.rest a i f) x := hf.rest hc
  obtain ⟨S, ho, hx, hg⟩ := hf.ticket (a := a) (i := i) hc
  filter_upwards [(ho.prod qBand.tile.isOpen).mem_nhds ⟨hx, hq⟩,
      continuous_fst.continuousAt.eventually (Across.eventually hf),
      continuous_fst.continuousAt.eventually (Across.eventually hr)]
    with y hy h₁ h₂
  have hs := qBand.ordConnected.uIcc_subset hl.dom hy.2
  have hni : NearlyInternalOn (fun p => c.ticket a i f (y.1, p)) (uIcc l y.2) :=
    hg.ni.comp (f := fun p => (y.1, p))
      ((NearlyInternalOn.const y.1).prod .id) (fun _ hp => ⟨hy.1, hs hp⟩)
  rewrite [pri, pri, ← intervalIntegral_sub (h₁.ni.mono hs)
    (h₂.ni.mono hs), intervalIntegral_eq_sub hni]
  · have hzero : c.ticket a i f (y.1, l) = 0 := by
      rw [ticket, multiplier_zero (x := (y.1, l)) hl, zero_mul]
    exact sub_eq_self.mpr hzero
  · intro p hp
    rw [rest, sub_sub_cancel]
    exact (hasDerivAt_dirDerivWithin_right (p := (y.1, p))
      ((hg.regAt ((ho.prod qBand.tile.isOpen).mem_nhds
      (show (y.1, p) ∈ _ from ⟨hy.1, hs hp⟩))).diff)).hasDerivWithinAt

variable {m : 𝓡 → ℝ}

private structure Profile (c : Chart) (a : Atlas) (i : Label)
    (f : TZYQ → 𝓒) (x : TZY) (m : 𝓡 → ℝ) : Prop where
  reg : Through f x
  cool : ∀ p ∈ qBand.dom, ¬ c.Hot a (x, p) → m p = 0
  accepts : ∀ p ∈ qBand.dom, c.Accept a i f (x, p) (m p)

/-- Partial primitive minus remainder primitive after n IBP steps. -/
private def balance (c : Chart) (a : Atlas) (i : Label)
    (l : 𝓡) (f : TZYQ → 𝓒) (n : ℕ) (y : TZYQ) :=
  pri l f y - pri l ((c.rest a i)^[n] f) y

private lemma Profile.iterate (hf : Profile c a i f x m)
    (hi : ¬ Label.low i) (hc : c.Good x.1.1) (n : ℕ) :
    Profile c a i ((c.rest a i)^[n] f) x (fun p => ‖Om‖ ^ n * m p) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    refine ⟨ih.reg.rest hc, ?_, ?_⟩
    · intro p hp hh
      rw [hf.cool p hp hh, mul_zero]
    · intro p hp
      rw [mul_assoc]
      exact (one_step (ih.accepts p hp) (ih.reg.reg hp) hi hc hp (ih.cool p hp)).2

private lemma Profile.balance (hf : Profile c a i f x m)
    (hi : ¬ Label.low i) (hc : c.Good x.1.1) (hl : End l) (hq : q ∈ qBand.dom) (n : ℕ) :
    c.Accept a i (c.balance a i l f n) (x, q) ((c.S x.1.1)⁻¹ * m q) := by
  have hS := inv_nonneg.mpr (c.S_pos x.1.1).le
  have h0 := (hf.accepts q hq).nonneg
  induction n with
  | zero =>
    refine Key.Sees.mono ?_ (mul_nonneg hS h0)
    exact Key.Sees.zero.congr (Eventually.of_forall fun y => by
      rw [Key.dem, Chart.balance, Function.iterate_zero_apply, sub_self, mul_zero])
  | succ n ih =>
    have hg := hf.iterate hi hc n
    have ht := (one_step (hg.accepts q hq) (hg.reg.reg hq) hi hc hq (hg.cool q hq)).1
    have hm := mul_le_of_le_one_left h0
      (pow_le_one₀ (n := n) (norm_nonneg Om) (by tfast))
    refine ((ih.add ht).mono (max_le le_rfl (mul_le_mul_of_nonneg_left hm hS))).congr ?_
    filter_upwards [pri_step a i hg.reg hc hl hq] with y hy
    rw [Key.dem, Key.dem, Key.dem, ← hy, ← mul_add, Chart.balance, Chart.balance,
      Function.iterate_succ_apply', sub_add_sub_cancel]

/-! ## Remainder limit -/

-- Straight thin-box control → jet limit → probe-jet limit.
private lemma thin_mem (c : Chart) {r : ℝ} (hr : 0 < r) : c.thin r ∈ 𝓝 0 :=
  let h {k : ℝ} (hk : 0 < k) : {d : 𝓡 | ‖d‖ ≤ k} ∈ 𝓝 0 :=
    continuous_norm.continuousAt (ge_mem_nhds (by simpa using hk))
  let hK := h (show 0 < ‖K‖⁻¹ by tfast)
  prod_mem_nhds (prod_mem_nhds (prod_mem_nhds hK hK) (h c.y_pos)) (h hr)

variable [Differential] {N : ℝ}

private lemma Profile.crude (hf : Profile c a i f x m)
    (hl : End l) (hq : q ∈ qBand.dom) (hb : Budget l q m N)
    {r : ℝ} (hr : 0 < r) (hs : r * ‖P‖ * c.S x.1.1 ≤ ‖K‖⁻¹) :
    JetBound (c.thin r) (pri l f) (x, q) (max N (r * m q)) := by
  refine Across.endpt hf.reg qBand.tile.isOpen qBand.ordConnected hl.dom hq hb
    (mem_of_mem_nhds (thin_mem c hr)).1 hr.le ?_
  intro p hp
  have hp' := qBand.ordConnected.uIcc_subset hl.dom hq hp
  exact Key.Sees.cjet_cap (hf.accepts p hp') hp' hr.le hs

private lemma Profile.limit (hf : Profile c a i f x m)
    (hi : ¬ Label.low i) (hc : c.Good x.1.1) (hl : End l)
    (hq : q ∈ qBand.dom) (hb : Budget l q m N) :
    JetLimit atTop (x, q) (c.balance a i l f) (pri l f) := by
  let r := ‖K‖⁻¹ / (‖P‖ * c.S x.1.1)
  have hp : 0 < ‖P‖ * c.S x.1.1 := mul_pos (by tfast) (c.S_pos _)
  have hr : 0 < r := div_pos (by tfast) hp
  have hs : r * ‖P‖ * c.S x.1.1 ≤ ‖K‖⁻¹ := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ hp.ne').le
  have ht : Tendsto (fun n : ℕ => ‖Om‖ ^ n * max N (r * m q)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Om) (by tfast)).mul_const
      (max N (r * m q))
  refine JetLimit.of_rate (hf.crude hl hq hb hr hs).reg (thin_mem c hr) ht ?_
  intro n
  have hn : 0 ≤ ‖Om‖ ^ n := by positivity
  rw [mul_max_of_nonneg _ _ hn, mul_left_comm _ r]
  refine ((hf.iterate hi hc n).crude hl hq (hb.const_mul hn) hr hs).congr
    (Eventually.of_forall fun y => sub_sub_cancel ..)

/-- High-label partial primitives pay memory rates at endpoint cost.
`Budget` is used as a crude bound to see the remainder going to zero. -/
private lemma high_partial
    (hf : Profile c a i f x m) (hi : ¬ Label.low i) (hc : c.Good x.1.1)
    (hl : End l) (hq : q ∈ qBand.dom) (hb : Budget l q m N) :
    c.Accept a i (pri l f) (x, q) (c.B⁻¹ * m q) := by
  have hs : c.B ≤ c.S x.1.1 :=
    c.B_le.trans ((by tfast : ‖Bc‖ ≤ ‖emissionTimescale‖).trans (c.emissionTimescale_le_S _))
  refine (Key.sees_limit (hf.limit hi hc hl hq hb)
    (Eventually.of_forall (hf.balance hi hc hl hq))).mono ?_
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (c.S_pos _) c.B_pos).mpr hs) (hf.accepts q hq).nonneg

end Chart

end High

/-! ## Speed primitive for low labels -/

section Low
variable [Scale]
variable {E : Type} {E₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {D : Set E} {u : E} {p : 𝓡}

/-- For tracking the jacobian. Jets in probe at one speed, through one speed
derivative. -/
private structure PairJet (D : Set E) (u : E) (p : 𝓡)
    (f : E → 𝓡 → 𝓡) (m : ℝ) : Prop where
  jet : JetBound D (fun e => f e p) u m
  deriv : JetBound D (fun e => _root_.deriv (f e) p) u m
  diff : ∀ᶠ e in 𝓝 u, DifferentiableAt 𝓡 (f e) p

namespace PairJet
variable {f g : E → 𝓡 → 𝓡} {m n : ℝ}

private lemma mono (hf : PairJet D u p f m) (h : m ≤ n) :
    PairJet D u p f n :=
  ⟨hf.jet.mono h, hf.deriv.mono h, hf.diff⟩

private lemma left {f : E → 𝓡} (hf : JetBound D f u m) :
    PairJet D u p (fun e _ => f e) m := by
  refine ⟨hf, ?_, Eventually.of_forall fun _ => differentiableAt_const _⟩
  simp only [deriv_const']
  exact JetBound.const_of (norm_zero.trans_le hf.nonneg)

private lemma right {f : 𝓡 → 𝓡} {d} (hf : HasDerivAt f d p)
    (h : ‖f p‖ ≤ m) (hd : ‖d‖ ≤ m) :
    PairJet D u p (fun _ => f) m :=
  ⟨JetBound.const_of h, JetBound.const_of (hf.deriv.symm ▸ hd),
    Eventually.of_forall fun _ => hf.differentiableAt⟩

private lemma add (hf : PairJet D u p f m) (hg : PairJet D u p g n) :
    PairJet D u p (fun e q => f e q + g e q) (max m n) :=
  ⟨hf.jet.add hg.jet, (hf.deriv.add hg.deriv).congr
    (hf.diff.mp (hg.diff.mono fun _ hg hf => deriv_add hf hg)),
   hf.diff.mp (hg.diff.mono fun _ hg hf => hf.add hg)⟩

private lemma mul (hf : PairJet D u p f m) (hg : PairJet D u p g n) :
    PairJet D u p (fun e q => f e q * g e q) (m * n) := by
  have hd := (hf.deriv.mul hg.jet).add (hf.jet.mul hg.deriv)
  rw [max_self] at hd
  exact ⟨hf.jet.mul hg.jet, hd.congr
      (hf.diff.mp (hg.diff.mono fun _ hg hf => deriv_mul hf hg)),
    hf.diff.mp (hg.diff.mono fun _ hg hf => hf.mul hg)⟩

private lemma inv (hf : PairJet D u p f m) (hm : 0 < m) (he : ‖f u p‖ = m) :
    PairJet D u p (fun e q => (f e q)⁻¹) m⁻¹ := by
  have h0 := norm_pos_iff.mp (he.trans_gt hm)
  have hev := hf.jet.reg.diff.continuousAt.eventually_ne h0
  have hs := hf.jet.inv h0 he.ge
  refine ⟨hs, ?_, hf.diff.mp (hev.mono fun _ h0 hf => hf.inv h0)⟩
  have hd := ((hf.deriv.neg.mul hs).mul hs)
  rw [mul_inv_cancel₀ hm.ne', one_mul] at hd
  refine hd.congr ?_
  filter_upwards [hf.diff, hev] with e he h0
  change _root_.deriv (f e)⁻¹ p = _
  rw [deriv_inv'' he h0, div_eq_mul_inv, sq, mul_inv, mul_assoc]

end PairJet

namespace Chart

variable {c : Chart} {a : Atlas} {x : TZY} {g : E → TZY}

/-- From plain probe `g` to memory probes, at each speed.
Jacobian fits, so warp method of `Budget.warp` applies. -/
private structure Lift (c : Chart) (a : Atlas) (x : TZY)
    (g : E → TZY) (D : Set E) (u : E) (φ : E → 𝓡 → 𝓡) : Prop where
  warp : Warp φ u qBand.dom
  ends : ∀ e {p}, End p → φ e p = p
  jac : ∀ p ∈ qBand.dom, Jac φ D u p
  probe : ∀ p ∈ qBand.dom, c.Probe a (x, p) D (fun e => (g e, φ e p)) u

/-- Horizontal move → speed-coordinate displacement locking slip on stripe. -/
private def shift (c : Chart) (a : Atlas) (x y : TZY) (p : 𝓡) :=
  plate p * (((y.1.2 - x.1.2) + a.lin p * (x.1.1 - y.1.1)) *
    (c.den a y.1.1 (x, p))⁻¹)

section Need
variable (hc : c.Good x.1.1) (hn : c.Need a x.1)
include hc hn

private lemma shift_warp :
    Warp (fun y p => p + c.shift a x y p) x qBand.dom := by
  refine ⟨?_, fun p _ => by simp [shift]⟩
  refine Across.of_mem (c.near x) (RegularOn.id.snd.add
    ((regular_plate.after RegularOn.id.snd).mul (RegularOn.mul ?_ ?_)))
  · unfold Atlas.lin
    fun_prop
  · exact (c.reg_den a _ ((RegularOn.const x).prod RegularOn.id.snd) (fun _ h => h.2)).inv
      (fun _ h => hc.den_ne a hn.1 h.1 h.2)

variable (hg : PositiveOrderJetBound D g u (c.dirY x)) (he : g u = x)
include hg he

private lemma shift_jet (hp : p ∈ qBand.dom) :
    PairJet D u p (fun e => c.shift a x (g e)) c.B⁻¹ := by
  let m := ‖a.μ‖ * c.S x.1.1
  have hm : 0 < m := mul_pos a.norm_μ_pos (c.S_pos _)
  have hm' : c.S x.1.1 ≤ m := c.S_le_travel a _
  have hpath : c.Path (x, p) D (fun e => (g e, p)) u :=
    ⟨Prod.ext he rfl, hg.prod (.const _ (by simp [c.B_pos.le]))⟩
  obtain ⟨d, hd, hd'⟩ := c.shade_deriv a x hp
  have hden : PairJet D u p (fun e q => c.den a (g e).1.1 (x, q)) m :=
    ((PairJet.left ((JetBound.const _).mul hpath.jet_t)).add
      (.right hd ((c.norm_shade a hp).trans (c.emissionTimescale_le_S _)) hd')).mono
        (max_le le_rfl hm')
  have hz := hpath.z.offset
  have ht := hpath.t.offset.neg
  simp only [he, c.inv_ζ] at hz
  simp only [he, c.inv_τ, neg_sub] at ht
  have hl := PairJet.right (D := D) (u := u) (a.deriv_lin p) (a.norm_lin hp) le_rfl
  have hnum := (PairJet.left hz).add (hl.mul (.left ht))
  rw [← mul_div_assoc, max_eq_right (div_le_div_of_nonneg_right hn.2 c.B_pos.le)] at hnum
  refine ((PairJet.right (jet_plate p).reg.diff.hasDerivAt (jet_plate p).norm (deriv_plate p)).mul
    (hnum.mul (hden.inv hm (by rw [he, hc.norm_den a hn.1 hp])))).mono ?_
  change 1 * (m / c.B * m⁻¹) ≤ _
  rw [one_mul, div_mul_eq_mul_div, mul_inv_cancel₀ hm.ne', one_div]

omit hg he in
private lemma slip_eq (hs : p ∈ a.stripe) :
    ∀ᶠ y in 𝓝 x, c.slip a (x, p) (y, p + c.shift a x y p) = c.slip a (x, p) (x, p) := by
  filter_upwards [c.near x] with y hy
  have hd : c.shift a x y p * (c.den a y.1.1 (x, p)) =
      y.1.2 - x.1.2 + a.lin p * (x.1.1 - y.1.1) := by
    have h0 := hc.den_ne a hn.1 hy (x := (x, p)) (a.stripe_dom hs)
    rw [shift, (plate_one hs).self_of_nhds]
    beta_reduce
    rw [one_mul, inv_mul_cancel_right₀ h0]
  unfold den Atlas.lin at hd
  simp only [slip, Atlas.A₀, Atlas.lin]
  linear_combination -hd

private lemma lift_shift :
    c.Lift a x g D u (fun e p => p + c.shift a x (g e) p) where
  warp := ⟨(shift_warp hc hn).reg.comp hg.reg he, fun p hp =>
    he.symm ▸ (shift_warp hc hn).id p hp⟩
  ends e p hp := by rw [shift, hp.plate_eq, zero_mul, add_zero]
  jac p hp := by
    exact (((PairJet.right (hasDerivAt_id' p) (norm_of_mem_qBand hp).le norm_one.le).add
      (shift_jet hc hn hg he hp)).mono
        (max_le le_rfl c.inv_B_le)).deriv
  probe p hp := by
    have hj := (shift_jet hc hn hg he hp).jet
    have h0 : (g u, p + c.shift a x (g u) p) = (x, p) := by simp [he, shift]
    refine Path.of_slip ⟨h0, hg.prod (hj.toOffset.const_add p).toMap⟩ (fun hs => ?_)
    have ht : Tendsto g (𝓝 u) (𝓝 x) := he ▸ hg.reg.diff.continuousAt
    exact ((CJetOffset.const _).mono (c.rate_pos _ _).le).congr
      (ht.eventually (slip_eq hc hn hs))

end Need

private lemma lift_exists (a : Atlas) (hc : c.Good x.1.1)
    (hg : PositiveOrderJetBound D g u (c.dirY x)) (he : g u = x) :
    ∃ φ, c.Lift a x g D u φ := by
  by_cases hn : c.Need a x.1
  · exact ⟨_, lift_shift hc hn hg he⟩
  refine ⟨fun _ p => p,
    ⟨⟨univ, isOpen_univ, trivial, RegularOn.id.snd⟩, fun _ _ => rfl⟩,
    fun _ _ _ => rfl, fun p _ => ?_, fun p _ => ?_⟩
  · unfold Jac
    simp only [deriv_id'']
    exact JetBound.const_of norm_one.le
  · exact Path.of_not_need ⟨Prod.ext he rfl, hg.prod (.const _ (by simp [c.B_pos.le]))⟩ hc hn

variable {f : TZYQ → 𝓒} {m : 𝓡 → ℝ} {n : ℝ} {l q : 𝓡}
    (hf : Across (Function.curry f) x qBand.dom)
    (hj : ∀ p ∈ qBand.dom, (c.key a (x, p)).Sees f (m p))
    (hl : End l) (hb : Budget l q m n)
include hf hj hl hb

-- Primitive up to lifted endpoint.
private lemma lifted [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {φ : E → 𝓡 → 𝓡} (h : c.Lift a x g D u φ)
    (hD : 0 ∈ D) (hq : q ∈ qBand.dom) :
    JetBound D (fun e => intervalIntegral l (φ e q) (fun p => f (g e, p))) u n := by
  have hp := h.probe q hq
  have he : g u = x := congrArg Prod.fst hp.hit
  have hi := qBand.ordConnected.uIcc_subset hl.dom hq
  simpa only [h.ends _ hl] using! hb.warp (B := qBand.tile) qBand.ordConnected
    (hf.comp hp.reg.fst he) h.warp hl.dom hq
    (fun p hp => h.jac p (hi hp))
    (fun p hp => (hj p (hi hp)).probe hD (h.probe p (hi hp)))

private lemma low_complete (hc : c.Good x.1.1) (hq : End q) :
    JetBound (c.dirY x) (fun y => intervalIntegral l q (fun p => f (y, p))) x n := by
  obtain ⟨φ, h⟩ := lift_exists a hc (PositiveOrderJetBound.id (c.dirY_zero x) subset_rfl) rfl
  simpa only [h.ends _ hq] using lifted hf hj hl hb h (c.dirY_zero x) hq.dom

-- Primitive up to any endpoint via straight correction.
private lemma low_partial (hc : c.Good x.1.1) (hq : q ∈ qBand.dom)
    (hr : RegularAt (pri l f) (x, q)) :
    (c.key a (x, q)).Sees (pri l f) (max n (c.B⁻¹ * m q)) := by
  refine .of_probe hr ?_
  intro G _ _ _ _ _ _ D g u hD hg
  have he : (g u).1 = x := congrArg Prod.fst hg.hit
  obtain ⟨φ, h⟩ := lift_exists a hc hg.map.fst he
  have hp := h.probe q hq
  exact (hf.comp hg.reg.fst he).correct qBand.tile.isOpen qBand.ordConnected hl.dom
    (lifted hf hj hl hb h hD hq) (hg.hit.symm ▸ hq)
    (congrArg Prod.snd (hp.hit.trans hg.hit.symm))
    hp.q hg.q (fun t ht => (hj q hq).probe hD (hp.interpolate hg ht))

end Chart

end Low

/-! ## Assembly -/

open Packet

section

variable [Scale] {c : Chart} {a : Atlas} {x : TZY} {b : Tile TZ} [CellCap b]
  {f : b.Qpkt} {m : 𝓡 → ℝ} {n : ℝ} {q : 𝓡}
  (hc : c.Good x.1.1)
  (hf : ∀ p ∈ qBand.dom, Pays (c.key a (x, p)) f (m p))

include hf

private lemma q_across (i : Label) : Across (fun y p => f i (y, p)) x qBand.dom :=
  ⟨_, b.ySlab.isOpen, (hf _ qBand.lo_mem).mem.1, (f i).reg⟩

private lemma sees_low {i : Label} (hi : Label.low i) (p : 𝓡) (hp : p ∈ qBand.dom) :
    (c.key a (x, p)).Sees (f i) (m p) := by
  simpa only [Key.dem_low hi, c.weight_low _ _ _ hi, mul_one] using (hf p hp).sees i

variable [Differential]
include hc

private lemma partial_estimate {l} (hl : End l) (hq : q ∈ qBand.dom)
    (hb : Budget l q m n) {g : b.Qpkt}
    (hg : ∀ i y, y ∈ b.ySlab.dom → ∀ p ∈ qBand.dom,
      g i (y, p) = intervalIntegral l p (fun p => f i (y, p))) :
    Pays (c.key a (x, q)) g (max n (c.B⁻¹ * m q)) := by
  have hx := (hf q hq).mem
  refine ⟨hx, fun i => ?_⟩
  have he : ⇑(g i) =ᶠ[𝓝 (x, q)] fun y => intervalIntegral l y.2 (fun p => f i (y.1, p)) := by
    filter_upwards [b.qSlab.isOpen.mem_nhds hx] with y hy using hg i y.1 hy.1 y.2 hy.2
  by_cases hi : Label.low i
  · rw [Key.dem_low hi, c.weight_low _ _ _ hi, mul_one]
    have hr := ((g i).jet hx).reg.congr he.symm
    exact (Chart.low_partial (q_across hf i) (sees_low hf hi) hl hb hc hq hr).congr he
  · let mw p := m p * (c.key a (x, p)).weight.w i
    have hf' : Chart.Profile c a i (f i) x mw :=
      ⟨q_across hf i, fun p _ hh => by simp [mw, c.weight_cool _ hh, LWeight.low, hi],
        fun p hp => (hf p hp).sees i⟩
    have hb' : Budget l q mw n := hb.of_le fun p hp => mul_le_of_le_one_right
      (hf p (qBand.ordConnected.uIcc_subset hl.dom hq hp)).nonneg
      ((c.key a (x, p)).weight.le i)
    have hp := Chart.high_partial hf' hi hc hl hq hb'
    simp only [mw, ← mul_assoc] at hp
    refine (hp.mono (mul_le_mul_of_nonneg_right (le_max_right ..)
      ((c.key a (x, q)).weight.nonneg i))).congr ?_
    exact EventuallyEq.rfl.mul he

private lemma lo_estimate (hq : q ∈ qBand.dom) (hb : Budget qBand.lo q m n) :
    Pays (c.key a (x, q)) (loQ f) (max n (c.B⁻¹ * m q)) :=
  partial_estimate hc hf (.inl rfl) hq hb fun i y hy p hp => by
    rw [loQ, Pack.map_apply]
    exact b.qBand.prim_apply _ hy hp

private lemma hi_estimate (hq : q ∈ qBand.dom) (hb : Budget q qBand.hi m n) :
    Pays (c.key a (x, q)) (hiQ f) (max n (c.B⁻¹ * m q)) := by
  rw [← neg_neg (hiQ f)]
  refine (partial_estimate hc hf (.inr rfl) hq hb.symm ?_).neg
  intro i y hy p hp
  rw [hiQ, Pack.neg_apply, Pack.map_apply, TrigonometricField.neg_apply, b.qBand.upper_apply _ hy hp]
  exact (intervalIntegral_symm (b.qBand.ni_interval _ hy hp b.qBand.hi_mem)).symm

private lemma complete_estimate (hb : Budget qBand.lo qBand.hi m n) :
    Pays (c.boxY x) (intQ f) n := by
  have hx := (hf _ qBand.lo_mem).mem.1
  refine .box hx (fun i => ?_)
  have he : ⇑(intQ f i) =ᶠ[𝓝 x] fun y =>
      intervalIntegral qBand.lo qBand.hi (fun p => f i (y, p)) := by
    filter_upwards [b.ySlab.isOpen.mem_nhds hx] with y hy
    rw [intQ, Pack.map_apply]
    exact b.qBand.total_apply _ hy
  split
  · rename_i hi
    exact (Chart.low_complete (q_across hf i) (sees_low hf hi)
      (.inl rfl) hb hc (.inr rfl)).congr he
  · rename_i hi
    -- At fixed end, even memory bound implies zero plain jets.
    have hoff : qBand.hi ∉ a.stripe := fun hp =>
      (show (399/100 : 𝓡) < 4 by norm_num).not_ge (a.interior hp).2
    have hj := ((lo_estimate hc hf qBand.hi_mem hb).off_stripe hoff).cjet (c.dirQ_zero _) i
    rw [ite_eq_right hi] at hj
    refine (hj.comp (f := fun y => (y, qBand.hi))
      ((PositiveOrderJetBound.id (c.dirY_zero x) subset_rfl).prod
      (.const _ (by simp [c.B_pos.le])))).congr (he.trans ?_)
    filter_upwards [b.ySlab.isOpen.mem_nhds hx] with y hy
    rw [loQ, Pack.map_apply]
    exact (b.qBand.prim_apply _ hy b.qBand.hi_mem).symm

end

public theorem lanePrimitive [Differential] : LanePrimitive where
  intQ_budget hc hf := complete_estimate hc hf
  loQ_budget hc hf _ hq := lo_estimate hc hf hq
  hiQ_budget hc hf _ hq := hi_estimate hc hf hq

public theorem theory [Differential] [LanePrimitive] [Retarded] : Theory where

end HarmonicTransfer.Memory

end

end OAI.MathematicalPhysics.NavierStokes

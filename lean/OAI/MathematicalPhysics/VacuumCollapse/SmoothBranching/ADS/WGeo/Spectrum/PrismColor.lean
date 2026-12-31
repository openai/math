module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum.PrismLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Tap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.ProbeAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismPrelude

/-!
# Displacement and ray readings in a prism

We have muted first-order coefficients, by the vacuum delay identity.
The tilted pencil's second order action generates our model for the
displacement. Likewise study the test obtained by varying in a second
vacuum mode (keeping gauges and tilt fixed); its response gives a model
for the full-cycle ray reading. These two models are called the velocity
and signal below; they are already scaled to match the displacement and
reading, and the test has an overall normalizing factor M^0.01.

Verify regularity hypotheses and model estimates using the quantitative
Taylor theorem. For this one needs coefficients with piecewise extension
bounds: these follow from disk bounds via the theory of doubling.
Also evaluate the signal exactly, by polarization. Then transfer both
conclusions to the dressed metric, which differs only by a centrifugal
term.

To pass through the lens we use general local logic (`Portal`). This
is about the double; verify hypotheses, in particular repeatability,
using estimates on the disk (`Glass`, `Reuse`) and the gauge bridge.
A variant will also be used when repeatability is approximate and
localized. End with cycle estimates in the image and reverse image.
These estimates are then used on a lab observation, via an
intermediate metric: see last section. Provides `WindowTheory`
and also the full yard estimate of the Loop contract.

Scales used below:

* coefficients and column data through piecewise third order:
  exponent -0.001; use -0.0015 for the Taylor theorem.
* metric perturbations and gauges: exponent 0.495 on disk (through
  20 derivatives), typically need 0.48 on double.
* return estimate: exponent 1.43 error (Taylor, dress, lens).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open SmoothBranching.Extensions

open Ultra Ray

open _root_.Set _root_.Filter _root_.Matrix
open scoped Real _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Wave Wave.WStable

/-! ## Piecewise bounds -/

lemma real_cover_jet {f : Metric} {r : ℝ} (hf : Coated f r)
    {x : Raw} (hx : x.2 ≠ 0) (hl : 1/2 ≤ rad x.2) (hu : rad x.2 ≤ 2) :
    JetOK 2 (lift f) x r := by
  have : ∃ s : Sense, x ∈ faceSide s := by
    rcases le_total 0 (ESU.z (project x)) with h|h
    · exact ⟨.pos,(faceSide_mem hx _).mpr (mul_nonneg zero_le_one h)⟩
    · exact ⟨.neg,(faceSide_mem hx _).mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr zero_le_one) h)⟩
  obtain ⟨s,hs⟩ := this
  obtain ⟨g,hg,hb,he⟩ := hf.cover s
  have : JetOK 2 (lift g) x r := ⟨(hg.cd x hx).of_le (by decide),
    (jnorm_mono (by decide : 2 ≤ 3)).trans (hb _ hl hu)⟩
  exact this.on (uniqueDiff_faceSide _) hs (hf.cd x hx)
    (fun y hy => he _ ((faceSide_mem hy.2 _).mp hy))

section

variable [Request] [Design] [Scene]

/-- Bounds via smooth covers. -/
def Cloth (e : ℝ) (f : Hy Metric) : Prop :=
  ∃ r : Hy ℝ, Size e r ∧ Ev (Coated f r)

namespace Cloth

variable {f g : Hy Metric} {e b : ℝ}

lemma mono (hf : Cloth e f) (h : b ≤ e) : Cloth b f :=
  let ⟨r,hr,hf⟩ := hf
  ⟨r,hr.mono h,hf⟩

lemma coated (hf : Cloth e f) (h : b < e) : Ev (Coated f (μ b)) := by
  obtain ⟨r,hr,hf⟩ := hf
  filter_upwards [hr.le h,hf] with i hr hf
  exact hf.mono ((le_abs_self _).trans hr)

lemma coeff (hf : Cloth e f) : Ev (Coeff f) :=
  let ⟨_,_,hf⟩ := hf
  hf.mono fun h => h.toCoeff

lemma zero : Cloth e 0 :=
  ⟨0,.zero,.of_forall (fun {_} => .zero le_rfl)⟩

lemma add (hf : Cloth e f) (hg : Cloth e g) : Cloth e (f+g) :=
  let ⟨_,hr,hf⟩ := hf
  let ⟨_,hs,hg⟩ := hg
  ⟨_,hr.add hs,(hf.and hg).mono (fun h => h.1.add h.2)⟩

lemma smul (hf : Cloth e f) {a : Hy ℝ} (ha : Size b a) : Cloth (b+e) (a • f) :=
  let ⟨_,hr,hf⟩ := hf
  ⟨_,ha.norm.mul hr,hf.mono (fun h => h.smul _)⟩

lemma soft (hf : Cloth e f) : Soft 2 e f := by
  obtain ⟨_,hr,hf⟩ := hf
  intro x hx
  refine ⟨_,hr,?_⟩
  filter_upwards [hf,hx.ne,hx] with i hf hn hx
  exact real_cover_jet hf hn hx.1 hx.2

end Cloth

/-! ## Controls -/

namespace Gentle

variable {E : Type*} [NormedAddCommGroup E] {F G : Hy (ℝ → Point → E)} {e b : ℝ}

lemma mono (h : Gentle e F) (hbe : b ≤ e) : Gentle b F where
  size := fun t _ hp => (h.size t hp).mono hbe
  vary hp ht hx := (h.vary hp ht hx).mono (by gcongr)
  period := h.period

lemma sub (h : Gentle e F) (g : Gentle e G) : Gentle e (F-G) where
  size := fun t _ hp => (h.size t hp).sub (g.size t hp)
  vary hp ht hx := ((h.vary hp ht hx).sub (g.vary hp ht hx)).congr
    (.of_forall fun {_} => sub_sub_sub_comm ..)
  period := fun t _ hp => ((h.period t hp).and (g.period t hp)).mono fun h =>
    congrArg₂ (· - ·) h.1 h.2

lemma smul [NormedSpace ℝ E] (h : Gentle e F) {a : Hy ℝ} (ha : Size b a) :
    Gentle (b+e) (a • F) where
  size := fun t _ hp => ha.smul (h.size t hp)
  vary hp ht hx := by
    rw [add_assoc]
    exact (ha.smul (h.vary hp ht hx)).congr (.of_forall fun {_} => smul_sub ..)
  period := fun t _ hp => (h.period t hp).mono fun h => congrArg (a • ·) h

lemma of_control
    (hc : ∀ r s : ℝ, 0 < r → Ev (Control F (Icc r s) (μ e)))
    (he : Ev (∀ p : Point, p.2 ≠ 0 → Function.Periodic (F · p) (2*π))) :
    Gentle e F := by
  constructor
  · intro t p hp
    obtain ⟨r,s,hr,hb⟩ := hp.band
    apply Size.of_le
    filter_upwards [hc r s hr,hb] with i h hb
    exact h.norm t hb.p
  · intro t u p q hp ht hx
    obtain ⟨r,s,hr,hb⟩ := hp.bands (hp.change hx.symm (by norm_num))
    apply ((Size.power e).mul (ht.norm.add hx.norm)).above
    filter_upwards [hc r s hr,hb] with i h hb
    rw [pack_dist,← Prod.dist_eq]
    exact h.lip _ _ hb.1.p hb.2.p
  · intro t p hp
    exact (he.and hp.ne).mono fun h => h.1 p h.2 t

end Gentle

/-! ## Quantitative Taylor estimates in scale notation -/

/-- The exponent for coefficients. -/
def tone : ℝ := -0.001

/-- The exponent of the return law bound parameter. -/
def margin : ℝ := -0.0015

/-- Normalizing scale exponent for tests. -/
def testTone : ℝ := 0.01

omit [Request] [Design] [Scene] in
lemma ctrl_mono {E : Type*} [NormedAddCommGroup E] {F : ℝ → Point → E} {I : Set ℝ}
    {C D : ℝ} (h : Control F I C) (hle : C ≤ D) : Control F I D :=
  ⟨fun t _ hp => (h.norm t hp).trans hle,
   fun t u _ _ hp hq => (h.lip t u hp hq).trans
     (mul_le_mul_of_nonneg_right hle (by positivity))⟩

omit [Request] [Design] [Scene] in
lemma margin_ok : margin < tone := by norm_num [margin,tone]

structure Ink (f : Hy Metric) : Prop where
  cloth : Cloth tone f
  muted : Ev (Muted f)

namespace Ink

variable {f g j k : Hy Metric} (hf : Ink f) (hg : Cloth tone g)

include hf in
lemma add [FlowTheory] (hj : Ink j) : Ink (f+j) := by
  refine ⟨hf.cloth.add hj.cloth,?_⟩
  filter_upwards [hf.muted,hj.muted,hf.cloth.coeff,hj.cloth.coeff] with i hf hj hg hk
  exact hf.add hj hg hk

variable [TaylorTheory]
include hf hg

lemma law (r s : ℝ) (hr : 0 < r) :
    ∃ C δ : ℝ, 0 < δ ∧ Ev (ReturnLaw f g (Icc r s) C δ (μ margin)) := by
  obtain ⟨C,δ,_,hd,h⟩ := TaylorTheory.quantitative r s hr
  refine ⟨C,δ,hd,?_⟩
  filter_upwards [hf.cloth.coated margin_ok,hg.coated margin_ok,hf.muted] with i hf hg hm
  exact h _ (μ_zero ▸ μ_antitone (by norm_num [margin])) hf hg hm

lemma control (r s : ℝ) (hr : 0 < r) :
    Ev (Control (delay2 f g) (Icc r s) (μ (-0.004)) ∧
      Control (fun t => motion (delay2 f g t)) (Icc r s) (μ (-0.004))) := by
  obtain ⟨C,δ,_,hl⟩ := hf.law hg r s hr
  filter_upwards [hl,μ_gap C (show -0.004 < margin + margin by norm_num [margin])] with i hl he
  rw [μ_add,← sq] at he
  exact ⟨ctrl_mono hl.scalar he.le,ctrl_mono hl.velocity he.le⟩

lemma gentle [FlowTheory] : Gentle (-0.004) (delay2 f g) := by
  apply Gentle.of_control (fun r s hr => (hf.control hg r s hr).mono fun h => h.1)
  filter_upwards [hf.cloth.coeff,hg.coeff,hf.muted] with i hf hg hm
  intro p hp t
  have h := delay2_shift hf hg hm t (t+2*π) hp
  rwa [flow_empty_period .pos _ _ hp, empty_good.flow_self _ _ hp] at h

variable {a : Hy ℝ} (ha : Size 0.5 a)
include ha

omit hf hg [TaylorTheory] in
lemma small {δ : ℝ} (hd : 0 < δ) : Ev (|a| * μ margin < δ) :=
  ((ha.norm.mul (.power margin)).tiny (by norm_num [margin])).eventually
    (gt_mem_nhds hd)

lemma step (t : Hy ℝ) :
    Step (pencil f g a) (a^2 • (fun u => motion (delay2 f g u))) 1.43 t := by
  intro p hp
  obtain ⟨r,s,hr,hb⟩ := hp.band
  obtain ⟨C,δ,hd,hl⟩ := hf.law hg r s hr
  have hc := ((ha.norm.mul (.power margin)).pow 3).times C
  refine (hc.above ?_).mono (by norm_num [margin])
  filter_upwards [hl,hb,small ha hd] with i hl hb ha
  rw [move,sub_sub]
  exact hl.loop ha t hb.p

lemma pulse (hj : Ink j) (hk : Cloth tone k) (t : Hy ℝ) :
    Pulse (pencil f g a) (μ testTone • (j + a • k)) ((μ testTone*a) • mixed f j k) t := by
  intro p hp
  obtain ⟨r,s,hr,hb⟩ := hp.band
  obtain ⟨C,δ,hd,hl⟩ := hf.law hg r s hr
  let hR := Size.power margin
  have hv := (((ha.norm.mul hR).pow 2).times C).mul hR
  refine (((Size.power testTone).mul hv).above ?_).mono (by norm_num [margin,testTone])
  filter_upwards [hl,hb,hp.ne,small ha hd,hj.cloth.coated margin_ok,hk.coated margin_ok,hj.muted]
    with i hl hb hp ha hj hk hm
  simp only [Pi.smul_apply,smul_eq_mul,reading_smul]
  rw [mul_assoc _ a,← mul_sub,norm_mul,Real.norm_of_nonneg (pos testTone).le]
  refine mul_le_mul_of_nonneg_left ?_ (pos _).le
  have h := hl.read hj hk ha t (p := p) hb.p
  rwa [hm t p hp,zero_add] at h

omit hg [TaylorTheory] in
lemma test_soft (hk : Cloth tone k) : Soft 1 0 (μ testTone • (f + a • k)) :=
  let h := hf.cloth.add ((hk.smul ha).mono (by norm_num [tone]))
  ((h.smul (.power testTone)).soft.mono (by norm_num [tone,testTone])).order (by decide)

end Ink

namespace Cloth

variable {e : ℝ} {f g : Hy Metric}

lemma congr (hf : Cloth e f) (he : Ev (f=g)) : Cloth e g := by
  obtain ⟨_,hr,hf⟩ := hf
  refine ⟨_,hr,?_⟩
  filter_upwards [hf,he] with i hf he
  rwa [← he]

lemma calm (hg : Cloth e (g-empty)) (he : 0.48 < e) : Calm g := by
  refine hg.soft.calm ?_ he
  filter_upwards [hg.coeff] with i h
  simpa only [sub_add_cancel] using h.toRegular.add empty_good.regular

lemma pencil_sub (hf : Cloth tone f) (hg : Cloth tone g) {a : Hy ℝ} (ha : Size 0.5 a) :
    Cloth 0.499 (pencil f g a - empty) := by
  refine (((hf.smul ha).mono ?_).add ((hg.smul (ha.pow 2)).mono ?_)).congr ?_
  · norm_num [tone]
  · norm_num [tone]
  · apply Ev.of_forall
    intro i
    change _ = empty + a • f + a^2 • g - empty
    rw [add_assoc, add_sub_cancel_left]

end Cloth

end

/-! ## Exact polarization identity -/

lemma coeff_sub {f g : Metric} (hf : Coeff f) (hg : Coeff g) : Coeff (f-g) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using hf.add (hg.smul (-1))

section

variable [SecMetric]

section

variable {v w : GravOsc}

lemma input [Ward.DelayTheory] (hv : Grav.State v) :
    Delay.Input v (line1 v) (line2 v) := by
  rw [line1_eq,line2_eq]
  exact Ward.DelayTheory.input hv

variable [SecNorm] [Ward.MetricTheory] (hv : Grav.State v) (hw : Grav.State w)
include hv hw

lemma polar : line12 v w = line2 (v+w) - line2 w - line2 v := by
  rw [line2_add hv hw,add_sub_cancel_right,add_sub_cancel_left]

variable [Ward.DelayTheory]

lemma even_polar [DoubleTheory] : EvenDisk (line12 v w) := by
  rw [polar hv hw]
  exact ((EvenDisk.of_normal (input (hv.add hw)).snd).sub
    (.of_normal (input hw).snd)).sub (.of_normal (input hv).snd)

variable [OptNorm] [Delay.API]

lemma polar_coeff : Coeff (doubled (line12 v w)) := by
  rw [polar hv hw,doubled_sub,doubled_sub]
  exact coeff_sub (coeff_sub (input (hv.add hw)).snd.coeff (input hw).snd.coeff)
    (input hv).snd.coeff

lemma polarization [FlowTheory] [Delay.SymbolAPI] {Z : Delay.Tw} {t : ℝ} {p : Point}
    (hp : Delay.OnRay Z t p) :
    mixed (doubled (line1 v)) (doubled (line1 w)) (doubled (line12 v w)) t p =
      4*qOpt*(Delay.expect Z v w).re := by
  rw [mixed_eq _ _ (input hv).snd.coeff (polar_coeff hv hw) (input hw).snd.coeff t hp.ne,
    ← doubled_add, ← doubled_add _ (line12 v w), ← doubled_add,
    ← line1_add hv hw, ← line2_add hv hw, (input (hv.add hw)).delay2 hp,
    (input hv).delay2 hp, (input hw).delay2 hp]
  have hv := hv.rapid
  have hw := hw.rapid
  rw [Delay.expect_add Z hv hw (hv.add hw), Delay.expect_add_right Z hv hv hw,
    Delay.expect_add_right Z hw hv hw, ← Delay.expect_conj Z hv hw]
  simp only [Complex.add_re,Complex.conj_re]
  ring

end

/-! ## Prism models -/

variable [OptNorm]

def inkMetric (p : Prism) := pencil (doubled p.k1) p.shifted p.a

def wheelTerm (p : Prism) := p.kick^2 • centrifugal p.d0 p.ω

lemma dress_split [Hyp.RealAPI] [Hyp.API] (p : Prism) :
    doubled p.dress = inkMetric p + wheelTerm p := by
  rw [Prism.dress,Prism.base,doubled_add,doubled_add,doubled_smul,doubled_smul,
    DoubleAux.doubled_tilt, kinetic_smul, centrifugal_smul]
  change _ = (empty + p.a • doubled p.k1 + p.a^2 • p.shifted) + _
  rw [Prism.shifted,smul_add,smul_smul,mul_div_assoc' _ _ π]
  change _ = (_ + (_ + p.kick • _)) + wheelTerm p
  unfold wheelTerm
  abel

def speed (p : Prism) : Velocity := p.a^2 • p.velocity

variable [Request] [Design]

def signal [Moment] (p : Prism) (v : GravOsc) : Signal :=
  (μ testTone*p.a) • mixed (doubled p.k1) (doubled (line1 v)) (doubled (p.cross v))

def pigment [Moment] (p : Prism) (v : GravOsc) : Rep :=
  μ testTone • (line1 v + p.a • p.cross v)

/-! ## Coefficient bounds -/

variable [Scene]

/-- A ready prism (in hyper shorthand). -/
def Active (p : Hy Prism) : Prop := Ev p.Ready

/-- And active observation datum. -/
structure Colored (p : Hy Prism) (v : Hy GravOsc) : Prop where
  active : Active p
  catchable : Ev (∃ col t, p.Caught v col t)

/-- Coefficient bounds on the disk. -/
structure Stock (g : Hy Rep) : Prop where
  even : Ev (EvenDisk g)
  coeff : Ev (Coeff (doubled g))
  bound : Ev (∀ x, 0 ≤ defZ x → jnorm 20 g x ≤ μ tone)

omit [SecMetric] [OptNorm] in
lemma Stock.cloth [DoubleTheory] {g : Hy Rep} (h : Stock g) :
    Cloth tone (doubled g) := by
  obtain ⟨C,hC⟩ := DoubleTheory.bounds 3
  refine ⟨_,(Size.power tone).times C,?_⟩
  filter_upwards [h.even,h.coeff,h.bound] with i he hc hb
  exact ⟨hc,hC.cover he (fun x hx =>
    (jnorm_mono (by decide : 3 ≤ 20)).trans (hb x (DiskChart.tube_iff.mp hx)))⟩

variable {p : Hy Prism} {v : Hy GravOsc}

namespace Active

variable (h : Active p)
include h

lemma ready : Ev p.Ready := h

lemma state : Ev (Grav.State p.wave) := h.ready.mono fun h => h.state

lemma models [Ward.DelayTheory] : Ev p.Models := h.state.mono fun h => input h

lemma d0 : Size tone p.d0 := .of_le (h.ready.mono fun h => h.d0)
lemma axis : Size tone p.ω := .of_le (h.ready.mono fun h => h.omega)

lemma amp : Size 0.5 p.a := by
  apply ((Size.power 0.5).mul_right (.const (√(2*qOpt))⁻¹)).congr
  filter_upwards [h.ready] with i h
  rw [h.a, glow, Real.sqrt_div M_pos.le, Real.sqrt_eq_rpow M,
    show (1:ℝ)/2 = 0.5 by norm_num, div_eq_mul_inv, μ]

lemma kick : Size 1 p.kick := by
  simp only [Prism.kick,mul_div_assoc]
  exact ((h.amp.pow 2).mul_right (.const _)).mono (by norm_num)

lemma spinning :
    Cloth tone (kinetic p.d0 p.ω) ∧ Cloth (-0.002) (centrifugal p.d0 p.ω) := by
  obtain ⟨R,_,hR⟩ := kinetic_bound
  let hb := h.ready.mono fun hp => hR _ (pos tone) _ _ hp.d0 hp.omega
  exact ⟨⟨_,(Size.power tone).mul_right (.const R),hb.mono fun h => h.1⟩,
    ⟨_,(((Size.power tone).pow 2).mul_right (.const R)).mono (by norm_num [tone]),
     hb.mono fun h => h.2⟩⟩

lemma wheel : Cloth 1.9 (wheelTerm p) :=
  (h.spinning.2.smul (h.kick.pow 2)).mono (by norm_num)

variable [DoubleTheory] [Ward.DelayTheory] [Delay.API]

lemma k1 : Stock p.k1 where
  even := h.models.mono fun h => .of_normal h.fst
  coeff := h.models.mono fun h => h.fst.coeff
  bound := h.ready.mono fun h => h.bound1

lemma k2 : Stock p.k2 where
  even := h.models.mono fun h => .of_normal h.snd
  coeff := h.models.mono fun h => h.snd.coeff
  bound := h.ready.mono fun h => h.bound2

lemma shifted : Cloth tone p.shifted :=
  h.k2.cloth.add ((h.spinning.1.smul (.const (2*qOpt/π))).mono (by rw [zero_add]))

lemma ink : Ink (doubled p.k1) :=
  ⟨h.k1.cloth, h.models.mono (fun h => p.muted h)⟩

lemma inkCloth : Cloth 0.499 (inkMetric p - empty) :=
  h.ink.cloth.pencil_sub h.shifted h.amp

lemma calm_ink : Calm (inkMetric p) :=
  h.inkCloth.calm (by norm_num)

/-! ## Ink return and transfer to dress -/

section

variable [TaylorTheory]

lemma control (r s : ℝ) (hr : 0 < r) :
    Ev (Control p.action (Icc r s) (μ (-0.004)) ∧
      Control p.velocity (Icc r s) (μ (-0.004))) :=
  h.ink.control h.shifted r s hr

lemma step_ink (t : Hy ℝ) : Step (inkMetric p) (speed p) 1.43 t :=
  h.ink.step h.shifted h.amp t

variable [FlowTheory]

lemma action_gentle : Gentle (-0.004) p.action := h.ink.gentle h.shifted

lemma velocity_gentle : Gentle (-0.004) p.velocity :=
  .of_control (fun r s hr => (h.control r s hr).mono fun h => h.2)
    (h.models.mono (fun h _ hx => p.velocity_period h hx))

lemma speed_gentle : Gentle 0.96 (speed p) :=
  (h.velocity_gentle.smul (h.amp.pow 2)).mono (by norm_num)

end

variable [Hyp.RealAPI] [Hyp.API]

omit [DoubleTheory] [Ward.DelayTheory] [Delay.API] in
lemma dress_gap : Cloth 1.43 (doubled p.dress - inkMetric p) := by
  apply (h.wheel.mono (by norm_num : (1.43:ℝ) ≤ 1.9)).congr
  exact Ev.of_forall fun {_} => by rw [dress_split,add_sub_cancel_left]

lemma calm_dress : Calm (doubled p.dress) := by
  have hc := (h.dress_gap.mono (by norm_num : (0.499:ℝ) ≤ 1.43)).add h.inkCloth
  exact (hc.congr (.of_forall fun {_} => sub_add_sub_cancel ..)).calm (by norm_num)

lemma twin : Twin (doubled p.dress) (inkMetric p) univ 1.43 :=
  ⟨h.calm_dress, h.calm_ink, by norm_num,
    fun _ => (h.dress_gap.soft (halo _)).order (by decide)⟩

lemma step_dress [FlowTheory] [ShortTheory] [TaylorTheory] (t : Hy ℝ) :
    Step (doubled p.dress) (speed p) 1.43 t :=
  h.twin.step (h.step_ink t) (.of_forall fun {_} => subset_univ _)

end Active

/-! ## The colored test -/

namespace Colored

variable (h : Colored p v)
include h

lemma state : Ev (Grav.State v) :=
  h.catchable.mono fun ⟨_,_,h⟩ => h.state

lemma signal_eval [SecNorm] [Ward.MetricTheory] [Ward.DelayTheory] [Delay.API]
    [FlowTheory] [Delay.SymbolAPI] :
    Ev (∀ (t : ℝ) (x : Point) (Z : Delay.Tw), Delay.OnRay Z t x →
      signal p v t x = μ testTone * p.a * (4*qOpt*(Delay.expect Z p.wave v).re)) :=
  (h.active.state.and h.state).mono fun h _ _ _ hx => congrArg _ (polarization h.1 h.2 hx)

variable [DoubleTheory] [Ward.DelayTheory] [Delay.API]

lemma line : Stock (line1 v) where
  even := h.state.mono fun h => .of_normal (input h).fst
  coeff := h.state.mono fun h => (input h).fst.coeff
  bound := h.catchable.mono fun ⟨_,_,h⟩ => h.bound1

lemma ink : Ink (doubled (line1 v)) :=
  ⟨h.line.cloth, h.state.mono (fun h t _ hx => (input h).delay1 t hx)⟩

variable [SecNorm] [Ward.MetricTheory]

lemma cross : Stock (p.cross v) where
  even := (h.active.state.and h.state).mono fun h => even_polar h.1 h.2
  coeff := (h.active.state.and h.state).mono fun h => polar_coeff h.1 h.2
  bound := h.catchable.mono fun ⟨_,_,h⟩ => h.cross

lemma pigment_soft : Soft 1 0 (doubled (pigment p v)) := by
  simp only [pigment,doubled_smul,doubled_add]
  exact h.ink.test_soft h.active.amp h.cross.cloth

variable [TaylorTheory]

lemma pulse_ink (t : Hy ℝ) : Pulse (inkMetric p) (doubled (pigment p v)) (signal p v) t := by
  simp only [pigment,doubled_smul,doubled_add]
  exact h.active.ink.pulse h.active.shifted h.active.amp h.ink h.cross.cloth t

variable [FlowTheory]

lemma signal_gentle : Gentle 0.48 (signal p v) :=
  let hg := (h.active.ink.add h.ink).gentle h.cross.cloth
  let hg := (hg.sub (h.active.ink.gentle .zero)).sub (h.ink.gentle .zero)
  (hg.smul ((Size.power testTone).mul h.active.amp)).mono (by norm_num [testTone])

lemma signal_shift : Ev (∀ (t u : ℝ) (x : Point), x.2 ≠ 0 →
    signal p v u (flow empty .pos t u x) = signal p v t x) := by
  filter_upwards [h.active.k1.coeff,h.line.coeff,h.cross.coeff,h.active.ink.muted,h.ink.muted]
    with i hf hj hk hm hn
  intro t u x hx
  exact congrArg ((μ testTone * p.a) * ·) (mixed_shift hf hj hk hm hn t u hx)

lemma pulse_dress [ShortTheory] [Hyp.RealAPI] [Hyp.API] (t : Hy ℝ) :
    Pulse (doubled p.dress) (doubled (pigment p v)) (signal p v) t :=
  h.active.twin.pulse (by norm_num)
    (h.pigment_soft.continuous.mono fun h _ _ => h.continuousAt)
    h.pigment_soft (fun _ _ => Size.self _) (h.pulse_ink t) (.of_forall fun {_} => subset_univ _)

end Colored

end

/-! ## Estimates on the disk

We work with jets of pullbacks. The zeroth-order values of a change
of coordinates on the disk need not be bounded (because of time); to
postcompose, we often only need bounds on its positive jets, expressed
by subtracting a constant. On pulling tensors, we can exploit pointwise
linearity.
-/

variable [Request] [Design] [Scene] {e : ℝ} {n : ℕ}

namespace Jet

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f u : Hy (E → F)} {x : Hy E}

lemma recover (h : Jet n e (u-f) x) (j : Jet n e f x) : Jet n e u x := by
  simpa only [sub_add_cancel] using h.add j

lemma post_all [ProperSpace F] {k : F → G} (h : Jet n 0 f x)
    (hd : ContDiff ℝ n k) : Jet n 0 (k ∘ f) x :=
  let ⟨_,hx⟩ := h.size.limit
  h.post hx hd.contDiffAt

lemma post_diff_all [ProperSpace F] [CompleteSpace G] {k : F → G}
    (h : Jet n 0 f x) (j : Jet n e (u-f) x) (he : 0 < e)
    (hd : ContDiff ℝ ((n:ℕ∞ω)+1) k) : Jet n e (k ∘ u - k ∘ f) x :=
  let ⟨_,hx⟩ := h.size.limit
  h.post_diff j he hx hd.contDiffAt

lemma comp_offset {v : Hy (F → G)} {c : Hy F}
    (j : Jet n e v (f x)) (h : Jet n 0 (fun y => f y - c) x) :
    Jet n e (v ∘ f) x := by
  have k := Jet.shift (z := c) (f := v) (x := f x - c) (by simpa using j)
  have k := Jet.comp (f := fun y => f y - c) (x := x) k h
  simpa only [Function.comp_def,sub_add_cancel] using k

lemma center : Jet n 0 (fun y => y - x) x := by
  simp only [sub_eq_add_neg]
  apply Jet.shift (z := -x) (f := id)
  simp only [add_neg_cancel]
  exact fixed (z := 0) tendsto_const_nhds contDiffAt_id

lemma unshrink (h : Jet n 0 (μ (-e) • f) x) : Jet n e f x := by
  have h := h.smul (.power e)
  simpa only [add_zero,smul_smul,← μ_add,add_neg_cancel,μ_zero,one_smul] using h

lemma map [ProperSpace F] (h : Jet n e f x) (L : F →L[ℝ] G) :
    Jet n e (L ∘ f) x :=
  unshrink ((h.shrink.post_all L.contDiff).congr
    (.of_forall fun {_} => funext fun _ => map_smul L _ _))

lemma pair_diff {g v : Hy (E → G)} (h : Jet n e (f-u) x) (j : Jet n e (g-v) x) :
    Jet n e ((fun y => (f y,g y)) - fun y => (u y,v y)) x :=
  h.pair j

end Jet

open DiskChart

/-- Pointwise tensor pull map. -/
def bind (x : ℝ × Mat 4 4 × Mat 4 4) := x.1 • pull x.2.2 x.2.1

omit [Request] [Design] [Scene] in
lemma cd_bind {k : ℕ∞ω} : ContDiff ℝ k bind := by
  unfold bind pull
  exact contDiff_fst.smul
    ((contDiff_snd.fst.matrix_transpose.matrix_mul contDiff_snd.snd).matrix_mul contDiff_snd.fst)

variable {x : Hy (V 4)}

lemma Jet.bind_tensor {a : Hy (V 4 → ℝ)} {g j : Hy Rep}
    (hg : Jet n e g x) (ha : Jet n 0 a x) (hj : Jet n 0 j x) :
    Jet n e (fun y => a y • pull (g y) (j y)) x := by
  apply unshrink
  refine ((ha.pair (hj.pair hg.shrink)).post_all cd_bind).congr (.of_forall ?_)
  intro i
  funext y
  simp only [Function.comp_apply,bind,Pi.smul_apply,pull_const_smul]
  exact smul_comm ..

omit [Request] [Design] [Scene] in
lemma diskPull_sub (ψ) (a) (f g : Rep) :
    diskPull ψ a (f-g) = diskPull ψ a f - diskPull ψ a g := by
  funext x
  simp only [diskPull,Pi.sub_apply,pull,mul_sub,sub_mul,smul_sub]

omit [Request] [Design] [Scene] in
lemma diskPull_smul (ψ) (a) (c : ℝ) (f : Rep) :
    diskPull ψ a (c • f) = c • diskPull ψ a f := by
  funext x
  simp only [diskPull,Pi.smul_apply,pull_const_smul]
  rw [smul_comm]

abbrev OnDisk (x : Hy (V 4)) : Prop := Ev (x ∈ tube)

def middle (x y : V 4) : V 4 := y - tx (x 0) 0

omit [Request] [Design] [Scene] in
lemma sp_middle (x y : V 4) : sp (middle x y) = sp y := by
  rw [middle,sp_sub,sp_tx,sub_zero]

omit [Request] [Design] [Scene] in
lemma bg_middle (x y : V 4) : bg (middle x y) = bg y := by
  simp only [bg,sp_middle]

lemma middle_jet (hx : OnDisk x) : Jet n 0 (middle x) x := by
  have hs : Size 0 (middle x x) := by
    refine .of_bound 1 (hx.mono ?_)
    intro i hx
    rw [← tx_sp (middle x x),norm_tx,sp_middle,middle,Pi.sub_apply,tx_zero,sub_self,norm_zero]
    exact max_le zero_le_one ((norm_le_rad _).trans (tube_rad.mp hx))
  refine (Jet.center.add (Jet.const hs)).congr (.of_forall ?_)
  intro i
  funext y
  exact sub_add_sub_cancel y x _

lemma bg_jet (hx : OnDisk x) : Jet n 0 bg x :=
  ((middle_jet hx).post_all cd_bg).congr (.of_forall fun {_} => funext (bg_middle x))

/-- A disk tensor with doubleable data and jet bounds to order 20. -/
structure Dyed (e : ℝ) (g : Hy Rep) : Prop where
  even : Ev (EvenDisk g)
  jet {x : Hy (V 4)} (hx : OnDisk x) : Jet 20 e g x

variable {g f : Hy Rep} {b : ℝ}

namespace Dyed

lemma mono (h : Dyed e g) (hle : b ≤ e) : Dyed b g :=
  ⟨h.even,fun hx => (h.jet hx).mono hle⟩

lemma add (h : Dyed e g) (j : Dyed e f) : Dyed e (g+f) :=
  ⟨(h.even.and j.even).mono fun h => h.1.add h.2,
    fun hx => (h.jet hx).add (j.jet hx)⟩

lemma sub (h : Dyed e g) (j : Dyed e f) : Dyed e (g-f) :=
  ⟨(h.even.and j.even).mono fun h => h.1.sub h.2,
    fun hx => (h.jet hx).sub (j.jet hx)⟩

lemma smul (h : Dyed e g) {a : Hy ℝ} (ha : Size b a) : Dyed (b+e) (a • g) :=
  ⟨h.even.mono fun h => h.smul _,fun hx => (h.jet hx).smul ha⟩

lemma bound (h : Dyed e g) (hlt : b < e) :
    Ev (∀ x ∈ tube, jnorm 20 g x ≤ μ b) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  exact ((h.jet hx).norm.le hlt).mono fun h => (le_abs_self _).trans h

end Dyed

omit [Request] [Design] [Scene] in
lemma on_fold (p : Hy ESU) : OnDisk (foldDisk p) := .of_forall fun {_} => foldDisk_mem _

lemma double_jet [DoubleTheory] {z : Hy Raw} (hn : n ≤ 2)
    (hg : Ev (EvenDisk g)) (hz : Halo z)
    (hx : Jet n e g (foldDisk (project z))) : Jet n e (lift (doubled g)) z := by
  obtain ⟨C,hC⟩ := DoubleTheory.bounds n
  refine ⟨_,hx.norm.times C,?_⟩
  have hle : (n:ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  filter_upwards [hg,hz,hz.ne] with i hg hz hne
  exact ⟨(hg.lift.cd z hne).of_le hle,hC.jet hn hg z hz⟩

lemma Dyed.soft [DoubleTheory] (h : Dyed e g) : Soft 2 e (doubled g) :=
  fun _ hz => double_jet le_rfl h.even hz ((h.jet (on_fold _)).order (by decide))

lemma Stock.dyed (h : Stock g) : Dyed tone g := by
  refine ⟨h.even,?_⟩
  intro x hx
  refine ⟨_,.power tone,?_⟩
  filter_upwards [h.even,h.bound,hx] with i he hb hx
  exact ⟨(he.toHalfDisk.cd hx).of_le (by decide),hb x (tube_iff.mp hx)⟩

/-- Exponent used for closeness of metrics and gauges. -/
def tint : ℝ := 0.495

omit [Request] [Design] [Scene] in
lemma tint_pos : 0 < tint := by norm_num [tint]

def Pale (g : Hy Rep) : Prop := Dyed tint (g-bg)

namespace Pale

variable (h : Pale g)
include h

lemma sub : Dyed tint (g-bg) := h

variable [DoubleTheory]

lemma even : Ev (EvenDisk g) :=
  h.sub.even.mono fun h => by simpa using h.add even_bg

lemma regular : Ev (Metric.Regular (doubled g) 2) :=
  h.even.mono fun h => h.lift

lemma mild (he : e < tint) : Ev (Mild (doubled g) (μ e)) := by
  have hs := h.sub.soft
  simp only [doubled_sub_bg] at hs
  exact hs.mild h.regular tint_pos he

lemma calm : Calm (doubled g) := h.mild (by norm_num [tint])

end Pale

/-! ## Pale gauges -/

/-- Small disk change including metric multiplier. -/
structure Glass (ψ : Hy (V 4 → V 4)) (a : Hy (V 4 → ℝ)) : Prop where
  even : Ev (EvenMap ψ)
  factor : Ev (EvenFactor a)
  error (x : Hy (V 4)) : Jet 21 tint (ψ-id) x
  scalar (x : Hy (V 4)) : Jet 20 tint (a-1) x

lemma Jet.jac {ψ : Hy (V 4 → V 4)} (h : Jet (n+1) e ψ x) :
    Jet n e (jacmat ψ) x :=
  let ⟨_,hs,h⟩ := h
  ⟨_,hs,h.mono fun h => Panel.jac_jet h⟩

namespace Glass

variable {ψ : Hy (V 4 → V 4)} {a : Hy (V 4 → ℝ)}
  (h : Glass ψ a)
include h

lemma jac_error (x : Hy (V 4)) : Jet 20 tint (jacmat ψ - 1) x := by
  apply (h.error x).jac.congr
  filter_upwards [h.even] with i hp
  funext y
  rw [Panel.jac_sub (hp.smooth.differentiable (by decide) y) differentiableAt_id,
    jacmat_id]
  rfl

lemma jac (x : Hy (V 4)) : Jet 20 0 (jacmat ψ) x :=
  ((h.jac_error x).mono tint_pos.le).recover (.const (.const _))

lemma coef (x : Hy (V 4)) : Jet 20 0 a x :=
  ((h.scalar x).mono tint_pos.le).recover (.const (.const _))

lemma mem (hx : OnDisk x) : OnDisk (ψ x) :=
  (h.even.and hx).mono fun h => h.1.toSideMap.mem h.2

lemma offset (x : Hy (V 4)) : Jet 20 0 (fun y => ψ y - x) x :=
  ((((h.error x).mono tint_pos.le).order (by decide)).add Jet.center).congr
    (.of_forall fun {_} => funext fun y => sub_add_sub_cancel (ψ y) y x)

lemma pull_jet (hn : n ≤ 20) (hg : Jet n e g (ψ x)) : Jet n e (diskPull ψ a g) x :=
  (hg.comp_offset ((h.offset x).order hn)).bind_tensor ((h.coef x).order hn) ((h.jac x).order hn)

lemma value (hg : Size e (g (ψ x))) : Size e (diskPull ψ a g x) :=
  ((Jet.const hg).bind_tensor (h.coef x) (h.jac x)).size

lemma compose_bg (hx : OnDisk x) : Jet 20 tint (bg ∘ ψ - bg) x := by
  have j : Jet 20 tint (middle x ∘ ψ - middle x) x := by
    simpa only [Function.comp_def,middle,Pi.sub_def,sub_sub_sub_cancel_right,id_eq] using
      (h.error x).order (by decide : 20 ≤ 21)
  simpa only [Function.comp_def,bg_middle] using
    (middle_jet hx).post_diff_all j tint_pos cd_bg

lemma pull_bg (hx : OnDisk x) : Jet 20 tint (diskPull ψ a bg - bg) x := by
  have hd := (h.scalar x).pair_diff ((h.jac_error x).pair_diff (h.compose_bg hx))
  have hj : Jet 20 0 (fun y => ((1:ℝ),(1:Mat 4 4),bg y)) x :=
    (Jet.const (.const _)).pair ((Jet.const (.const _)).pair (bg_jet hx))
  refine (Jet.post_diff_all hj hd tint_pos cd_bind).congr (.of_forall ?_)
  intro i
  funext y
  simp only [Pi.sub_apply,Function.comp_apply,bind,pull_one,one_smul]
  rfl

variable [GaugeTheory]

lemma pull_even (hg : Ev (EvenDisk g)) : Ev (EvenDisk (diskPull ψ a g)) :=
  (hg.and (h.even.and h.factor)).mono fun h => h.1.pull h.2.1 h.2.2

lemma dyed (hg : Dyed e g) : Dyed e (diskPull ψ a g) :=
  ⟨h.pull_even hg.even,fun hx => h.pull_jet le_rfl (hg.jet (h.mem hx))⟩

lemma pale [DoubleTheory] (hg : Pale g) : Pale (diskPull ψ a g) := by
  have hb : Pale (diskPull ψ a bg) :=
    ⟨(h.pull_even (.of_forall fun {_} => even_bg)).mono (fun he => he.sub even_bg),
     fun hx => h.pull_bg hx⟩
  simpa only [diskPull_sub,sub_add_sub_cancel,Pale] using (h.dyed hg.sub).add hb.sub

end Glass

/-! ## Reversal -/

open Canvas

section
omit [Request] [Design] [Scene]

lemma rev_bg : rev bg = bg := by
  funext x
  simp only [rev,bg,sp_timeFlip,pull,eta,diagonal_transpose,diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> ring

lemma rev_sub (f g : Rep) : rev (f-g) = rev f - rev g := by
  rw [rev_eq,diskPull_sub,← rev_eq,← rev_eq]

lemma rev_smul (a : ℝ) (g : Rep) : rev (a • g) = a • rev g := by
  rw [rev_eq,diskPull_smul,← rev_eq]

lemma on_flip (hx : OnDisk x) : OnDisk (timeFlip x) :=
  hx.mono fun h => side_timeFlip.mem h

end

lemma Jet.reverse (hg : Jet n e g (timeFlip x)) : Jet n e (rev g) x := by
  have hj : Jet n 0 (fun y => timeFlip y - timeFlip x) x :=
    (Jet.center.map (matCL 4 4 (eta 4))).congr
      (.of_forall fun {_} => funext fun y => mulVec_sub (eta 4) y x)
  refine ((hg.comp_offset hj).bind_tensor (.const (.const 1)) (.const (.const (eta 4)))).congr
    (.of_forall fun {_} => funext fun _ => one_smul ℝ _)

lemma rev_value (hg : Size e (g (timeFlip x))) : Size e (rev g x) :=
  (Jet.reverse (x := x) (n := 0) (.const hg)).size

lemma Dyed.reverse [GaugeTheory] (hg : Dyed e g) : Dyed e (rev g) :=
  ⟨hg.even.mono (fun h => h.rev),fun hx => (hg.jet (on_flip hx)).reverse⟩

lemma Pale.reverse [GaugeTheory] (hg : Pale g) : Pale (rev g) := by
  simpa only [rev_sub,rev_bg,Pale] using hg.sub.reverse

/-! ## Tilted background -/

def tilt (x : (ℝ × V 3) × V 4) := Collar.shift x.1.1 x.1.2 x.2

section
omit [Request] [Design] [Scene]

lemma cd_tilt {k : ℕ∞ω} : ContDiff ℝ k tilt := by
  let E := (ℝ × V 3) × V 4
  have hc : ContDiff ℝ k (fun x : E => -(Collar.spin x.1.2 (sp x.2))) := by
    have hw : ContDiff ℝ k (fun x : E => x.1.2) := contDiff_fst.snd
    have hv : ContDiff ℝ k (fun x : E => sp x.2) := contDiff_sp.comp contDiff_snd
    rw [contDiff_pi] at hw hv
    apply ContDiff.neg
    apply contDiff_pi.mpr
    intro i
    unfold Collar.spin
    split_ifs <;> exact ((hw _).mul (hv _)).sub ((hw _).mul (hv _))
  have ht : ContDiff ℝ k (fun x : E => Collar.tilt x.1.1 x.1.2 (sp x.2)) := by
    refine contDiff_matrix.mpr fun i j => ?_
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Collar.tilt,Collar.block,of_apply,Collar.put,Fin.cons_zero,Fin.cons_succ]
    · exact contDiff_const.add contDiff_fst.fst
    · exact contDiff_const
    · exact contDiff_pi.mp hc _
    · exact contDiff_const
  exact (ht.matrix_transpose.matrix_mul (cd_bg.comp contDiff_snd)).matrix_mul ht

lemma tilt_zero (x : V 4) : tilt (0,x) = bg x := by
  have ht (v : V 3) : Collar.tilt 0 0 v = 1 := by
    have hc : Collar.spin 0 v = 0 := funext fun i => by simp [Collar.spin]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Collar.tilt,Collar.block,Collar.put,hc,one_apply,Ne.symm (Fin.succ_ne_zero _)]
  change pull (bg x) (Collar.tilt 0 0 (sp x)) = _
  rw [ht,pull_one]

lemma tilt_middle (d : ℝ) (v : V 3) (x y : V 4) :
    tilt ((d,v),middle x y) = Collar.shift d v y := by
  rw [tilt,middle,sub_eq_add_neg,← tx_neg,neg_zero,tilt_periodic]

end

lemma pale_tilt [DoubleTheory] {d : Hy ℝ} {v : Hy (V 3)}
    (hd : Size tint d) (hv : Size tint v) :
    Pale (Collar.shift d v) := by
  refine ⟨.of_forall (fun {_} => (even_tilt ..).sub even_bg),?_⟩
  intro x hx
  have h₀ : Jet 20 0 (fun y => ((0 : ℝ × V 3), middle x y)) x :=
    (Jet.const .zero).pair (middle_jet hx)
  have hd' : Jet 20 tint ((fun y => ((d,v),middle x y)) - (fun y => (0,middle x y))) x :=
    (Jet.const ((hd.pair hv).pair .zero)).congr
      (.of_forall fun {_} => funext fun _ => Prod.ext (sub_zero _).symm (sub_self _).symm)
  simpa only [Function.comp_def,tilt_zero,bg_middle,tilt_middle] using
    h₀.post_diff_all hd' tint_pos cd_tilt

/-! ## Prism estimates on disk -/

section

lemma transform {a : Hy (V 4 → ℝ)} (ha : Jet n tint (a-1) x)
    {k : ℝ → ℝ} (hk : k 1 = 1) (hd : ContDiffAt ℝ ((n:ℕ∞ω)+1) k 1) :
    Jet n tint ((k ∘ a)-1) x := by
  have hc : Jet (F := ℝ) n 0 1 x := .const (.const _)
  simpa only [Function.comp_def,Pi.one_apply,hk,Pi.one_def] using
    hc.post_diff ha tint_pos tendsto_const_nhds hd

def varnish (p : Prism) (x : V 4) := (p.gain x ^ 2)⁻¹

variable [SecMetric] [OptNorm] {p : Hy Prism} {v : Hy GravOsc}

namespace Active

variable (h : Active p)
include h

lemma glass : Glass p.lens (varnish p) := by
  have hb : Size tint (p.a * μ tone) :=
    (h.amp.mul (.power tone)).mono (by norm_num [tint,tone])
  refine ⟨h.ready.mono (fun h => h.even_lens (pos tone)),
    h.ready.mono (fun h => (h.even_gain (pos tone)).sq.inv), ?_, ?_⟩
  · intro x
    exact ⟨_, hb, h.ready.mono fun h =>
      ⟨(h.smoothLens.sub contDiff_id).contDiffAt.of_le (by decide), h.smallLens x⟩⟩
  · intro x
    have hj : Jet 21 tint (p.gain-1) x :=
      ⟨_, hb, h.ready.mono fun h =>
        ⟨(h.smoothGain.sub contDiff_const).contDiffAt.of_le (by decide), h.smallGain x⟩⟩
    exact transform (hj.order (by decide)) (k := fun a => (a^2)⁻¹)
      (by simp) ((contDiffAt_id.pow 2).inv (by simp))

variable [DoubleTheory] [Ward.DelayTheory] [Delay.API]

lemma pale_dress : Pale p.dress := by
  have hp : Pale p.base :=
    pale_tilt ((h.kick.mul h.d0).mono (by norm_num [tone,tint]))
      ((h.kick.smul h.axis).mono (by norm_num [tone,tint]))
  simp only [Pale,Prism.dress,add_sub_right_comm _ (_ • _) bg]
  exact (hp.sub.add ((h.k1.dyed.smul h.amp).mono (by norm_num [tint,tone]))).add
    ((h.k2.dyed.smul (h.amp.pow 2)).mono (by norm_num [tint,tone]))

lemma pale_image [GaugeTheory] : Pale p.image :=
  h.glass.pale h.pale_dress

end Active

variable [DoubleTheory] [Ward.DelayTheory] [Delay.API]
  [SecNorm] [Ward.MetricTheory]

lemma Colored.dyed (h : Colored p v) : Dyed 0 (pigment p v) :=
  ((h.line.dyed.add ((h.cross.dyed.smul h.active.amp).mono (by norm_num [tone]))).smul
    (.power testTone)).mono (by norm_num [tone,testTone])

end

/-! ## Through the glass

How to make the portal for comparing cycle estimates, given a disk
change. Besides a pale gauge we need it to have a small cycle error
on the one time slice; the source metric, too, must have such an error.
-/

/-- Cycle repeat estimate on one slice. -/
def Repeat (h : Hy Metric) (e : ℝ) (t : Hy ℝ) : Prop :=
  ∀ v : Hy S3, Size e (h (t+2*π,v) - h (t,v))

/-- The gauge analogue, disk data on the same slice. -/
def Reuse (ψ : Hy (V 4 → V 4)) (e : ℝ) (t : Hy ℝ) : Prop :=
  ∀ x : Hy (V 4), Ev (x 0 = t) →
    Size e (jnorm 1 (Panel.disp ψ (2*π) - (ψ-id)) x)

namespace Glass

variable {ψ : Hy (V 4 → V 4)} {a : Hy (V 4 → ℝ)} {t : Hy ℝ}
  (h : Glass ψ a)
include h

lemma small (hn : n ≤ 21) {δ : ℝ} (hd : 0 < δ) :
    Ev (∀ x, jnorm n (ψ-id) x ≤ δ) :=
  ev_forall.mpr fun x => (((h.error x).order hn).norm.tiny tint_pos).eventually (ge_mem_nhds hd)

variable [GaugeTheory]

lemma jump_soft : Soft 1 0.48 (jump (castDiffeo ψ)) := by
  obtain ⟨C,_,hj⟩ := Panel.jump_bound (by decide : 1 ≤ 2)
  intro z hz
  let hd := ((h.error (foldDisk (project z))).order (by decide : 2 ≤ 21)).norm
  refine ⟨_,(hd.times C).mono (by norm_num [tint]),?_⟩
  filter_upwards [h.even,hz,h.small (by decide : 2 ≤ 21) zero_lt_one] with i he hz hs
  exact hj he hz (hs _) le_rfl

lemma jump_repeat (hr : Reuse ψ e t) (v : Hy S3) :
    Size e (jump (castDiffeo ψ) (t+2*π,v) - jump (castDiffeo ψ) (t,v)) := by
  obtain ⟨C,_,hj⟩ := Panel.jump_lip (Nat.zero_le 2) 1
  have hd := hr (foldDisk (t,v)) (.of_forall fun {_} => foldDisk_time _)
  apply (hd.times C).above
  filter_upwards [h.even,h.small (by decide : 1 ≤ 21) zero_lt_one] with i he hs
  have h := (hj he he (2*π) (ann_incl (t,v)) (hs _) (hs _)).norm
  rw [lift_incl,project_incl] at h
  exact h

lemma sensor_match (g f : Hy Rep) :
    Ev (Match (castDiffeo ψ) (doubled (diskPull ψ a g)) (doubled g)
      (doubled (diskPull ψ a f)) (doubled f)) :=
  (h.even.and h.factor).mono fun h x => ⟨_,h.2.cast_pos x,h.1.pull_eq ..,h.1.pull_eq ..⟩

lemma portal [DoubleTheory] [GaugeBridge] (hg : Pale g) (hr : Reuse ψ e t)
    (hs : Repeat (doubled (diskPull ψ a g)) e t) :
    Portal (castDiffeo ψ) (doubled (diskPull ψ a g)) (doubled g) t e := by
  have hc := (h.pale hg).calm
  refine ⟨hc,hg.calm,?_,h.jump_soft,h.jump_repeat hr,hs⟩
  obtain ⟨δ,hd,ho⟩ := EvenMap.oriented_radius
  filter_upwards [h.even,h.factor,h.small (by decide : 1 ≤ 21) hd,hc,
    (μ_tiny (by norm_num : (0:ℝ)<0.48)).eventually (ge_mem_nhds hd)] with i he hf hj hc hd
  exact ho he (fun _ _ => hj _) (fun _ _ => hf.pos _) (hc.mono hd)

end Glass

/-! ## Lens and reversal conclusions -/

omit [Request] [Design] [Scene] in
lemma reversed [GaugeTheory] (g : Hy Rep) :
    Ev (Reversal (doubled (rev g)) (doubled g)) :=
  .of_forall fun {_} => doubled_rev g

variable [SecMetric] [OptNorm] {p : Hy Prism} {v : Hy GravOsc}

lemma Active.reuse (h : Active p) (t : Hy ℝ) : Reuse p.lens e t := by
  intro x _
  apply Size.zero.congr
  filter_upwards [h.ready] with i h
  have hz : Panel.disp p.lens (2*π) = p.lens-id :=
    funext fun x => by simp [Panel.disp,h.stepLens]
  rw [hz,sub_self,jnorm_zero_fun]

variable [Ward.DelayTheory]

lemma Active.period (h : Active p) :
    Ev (∀ x ∈ tube, p.image (x+tx (2*π) 0) = p.image x) :=
  (h.ready.and h.models).mono fun h => h.1.toClear.image_periodic h.2

lemma Active.replay (h : Active p) (t : Hy ℝ) : Repeat (doubled p.image) e t :=
  fun q => Size.zero.congr (h.period.mono fun h =>
    (sub_eq_zero.mpr (doubled_periodic h t q)).symm)

variable [Delay.API] [DoubleTheory] [GaugeTheory]

section
variable [SecNorm] [Ward.MetricTheory]

lemma Colored.dyed_image (h : Colored p v) : Dyed 0 (p.act (pigment p v)) :=
  h.active.glass.dyed h.dyed

end

variable [GaugeBridge]

lemma Active.portal (h : Active p) (t : Hy ℝ) :
    Portal (castDiffeo p.lens) (doubled p.image) (doubled p.dress) t 1.43 :=
  h.glass.portal h.pale_dress (h.reuse t) (h.replay t)

variable [FlowTheory] [ShortTheory] [TaylorTheory] [Hyp.RealAPI] [Hyp.API]

lemma Active.step (h : Active p) (t : Hy ℝ) :
    Step (doubled p.image) (speed p) 1.43 t :=
  (h.portal t).step (by norm_num) (by norm_num) h.speed_gentle h.step_dress

lemma Active.step_reverse (h : Active p) (t : Hy ℝ) :
    Step (doubled (rev p.image)) (velocityBack (speed p)) 1.43 t :=
  step_back h.pale_image.reverse.calm h.pale_image.calm (reversed _)
    (by norm_num) h.speed_gentle h.step t

variable [SecNorm] [Ward.MetricTheory]

lemma Colored.pulse (h : Colored p v) (t : Hy ℝ) :
    Pulse (doubled p.image) (doubled (p.act (pigment p v))) (signal p v) t :=
  (h.active.portal t).pulse (by norm_num) h.signal_gentle
    (h.dyed_image.soft.order (by decide)) h.pigment_soft
    (h.active.glass.sensor_match p.dress (pigment p v)) h.pulse_dress

lemma Colored.pulse_reverse (h : Colored p v) (t : Hy ℝ) :
    Pulse (doubled (rev p.image)) (doubled (rev (p.act (pigment p v)))) (back (signal p v)) t :=
  pulse_back h.active.pale_image.reverse.calm h.active.pale_image.calm (reversed _)
    (reversed _) h.signal_gentle h.pulse t

end

/-!
## From the prism through the yard to the window reading

On the fitted slab, use a third (intermediate) metric between yard and
frozen prism. The intermediate metric is defined on the whole line with
the yard gauge. It matches the (periodic) reverse prism image exactly
through a portal. It also twins the actual yard on our slab.

We transfer the displacement and ray reading estimates in two stages.
This includes passing from the repeatability of the yard to that of the
intermediate metric: one needs the comparison to hold at both ends.
Finally implement the window measurement itself (it is enough to use a
single translated cycle, by a weighted mean-value identity).
-/

open Ultra Ray

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open DiskChart Canvas Wave Wave.WStable

variable [Request] [Design] [Scene]

/-! ## Slab times -/

lemma width_large : Ev (1+2*π ≤ d ^ (-3 : ℝ)) := by
  have hp : 0 < (1+2*π)⁻¹ := by positivity
  filter_upwards [little_one_iff.mpr d_small hp] with i h
  rw [abs_of_pos d_pos, abs_one,mul_one] at h
  rw [Real.rpow_neg d_pos.le, le_inv_comm₀ (by positivity)
    (Real.rpow_pos_of_pos d_pos _)]
  exact (Real.rpow_le_self_of_le_one d_pos.le d_lt_one.le (by norm_num)).trans h

def slab [UIdx] (t : ℝ) : Set ℝ := slit t ∩ {u | |u| ≤ Yard.reach}

lemma slab_cycle [UIdx] {t : ℝ} (hl : |t| ≤ Yard.reach) (hr : |t+2*π| ≤ Yard.reach) :
    uIcc t (t+2*π) ⊆ slab t := by
  rw [uIcc_of_le (le_add_of_nonneg_right Real.two_pi_pos.le)]
  intro u hu
  exact ⟨⟨(sub_le_self _ Real.two_pi_pos.le).trans hu.1, hu.2⟩,
    abs_le.mpr ⟨(abs_le.mp hl).1.trans hu.1,hu.2.trans (abs_le.mp hr).2⟩⟩

variable {t a : Hy ℝ}

lemma slit_inside (ht : Ev (|t| ≤ m ^ (-0.91 : ℝ))) : Ev (slit t ⊆ slab t) := by
  have hb : Ev (M ≤ 1/2) := M_zero.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [ht,hb] with i ht hb
  intro u hu
  have hm := m_lt_M.le.trans hb
  have h₁ : |t| ≤ 1 / m := by
    rw [one_div,← Real.rpow_neg_one]
    exact ht.trans (Real.rpow_le_rpow_of_exponent_ge m_pos (hm.trans (by norm_num)) (by norm_num))
  have h₂ : 2*π ≤ 4 / m :=
    (show 2*π ≤ 8 by linarith only [Real.pi_le_four]).trans
      ((le_div_iff₀ m_pos).mpr (by linarith only [hm]))
  refine ⟨hu,?_⟩
  change |u| ≤ 5/m
  rw [show (5:ℝ) = 1+4 by norm_num,add_div,abs_le,neg_add,← sub_eq_add_neg]
  rw [abs_le] at h₁
  exact ⟨(sub_le_sub h₁.1 h₂).trans hu.1, hu.2.trans (add_le_add h₁.2 h₂)⟩

def Whole (t a : Hy ℝ) : Prop := Ev (uIcc a (a+2*π) ⊆ slab t)

lemma whole_of (ht : Ev (slit t ⊆ slab t)) (ha : Ev (a ∈ Icc (t-2*π) t)) : Whole t a := by
  filter_upwards [ht,ha] with i ht ha
  rw [uIcc_of_le (le_add_of_nonneg_right Real.two_pi_pos.le)]
  exact (Icc_subset_Icc ha.1 (add_le_add_left ha.2 _)).trans ht

lemma Whole.fst (h : Whole t a) : Ev (a ∈ slab t) := Ev.mono h fun h => h left_mem_uIcc

lemma Whole.snd (h : Whole t a) : Ev (a+2*π ∈ slab t) := Ev.mono h fun h => h right_mem_uIcc

/-! ## The yard, its gauge, and cycle repeatability -/

lemma size_doubled [DoubleTheory] {g : Hy Rep} {p : Hy ESU} {e : ℝ}
    (h : Size e (g (foldDisk p))) : Size e (doubled g p) :=
  let ⟨C,hC⟩ := DoubleTheory.bounds 0
  (h.norm.times C).above (.of_forall fun {_} => hC.norm ..)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Hy (V 4 → E)}
  (h : Yard.Small g Yard.reach)

def lap {E : Type*} [NormedAddCommGroup E] (g : V 4 → E) :=
  fun x => g (x+tx (2*π) 0) - g x

include h

lemma small_jet [Sparse] {x : Hy (V 4)} {n : ℕ} (hc : Ev (ContDiffAt ℝ n g x)) :
    Jet n tint g x := by
  obtain ⟨b,hb⟩ := h.bound n
  obtain ⟨N,hN⟩ := exists_nat_gt (200*b)
  refine ⟨_,.power tint,?_⟩
  filter_upwards [hb,hc,Sparse.infinite (q := 600) (by decide) (by decide) N] with i hb hc hs
  refine ⟨hc,(hb x).trans ?_⟩
  rw [μ,M,Real.sqrt_eq_rpow,← Real.rpow_mul d_pos.le,← Real.rpow_add d_pos,
    ← Real.rpow_mul d_pos.le,tint]
  exact Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
    (by linarith only [hN.trans_le (Nat.cast_le.mpr hs)])

lemma small_lap {x : Hy (V 4)} (hx : Ev (|x 0| ≤ Yard.reach)) :
    Size 1.25 (jnorm 1 (lap g) x) :=
  (Size.power 1.25).lower (((h.delta 1).and hx).mono fun h => ⟨jnorm_nonneg .., h.1 x h.2⟩)

end

variable [Yard] [YardOK]

lemma reuse_yard (ha : Ev (|a| ≤ Yard.reach)) : Reuse Yard.psi 1.25 a :=
  fun _ hx => small_lap YardOK.small ((hx.and ha).mono fun h => by rw [h.1]; exact h.2)

lemma repeat_sky [DoubleTheory] (ha : Ev (|a| ≤ Yard.reach)) : Repeat Yard.sky 1.25 a := by
  intro v
  have hd : Size 1.25 (doubled (lap (Yard.g-bg)) (a,v)) := by
    apply size_doubled
    apply (small_lap YardOK.long.small (x := foldDisk (a,v))
      (ha.mono fun h => by rw [foldDisk_time]; exact h)).above
    exact .of_forall fun {_} => norm_le_jnorm ..
  apply hd.congr
  apply Ev.of_forall
  intro i
  change _ = doubled Yard.g (ESU.shift (2*π) (a,v)) - doubled Yard.g (a,v)
  rw [doubled_shift, ← Pi.sub_apply, ← doubled_sub]
  apply congrArg (fun f => doubled f (a,v))
  funext x
  simp only [lap, Pi.sub_apply, bg, sp_add, sp_tx, add_zero]
  rw [sub_sub_sub_cancel_right]

def washer [UIdx] (x : V 4) := Yard.scale x ^ 2

variable [Sparse]

lemma pale_yard [DoubleTheory] : Pale Yard.g := by
  have he : Ev (EvenDisk (Yard.g-bg)) :=
    YardOK.setup.mono fun h => h.long.evenDisk.sub even_bg
  exact ⟨he,fun hx => small_jet YardOK.long.small
    ((he.and hx).mono fun h => (h.1.toHalfDisk.cd h.2).of_le (by decide))⟩

variable [YardPrism]

lemma glass_yard : Glass Yard.psi washer where
  even := YardPrism.even
  factor := YardPrism.factor.mono fun h => h.sq
  error _ := small_jet YardOK.small (YardOK.gauge.mono fun h =>
    (h.smooth.sub contDiff_id).contDiffAt.of_le (by decide))
  scalar _ :=
    transform (k := fun r => r^2) (small_jet YardOK.small_scale
      (YardOK.gauge.mono fun h =>
        (h.smooth_scale.sub contDiff_const).contDiffAt.of_le (by decide)))
      (one_pow _) (contDiffAt_id.pow _)

variable {x : Hy (V 4)}

lemma fits_zone (hx : OnDisk x) (hw : Ev (x 0 ∈ slit t)) :
    Ev (Prism.Open (-t) (timeFlip (Yard.psi x))) := by
  filter_upwards [on_flip (glass_yard.mem hx),hw,width_large,
    ((glass_yard.error x).size.norm.tiny tint_pos).eventually (ge_mem_nhds zero_lt_one)]
      with i hx hw hl he
  refine ⟨?_,tube_iff.mp hx⟩
  rw [timeFlip_coord, neg_sub_neg, abs_sub_comm]
  -- the offset in time is the slit offset plus a small gauge error
  have hu : |x 0 - t| ≤ 2*π :=
    abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hw.2]⟩
  exact (abs_sub_le _ (x 0) _).trans ((add_le_add
    ((norm_le_pi_norm (Yard.psi x-x) 0).trans he) hu).trans hl)

/-! ## Translation from the laboratory through the yard gauge -/

def lab [UIdx] (g : Rep) := Yard.act (rev g)

lemma lab_jet {g : Hy Rep} {e : ℝ} (h : Jet 1 e g (timeFlip (Yard.psi x))) :
    Jet 1 e (lab g) x :=
  glass_yard.pull_jet (by decide) h.reverse

lemma lab_value {g : Hy Rep} {e : ℝ} (h : Size e (g (timeFlip (Yard.psi x)))) :
    Size e (lab g x) :=
  glass_yard.value (rev_value h)

omit [YardOK] [Sparse] [YardPrism] in
lemma lab_sub [UIdx] (g f : Rep) : lab (g-f) = lab g - lab f := by
  rw [lab,rev_sub]
  exact diskPull_sub Yard.psi washer _ _

omit [YardOK] [Sparse] [YardPrism] in
lemma lab_smul [UIdx] (g : Rep) (a : ℝ) : lab (a • g) = a • lab g := by
  rw [lab,rev_smul,Yard.act_smul,lab]

variable [SecMetric] [OptNorm] [Puffer]
  {p : Hy Prism} {v : Hy GravOsc} {col : Hy Rep}

/-- The fit is given in future time, so negate the center of the slab. -/
def Fitted (p : Hy Prism) (t : Hy ℝ) : Prop := Ev (p.Fits Puffer.g (-t))

/-- The intermediate metric. -/
def inter [UIdx] (p : Prism) := doubled (lab p.image)

-- Enter the fit/measurement arguments. Keep the yard and active prism
-- hypotheses uniformly available (also the column hypotheses when
-- doing column transfers).

set_option linter.unusedSectionVars false

variable [DoubleTheory] [GaugeBridge] [GaugeTheory]
  [FlowTheory] [ShortTheory] [TaylorTheory] [Hyp.RealAPI] [Hyp.API]
  [Delay.API] [Ward.DelayTheory] [PufferOK] [YardGate]

namespace Fitted

variable (h : Fitted p t)
include h

lemma active : Active p := Ev.mono h fun h => h.toReady

lemma pale : Pale (lab p.image) :=
  glass_yard.pale h.active.pale_image.reverse

lemma gap (hx : OnDisk x) (hw : Ev (x 0 ∈ slit t)) :
    Jet 1 1.25 (lab Puffer.g - lab p.image) x := by
  simp only [← lab_sub]
  apply lab_jet
  refine ⟨_,(Size.power 1.4).mono (by norm_num),?_⟩
  filter_upwards [h,h.active.pale_image.even,PufferOK.gloss,fits_zone hx hw] with i hf he hg hx
  exact ⟨(hg.smooth.contDiffAt.sub (he.toHalfDisk.cd (tube_iff.mpr hx.2))).of_le (by decide),
    (jnorm_mono (by decide : 1 ≤ 20)).trans (hf.approx _ hx)⟩

lemma gap_disk (hx : OnDisk x) (hw : Ev (x 0 ∈ slab t)) :
    Jet 1 1.25 (Yard.g - lab p.image) x := by
  have hg := h.gap hx (hw.mono fun hw => hw.1)
  have hl : Jet 1 1.25 (Yard.g - lab Puffer.g) x := by
    refine ⟨_,(Size.power 2).mono (by norm_num),?_⟩
    filter_upwards [YardGate.tracks.negligible 1 2,hx,hw,hg.cd,pale_yard.even,h.pale.even]
      with i ht hx hw hc he hf
    have hd := hc.add ((hf.toHalfDisk.cd hx).of_le (by decide))
    simp only [Pi.sub_apply,sub_add_cancel] at hd
    exact ⟨((he.toHalfDisk.cd hx).of_le (by decide)).sub hd,
      (ht _ hw.2 (tube_iff.mp hx)).trans (by
        rw [μ,Real.rpow_two]
        exact pow_le_pow_left₀ m_pos.le m_lt_M.le _)⟩
  simpa only [sub_add_sub_cancel] using hl.add hg

lemma twin : Twin Yard.sky (inter p) (slab t) 1.25 where
  left := pale_yard.calm
  right := h.pale.calm
  pos := by norm_num
  diff {x} hx := by
    simp only [Yard.sky,inter,← doubled_sub]
    apply double_jet (by decide)
    · exact (pale_yard.even.and h.pale.even).mono fun h => h.1.sub h.2
    · exact halo _
    · simp only [project_incl]
      exact h.gap_disk (on_fold x) (hx.mono fun h => by rw [foldDisk_time]; exact h)

lemma replay (ha : Whole t a) : Repeat (inter p) 1.25 a := by
  intro v
  refine (h.twin.gap (x := (a+2*π,v)) ha.snd).symm.trans ?_
  exact (repeat_sky (ha.fst.mono fun h => h.2) v).trans (h.twin.gap (x := (a,v)) ha.fst)

lemma portal (ha : Whole t a) :
    Portal (castDiffeo Yard.psi) (inter p) (doubled (rev p.image)) a 1.25 :=
  glass_yard.portal h.active.pale_image.reverse
    (reuse_yard (ha.fst.mono fun h => h.2)) (h.replay ha)

lemma step (ha : Whole t a) : Step Yard.sky (velocityBack (speed p)) 1.25 a :=
  h.twin.step ((h.portal ha).step (by norm_num) (by norm_num)
    h.active.speed_gentle.rev_velocity (fun t => (h.active.step_reverse t).mono (by norm_num))) ha

end Fitted

theorem yard :
    Ev (∀ t : ℝ, |t| ≤ Yard.reach → |t+2*π| ≤ Yard.reach →
      ∀ p : Prism, p.Fits Puffer.g (-t) → ∀ x : Point, rad x.2 = 1 →
      ‖pack (turn (flow Yard.sky .pos t (t+2*π) (turn x))) - pack x +
        p.a^2 • p.velocity (-t) x‖ ≤ M ^ (1.23 : ℝ)) := by
  simp only [ev_forall,ev_imp]
  intro t hl hr p hp x hx
  have ht : Whole t t := (hl.and hr).mono fun h => slab_cycle h.1 h.2
  have hs := (Fitted.step hp ht (Strong.unit hx).turn).map reflect
  simp only [velocityBack,back,turn_turn,move,map_sub,turn_pack,map_add,
    reflect_reflect,sub_neg_eq_add] at hs
  exact hs.le (by norm_num : (1.23:ℝ)<1.25)

/-! ## Column transfer and pulse on yard -/

variable [SecNorm] [Ward.MetricTheory]

def sensorInter [UIdx] (p : Prism) (v : GravOsc) := doubled (lab (p.act (pigment p v)))

def sensorLab [UIdx] (col : Rep) := doubled (lab (μ testTone • col))

structure Experiment (p : Hy Prism) (v : Hy GravOsc) (col : Hy Rep) (t : Hy ℝ) : Prop where
  fit : Fitted p t
  caught : Ev (p.Caught v col (-t))

namespace Experiment

variable (h : Experiment p v col t)
include h

lemma color : Colored p v :=
  ⟨h.fit.active,h.caught.mono fun h => ⟨_,_,h⟩⟩

lemma soft : Soft 1 0 (sensorInter p v) :=
  (glass_yard.dyed h.color.dyed_image.reverse).soft.order (by decide)

lemma pulse_inter (ha : Whole t a) :
    Pulse (inter p) (sensorInter p v) (back (signal p v)) a :=
  (h.fit.portal ha).pulse (by norm_num) h.color.signal_gentle.rev h.soft
    (h.color.dyed_image.reverse.soft.order (by decide))
    (glass_yard.sensor_match (rev p.image) (rev (p.act (pigment p v)))) h.color.pulse_reverse

omit h in
lemma zone {p : Hy ESU} (hp : Ev (p.1 ∈ slit t)) :
    Ev (Prism.Open (-t) (timeFlip (Yard.psi (foldDisk p)))) :=
  fits_zone (on_fold p) (hp.mono fun h => by rw [foldDisk_time]; exact h)

lemma clear : Ev (ClearWindow t (sensorLab col)) := by
  unfold ClearWindow
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [zone hx,h.caught,YardOK.gauge] with i hx hc hg
  apply hg.continuousAt_column
  · exact continuousAt_pull
      (continuousAt_const.smul
        ((hc.smooth _ hx).continuousAt.comp side_timeFlip.smooth.continuous.continuousAt))
      continuousAt_const
  · intro hz
    rw [rev,Pi.smul_apply,hc.wall _ hx (side_timeFlip.wall _ hz),smul_zero,pull,mul_zero,zero_mul]

lemma delta {x : Hy ESU} (hx : Ev (x.1 ∈ slit t)) :
    Size 0.83 (sensorLab col x - sensorInter p v x) := by
  have he : Ev (p.act (pigment p v) = μ testTone • p.shine v) :=
    .of_forall fun {_} => diskPull_smul p.lens (varnish p) _ _
  have hd : Size 0.85 ((col - p.shine v) (timeFlip (Yard.psi (foldDisk x)))) :=
    .of_le ((h.caught.and (zone hx)).mono fun h => h.1.approx _ h.2)
  have hd' := size_doubled (lab_value hd)
  have hw : 0.83 ≤ testTone+0.85 := by norm_num [testTone]
  apply (((Size.power testTone).smul hd').mono hw).congr
  filter_upwards [he] with i he
  simp only [sensorLab,sensorInter,he,lab_sub,lab_smul,doubled_sub,doubled_smul,
    Pi.smul_apply,Pi.sub_apply,smul_sub]

lemma pulse (ha : Whole t a) : Pulse Yard.sky (sensorLab col) (back (signal p v)) a :=
  h.fit.twin.pulse (by norm_num) (h.clear.mono fun h _ hx => h _ hx.1) h.soft
    (fun _ hx => h.delta (hx.mono fun h => h.1)) (h.pulse_inter ha) ha

/-! ## Window. The measurement uses a long ray, not necessarily at
unit scale at measurement time; use homogeneity to remove that scale. -/

variable {x : Hy Point}

lemma back_shift (hx : Strong x) (a : Hy ℝ) :
    Ev (back (signal p v) a (flow empty .pos t a (turn x)) = signal p v (-t) x) := by
  filter_upwards [h.color.signal_shift,hx.ne,hx.turn.ne] with i hs hx hy
  have he : Reversal empty empty := by
    intro z
    simpa only [rev_bg,doubled_bg] using doubled_rev bg z
  rw [back,← empty_good.flow_reverse he empty_good t a hy,turn_turn,hs _ _ x hx]

lemma at_center (ha : Whole t a) (hx : Strong x) :
    Size 0.83 (reading Yard.sky (sensorLab col) a (a+2*π)
        (flow Yard.sky .pos t a (turn x)) - signal p v (-t) x) := by
  have hl : Leg t a (turn x) := by
    refine ⟨.of_bound (2*π) (ha.fst.mono ?_),hx.turn⟩
    intro i h
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith only [h.1.1]
    · linarith only [h.1.2]
  have hc : Calm Yard.sky := pale_yard.calm
  have hy := hc.strong .pos hl
  have he := h.color.signal_gentle.rev.vary hy (.self a) (hc.near .pos hl)
  exact (h.pulse ha hy).trans ((he.mono (by norm_num : (0.83:ℝ) ≤ 0.48+0.48)).congr
    ((h.back_shift hx a).mono fun h => congrArg (_ - ·) h))

lemma window_band (ht : Ev (slit t ⊆ slab t)) (hx : Strong x) :
    Ev (∀ a ∈ Icc (t-2*π) t,
      |reading Yard.sky (sensorLab col) a (a+2*π) (flow Yard.sky .pos t a (turn x)) -
        signal p v (-t) x| ≤ μ (testTone+0.72)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun ha =>
    (h.at_center (whole_of ht ha) hx).le (by norm_num [testTone])

lemma measured (ht : Ev (slit t ⊆ slab t)) (hx : Strong x) :
    Ev (∀ (n : S2) (r : ℝ), 0 < r → flow Yard.sky .pos 0 t (1,n.1) = (x.1, r • (-x.2)) →
      |μ testTone * Yard.test t n (rev col) - r * signal p v (-t) x| ≤
        r * μ (testTone+0.72)) := by
  have hc : Calm Yard.sky := pale_yard.calm
  filter_upwards [hc.good,h.window_band ht hx,h.clear,hx.turn.ne] with i hg hb hj hx
  intro n r hr hp
  obtain ⟨a,ha,he⟩ := hg.opReal_exists hj n
  have hn : ((1,n.1):Point).2 ≠ 0 := sph.incl_ne_zero n
  change _ = ((turn x).1, r • (turn x).2) at hp
  rw [← hg.flow_comp .pos 0 t a hn,hp,hg.flow_smul .pos t a hx hr,
    hg.reading_hom _ _ _ (hg.flow_ne .pos t a hx) hr] at he
  have htest : opReal Yard.sky w (sensorLab col) t n = μ testTone * Yard.test t n (rev col) := by
    rw [sensorLab,lab_smul,doubled_smul,opReal_smul]
    rfl
  rw [← htest,he,← mul_sub,abs_mul,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (hb a ha) hr.le

end Experiment

theorem makeWindowTheory [Delay.SymbolAPI] : WindowTheory where
  prediction := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      ev_forall.mpr fun v => ev_forall.mpr fun col => ev_imp.mpr fun hc =>
      ev_forall.mpr fun n₀ => ev_forall.mpr fun n => ?_
    have h : Experiment p v col t := ⟨hp,hc⟩
    have hn : Strong (1,n.1) := .unit (.of_forall fun {_} => rad_eq_one.mpr n.2)
    filter_upwards [h.measured (slit_inside ht) hn,h.color.signal_eval] with i hb hs
    intro r hr he Z hz
    rw [← smul_neg] at he
    have h := hb n₀ r hr he
    rw [hs _ _ _ hz,μ_add] at h
    apply le_of_mul_le_mul_left _ (pos testTone)
    change μ testTone * |_| ≤ μ testTone * (r * μ 0.72)
    conv_lhs => rw [← abs_of_pos (pos testTone), ← abs_mul, mul_sub]
    rw [mul_left_comm _ r (μ 0.72)]
    simpa only [mul_assoc,mul_left_comm r (μ testTone)] using h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Spectrum.makeWindowTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spectrum

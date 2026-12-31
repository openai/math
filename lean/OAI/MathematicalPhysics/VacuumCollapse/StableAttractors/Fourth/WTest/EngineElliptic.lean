module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineOsc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Elliptic tests

EHits / ELaunch triad analysis with weak tests, avoiding a global
wavepacket decomposition of the fields being tested.

Test on a spacetime spot against all waves of given phase, with
amplitude cap a little lower than frequencies of interest. On this
weak test, a derivative is multiplication by `-i` times the corresponding
phase gradient plus an error at the (lower) amplitude rate. This simple
rule drives all our non-resonance arguments: single-phase, transported
packets, wave solutions, and triple waves.

For two WKB phases of transverse covectors, the wave principal symbol
on their sum is elliptic *even if their frequencies are very different*.
The eikonal relations ensure all its derivatives are bounded in terms
of the product of frequencies. Thus a single wave equation for a field
blocks any detection by the sum phase (with lower terms allowed).
Taking that field itself a third WKB carrier, of no higher frequency
than the larger of the pair, rules out triad resonance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Dominance Price VDom
open Ep (K)
open Complex (I)
open Filter Topology

variable [Epoch] {x : ℋ (X 4)}
variable {f g : ℋ (X 4 → ℂ)} {φ ψ : ℋ (X 4 → ℝ)} {b c d m : ℝ}
variable {G : ℋ (X 4 → Mat 4)} {ι : Type}

/-! ## Frequency bookkeeping -/

/-- Cap used for coefficients that have to retain a lower bound across the spot. -/
@[expose] def slow : ℝ := 1.051 * Ep.a

lemma slow_pos : 0 < slow := by unfold slow; price only [Ep.a_pos]

lemma slow_lt : slow < rate := by unfold slow rate; price only [Ep.a_pos]

/-- Upper bound on the frequency. -/
structure Freq (x : ℋ (X 4)) (φ : ℋ (X 4 → ℝ)) (m : ℝ) : Prop where
  smooth : Smooth x φ
  band : (spot x).Band 0 slow m (grad φ)
  lt : rate < m

lemma Freq.mono (h : Freq x φ m) (he : m ≤ b) : Freq x φ b :=
  ⟨h.smooth, h.band.grow he, h.lt.trans_le he⟩

lemma Freq.tone (h : Freq x φ m) : Tone x φ :=
  ⟨h.smooth, (h.band.widen slow_lt.le).cap⟩

lemma Freq.ik (h : Freq x φ m) (i : Fin 4) :
    (spot x).Band 0 rate m (fun y => I * grad φ y i) := by
  simpa only [zero_add] using
    ((h.band.widen slow_lt.le).eval i).complex.const_mul (K.const_bd I)

lemma Mic.pd (h : Mic x φ b f) (hp : Freq x φ m) (i : Fin 4) :
    Mic x φ (b + m) (StableAttractors.pd i f) := by
  simpa only [dpAmp, add_sub_cancel_right] using
    ((h.twist hp.tone i).mono (add_le_add_right hp.lt.le b)).sub (h.mul (hp.ik i))

lemma Tone.carrier_tame (h : Tone x φ) : Tame x (carrier φ) := by
  obtain ⟨b, hb⟩ := h.amp
  let m := max b rate
  refine ⟨m, 0, View.Band.of_sym ?_⟩
  intro y hy
  simp only [spot, View.of, one_mul]
  apply Gauge.Drift.kcis
  refine Gauge.Drift.kof_pd (h.smooth y hy) fun i => ?_
  rw [zero_add]
  exact (((hb.eval i).set_sym ampRate_pos.le y hy).kcost
    (le_max_right b rate)).kmono (le_max_left _ _)

lemma Tone.wave_tame (h : Tone x φ) (hf : Amp x f) : Tame x (wave φ f) :=
  h.carrier_tame.mul hf.tame

lemma WKB.freq (h : WKB x G φ) :
    ∃ m, Freq x φ m ∧ K.Lo m (grad φ x) := by
  obtain ⟨m, hm⟩ := h.modt.mag (by vdom [h.lo])
  refine ⟨m, ⟨h.smooth, (h.gradient_band hm.bd).widen ?_, ?_⟩, hm.lo⟩
  · unfold slow; price only [Ep.a_pos]
  · unfold rate; vdom [h.lo, hm, Ep.a_pos]

/-! ## Dividing by coefficients -/

structure Elliptic (x : ℋ (X 4)) (d : ℝ) (q : ℋ (X 4 → ℝ)) : Prop where
  band : (spot x).Band 0 slow d q
  lo : K.Lo d (q x)

variable {q : ℋ (X 4 → ℝ)}

lemma Elliptic.lower (h : Elliptic x d q)
    (y : ℋ (X 4)) (hy : (spot x).has y) : K.Lo d (q y) := by
  change Ev (y ∈ Metric.closedBall x radius) at hy
  have e : K.g.Dom (q y - q x) (K.val ^ (d + max slow 0) * ‖y-x‖) := by
    refine Gauge.dom_segment fun z hz => ?_
    have t : (spot x).has z := (hy.and hz).mono fun h => (convex_closedBall ..).segment_subset
      (Metric.mem_closedBall_self spotRadius_pos.le) h.1 h.2
    exact ⟨(h.band.uc z t).diff le_top, fun i => ((h.band.pd i).bd.of_val z t).dom⟩
  unfold radius at hy
  vdom [h.lo, e, hy, slow_lt, slow_pos]

lemma Elliptic.inv (h : Elliptic x d q) :
    (spot x).Band 0 slow (-d) (fun y => (q y)⁻¹) :=
  View.Band.of_sym fun y hy => by
    have k := h.lower y hy
    have e [Cur] := Real.rpow_neg K.pos.le d
    simp only [spot, View.of, one_mul, e]
    exact (h.band.set_sym slow_pos.le y hy).inv (by vdom [k]) (by vdom [k])

lemma Elliptic.divide (h : Elliptic x d q) (hs : Smooth x f)
    (hf : Mic x φ b (fun y => q y * f y)) :
    Mic x φ (b + -d) f := by
  refine (hf.mul (h.inv.widen slow_lt.le).complex).replace hs ?_
  intro y hy
  have k : Ev (q y ≠ 0) := by vdom [h.lower y hy]
  evt [k]
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr k)]

/-- Elliptic bootstrap. Suppose multiplying each field by an elliptic
coefficient of exponent `d` costs strictly less than `d` in test order (relative
to the joint order of all fields). Then all fields have arbitrary test order. -/
lemma mic_boot [Finite ι] (F : ι → ℋ (X 4 → ℂ))
    (h : ∀ i, Tame x (F i)) (hc : c < d) (el : Elliptic x d q)
    (step : ∀ b, (∀ i, Mic x φ b (F i)) →
      ∀ i, Mic x φ (b + c) (fun y => q y * F i y)) :
    ∀ i, Quiet x φ (F i) := by
  choose p hp using fun i => (h i).bound
  obtain ⟨B, hB⟩ := (Set.finite_range p).bddAbove
  refine fun i => Mic.quiet fun b =>
    arch_back (fun b => ∀ i, Mic x φ b (F i)) (sub_pos.mpr hc) B ?_ ?_ i
  · exact fun _ hb i => (Mic.of_bound (h i).smooth (hp i)).mono ((hB ⟨i, rfl⟩).trans hb)
  · exact fun _ _ ih i => (el.divide (h i).smooth (step _ ih i)).mono (by price only)

/-! ## Wave principal symbol -/

section
variable (G : X 4 → Mat 4)

/-- Principal wave operator on complex scalars. -/
@[expose] def principal (f : X 4 → ℂ) (y : X 4) : ℂ :=
  ∑ i, ∑ j, (G y).inv i j * pd i (pd j f) y

/-- Wave symbol on a phase. -/
@[expose] def symbol (φ : X 4 → ℝ) (y : X 4) : ℝ :=
  (G y).inv.bil (grad φ y) (grad φ y)
end

@[expose] def SlowMetric (x : ℋ (X 4)) (G : ℋ (X 4 → Mat 4)) : Prop :=
  ∀ i j, (spot x).Band 0 slow 0 (fun y => (G y).inv i j)

structure Nonchar (x : ℋ (X 4)) (G : ℋ (X 4 → Mat 4))
    (φ : ℋ (X 4 → ℝ)) (m d : ℝ) : Prop where
  metric : SlowMetric x G
  freq : Freq x φ m
  elliptic : Elliptic x d (symbol G φ)
  lt : m + rate < d

omit [Epoch] in
private lemma I_pair (x y : ℂ) : I * x * (I * y) = -(x * y) := by
  rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul]

/-- For `∂i ∂j + ki kj` lose just `m + rate`:
first replace ∂i by `-I ki`, then ∂j by `-I kj`. -/
lemma Mic.dd (h : Mic x φ b f) (hp : Freq x φ m) (i j : Fin 4) :
    Mic x φ (b + (m + rate))
      (fun y => StableAttractors.pd i (StableAttractors.pd j f) y + grad φ y i * (grad φ y j * f y)) := by
  rw [← add_assoc]
  refine (((h.pd hp j).twist hp.tone i).sub
    (((h.twist hp.tone j).mul (hp.ik i)).mono (by price only))).congr ?_
  intro _ y
  simp only [dpAmp, mul_add]
  rw [← mul_assoc, I_pair]
  ring

lemma Mic.principal_error (h : Mic x φ b f)
    (hp : Freq x φ m) (hG : SlowMetric x G) :
    Mic x φ (b + (m + rate))
      (fun y => principal G f y + symbol G φ y * f y) := by
  simp only [principal, symbol, Mat.bil, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, Complex.ofReal_mul, mul_assoc, ← mul_add]
  exact Mic.sum _ fun i _ => Mic.sum _ fun j _ => by
    simpa only [add_zero] using (h.dd hp i j).mul ((hG i j).widen slow_lt.le).complex

namespace Nonchar

/-- Non-characteristic test for a finite system. If applying the wave
operator costs at most one derivative plus the testing rate, we have
a gain by ellipticity. -/
lemma quiet (h : Nonchar x G φ m d)
    [Finite ι] (F : ι → ℋ (X 4 → ℂ)) (hF : ∀ i, Tame x (F i))
    (hp : ∀ b, (∀ i, Mic x φ b (F i)) →
      ∀ i, Mic x φ (b + (m + rate)) (principal G (F i))) :
    ∀ i, Quiet x φ (F i) := by
  refine mic_boot F hF h.lt h.elliptic ?_
  intro b hb j
  have err := (hb j).principal_error h.freq h.metric
  simpa only [add_sub_cancel_left] using err.sub (hp b hb j)

lemma single (h : Nonchar x G φ m d)
    (hf : Tame x f) (hp : ∀ b, Mic x φ b f →
      Mic x φ (b + (m + rate)) (principal G f)) : Quiet x φ f :=
  h.quiet (fun _ : Unit => f) (fun _ => hf) (fun b hb i => hp b (hb i)) ()

lemma quiet_amp (h : Nonchar x G φ m d) (hf : Amp x f) : Quiet x φ f := by
  have u : Quiet x φ (fun _ => 1) := by
    refine h.single (amp_const 1).tame fun b _ => Mic.zero.congr ?_
    intro _ y
    have e (j : Fin 4) : pd j (fun _ : X 4 => (1 : ℂ)) = fun _ => 0 :=
      funext fun _ => pd_const _ _
    simp [principal, e, pd_const]
  simpa only [one_mul] using u.mul_amp hf

end Nonchar

lemma Tame.principal (hf : Tame x f) (h : SlowMetric x G) :
    Tame x (principal G f) := by
  obtain ⟨b, hb⟩ := hf
  refine ⟨max b slow, View.Cap.sum _ fun i _ => View.Cap.sum _ fun j _ => ?_⟩
  exact (((hb.pd j).pd i).mono (le_max_left ..)).mul_left
    ((h i j).complex.cap.mono (le_max_right ..))

section
omit [Epoch]

private def defect (G : X 4 → Mat 4) (p : X 4 → ℝ) (y : X 4) : ℂ :=
  ∑ i, ∑ j, (G y).inv i j * pd i (fun z => I * grad p z j) y

private lemma principal_carrier {p : X 4 → ℝ} {y : X 4} (h : CAt 2 p y)
    (G : X 4 → Mat 4) :
    principal G (carrier p) y = (defect G p y - symbol G p y) * carrier p y := by
  have c : CAt 1 p y := h.lower (by decide)
  simp only [principal, defect, symbol, Mat.bil, Complex.ofReal_sum, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ck : CAt 1 (fun z => I * grad p z j) y :=
    contDiffAt_const.mul ((h.pd j le_rfl).clm Complex.ofRealCLM)
  have e : pd j (carrier p) =ᶠ[𝓝 y] (fun z => carrier p z * (I * grad p z j)) :=
    (c.eventually (by decide)).mono fun _ => carrier_pd j
  rw [pd_congr i e, pd_mul i (carrier_cAt c).diff1 ck.diff1, carrier_pd i c]
  rw [mul_assoc, I_pair]
  ring
end

lemma Nonchar.quiet_carrier (h : Nonchar x G φ m d)
    (hw : WKB x G ψ) (hp : Freq x ψ m) : Quiet x φ (carrier ψ) := by
  have s := hw.tone.carrier_tame
  have e : (spot x).Band 0 rate (m + rate)
      (fun y => defect G ψ y - symbol G ψ y) := by
    refine View.Band.sub ?_ hw.eikonal.complex.band
    refine View.Band.sum _ fun i _ => View.Band.sum _ fun j _ => ?_
    simpa only [zero_add, max_eq_left ampRate_pos.le] using
      ((hp.ik j).pd i).mul_left ((h.metric i j).widen slow_lt.le).complex
  refine h.single s fun b hb => ?_
  exact (hb.mul e).replace (s.principal h.metric).smooth fun y hy =>
    (hw.smooth y hy 2 le_top).mono fun c => (principal_carrier c G).symm

omit [Epoch] in
lemma wave_add (φ ψ : X 4 → ℝ) (a : X 4 → ℂ) (y : X 4) :
    wave (φ + ψ) a y = carrier ψ y * wave φ a y := by
  simp only [wave, carrier, Pi.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

lemma Nonchar.shift (h : Nonchar x G φ m d) (hw : WKB x G ψ) (hp : Freq x ψ m) :
    Quiet x (φ + ψ) (fun _ => 1) := by
  refine ⟨(amp_const 1).smooth, fun _ a ha s => ?_⟩
  simpa only [one_mul, wave_add] using (h.quiet_carrier hw hp).pair h.freq.tone a ha s

/-! ## Two and three phases -/

lemma grad_add (h : Smooth x φ) (k : Smooth x ψ)
    (y : ℋ (X 4)) (hy : (spot x).has y) :
    Ev ((fun z => grad φ z + grad ψ z) =ᶠ[𝓝 y] grad (φ + ψ)) := by
  evt [h y hy 1 le_top, k y hy 1 le_top] with c d
  filter_upwards [c.eventually (by decide), d.eventually (by decide)] with z a b
  exact funext fun i => (pd_add i (CAt.diff1 a) (CAt.diff1 b)).symm

lemma Tone.add (h : Tone x φ) (k : Tone x ψ) : Tone x (φ + ψ) :=
  ⟨fun y hy => (h.smooth y hy).add (k.smooth y hy),
    (h.amp.cap.add k.amp.cap).germ (grad_add h.smooth k.smooth)⟩

lemma Freq.add (h : Freq x φ b) (k : Freq x ψ c) : Freq x (φ + ψ) (max b c) :=
  ⟨fun y hy => (h.smooth y hy).add (k.smooth y hy),
    (h.band.add_max k.band).germ (grad_add h.smooth k.smooth),
    h.lt.trans_le (le_max_left ..)⟩

lemma Freq.cross (h : Freq x φ b) (k : Freq x ψ c) (hg : SlowMetric x G) :
    (spot x).Band 0 slow (b + c) (fun y => (G y).inv.bil (grad φ y) (grad ψ y)) := by
  refine View.Band.sum _ fun i _ => View.Band.sum _ fun j _ => ?_
  simpa only [zero_add] using (k.band.eval j).mul_left ((h.band.eval i).mul_left (hg i j))

/-- Two phases satisfying the transversality hypothesis. -/
structure Duo (x : ℋ (X 4)) (G : ℋ (X 4 → Mat 4)) (φ ψ : ℋ (X 4 → ℝ)) : Prop where
  metric : SlowMetric x G
  symm : Ev (∀ y, (G y).inv.Symm)
  left : WKB x G φ
  right : WKB x G ψ
  angle : K.g.Dom (‖grad φ x‖ * ‖grad ψ x‖) ((G x).inv.bil (grad φ x) (grad ψ x))

lemma Duo.make (h : Duo x G φ ψ) (p : Freq x φ b) (q : Freq x ψ c)
    (hp : K.Lo b (grad φ x)) (hq : K.Lo c (grad ψ x)) :
    Nonchar x G (φ + ψ) (max b c) (b + c) := by
  refine ⟨h.metric, p.add q, ?_, by price only [p.lt, q.lt]⟩
  have split (y : ℋ (X 4)) (hy : (spot x).has y) :
      Ev ((fun z => symbol G φ z + symbol G ψ z +
        2 * (G z).inv.bil (grad φ z) (grad ψ z)) =ᶠ[𝓝 y] symbol G (φ + ψ)) := by
    evt [grad_add p.smooth q.smooth y hy, h.symm] with e s
    filter_upwards [e] with z ez
    simp only [symbol, ← ez, Mat.bil_add_left, Mat.bil_add_right]
    rw [(s z).bil (grad ψ z) (grad φ z)]
    ring
  have diag : (spot x).Null (fun y => symbol G φ y + symbol G ψ y) :=
    h.left.eikonal.add h.right.eikonal
  constructor
  · refine (diag.band.add ?_).germ split
    simpa only [two_mul] using (p.cross q h.metric).add (p.cross q h.metric)
  · have e := (split x (spot_self _)).mono fun e => e.self_of_nhds
    have a : K.Negl (symbol G φ x + symbol G ψ x) :=
      fun d => (diag.bd d).of_val x (spot_self _)
    dominance only [hp, hq, h.angle, e, a]

lemma Duo.nonchar (h : Duo x G φ ψ) : ∃ m d, Nonchar x G (φ + ψ) m d := by
  obtain ⟨_, p, hp⟩ := h.left.freq
  obtain ⟨_, q, hq⟩ := h.right.freq
  exact ⟨_, _, h.make p q hp hq⟩

variable {χ : ℋ (X 4 → ℝ)}

/-- Three-wave exclusion. Use the larger of two available frequencies
for the elliptic phase, the smaller one as a wave being tested. -/
lemma Duo.third (h : Duo x G φ ψ) (h' : Duo x G φ χ) :
    Quiet x (φ + ψ + χ) (fun _ => 1) := by
  obtain ⟨a, p, hp⟩ := h.left.freq
  obtain ⟨b, q, hq⟩ := h.right.freq
  obtain ⟨c, r, hr⟩ := h'.right.freq
  rcases le_total c b with k | k
  · exact (h.make p q hp hq).shift h'.right (r.mono (le_max_of_le_right k))
  · simpa only [add_right_comm] using
      (h'.make p r hp hr).shift h.right (q.mono (le_max_of_le_right k))

/-! ## Transfer to weak spans -/

variable {P : (ℋ (X 4 → ℝ)) → Prop}

/-- Testing a product, peeling off a phase for one factor using its span. -/
lemma Span.quiet_product (h : Span x P f) (k : Tame x g)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → Quiet x (φ + ψ) g) :
    Quiet x φ (fun y => f y * g y) := by
  refine ⟨h.smooth.mul k.smooth, ?_⟩
  intro t a ha s
  simp_rw [mul_assoc]
  refine (h.pair _ (k.mul (t.wave_tame ha)) (s.wave φ).right ?_).comm
  intro ψ hψ q b hb
  refine ((hp ψ hψ).pair (t.add q) _ (ha.mul hb) s.left).congr ?_
  evt []; funext; rw [wave_add]; simp only [wave_eq]; ring

lemma Span.quiet_single (h : Span x P f)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → Quiet x (φ + ψ) (fun _ => 1)) : Quiet x φ f := by
  simpa only [mul_one] using h.quiet_product (amp_const 1).tame hp

lemma Span.quiet (h : Span x P f)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → Duo x G φ ψ) : Quiet x φ f := by
  refine h.quiet_single fun ψ hψ => ?_
  obtain ⟨_, _, k⟩ := (hp ψ hψ).nonchar
  exact k.quiet_amp (amp_const 1)

lemma Span.quiet_sum_phase (h : Span x P f)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → Duo x G φ ψ) (hψ : P ψ) :
    Quiet x (φ + ψ) f :=
  h.quiet_single fun χ hχ => (hp ψ hψ).third (hp χ hχ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest

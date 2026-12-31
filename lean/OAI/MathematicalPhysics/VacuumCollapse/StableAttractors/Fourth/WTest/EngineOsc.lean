module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcByParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local oscillatory calculus

IBP: one factor smooth; the other smooth with compact support. Then
weak test orders `Mic` at a given phase. A derivative on the modulation of a
field costs only at the amplitude rate, due to the IBP. In other words, in weak
testing, twisted derivatives are cheap.

Used for WaveAPI and for Elliptic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Price VDom

open MeasureTheory
open Complex (I)
open Ep (K)
open scoped ComplexConjugate

variable [Epoch] {x : ℋ (X 4)}
variable {f g t : ℋ (X 4 → ℂ)} {φ ψ : ℋ (X 4 → ℝ)} {b : ℝ}

/-! ## Spot algebra -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℋ (X 4 → E)}

lemma Smooth.neg (h : Smooth x u) : Smooth x (fun y => -u y) :=
  fun y hy => (h y hy).neg

lemma Smooth.pd (h : Smooth x u) (i : Fin 4) : Smooth x (pd i u) :=
  fun y hy => (h y hy).pd i le_top

lemma Smooth.cOn (h : Smooth x u) (n : ℕ) :
    Ev (COn n u (Metric.closedBall x radius)) :=
  Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => h y hy n le_top

lemma Tight.pd (ht : Tight x u) (i : Fin 4) : Tight x (pd i u) :=
  ht.mono fun h => (tsupport_fderiv_apply_subset ℝ _).trans h

lemma Amp.cap (h : Amp x u) : (spot x).Cap rate u := h

lemma Amp.smooth (h : Amp x u) : Smooth x u := h.cap.uc

lemma Amp.tame (h : Amp x u) : Tame x u := ⟨_, h⟩

lemma Tame.smooth (h : Tame x u) : Smooth x u := by
  obtain ⟨_, h⟩ := h; exact h.uc

lemma Tame.pd (h : Tame x u) (i : Fin 4) : Tame x (pd i u) := by
  obtain ⟨_, h⟩ := h; exact ⟨_, h.pd _⟩

lemma Tame.bound (h : Tame x u) : ∃ b, (spot x).Bd b u := by
  obtain ⟨_, _, h⟩ := h; exact ⟨_, h.bd⟩

end

lemma Smooth.add (h : Smooth x f) (k : Smooth x g) : Smooth x (fun y => f y + g y) :=
  fun y hy => (h y hy).add (k y hy)

lemma Smooth.mul (h : Smooth x f) (k : Smooth x g) : Smooth x (fun y => f y * g y) :=
  fun y hy => (h y hy).bilinear (k y hy) (ContinuousLinearMap.mul ℝ ℂ)

lemma Smooth.conj (h : Smooth x f) : Smooth x (fun y => conj (f y)) :=
  fun y hy => (h y hy).clm Complex.conjCLE.toContinuousLinearMap

lemma Tight.left (ht : Tight x f) : Tight x (fun y => f y * g y) :=
  ht.mono fun h => tsupport_mul_subset_left.trans h

lemma Tight.right (ht : Tight x g) : Tight x (fun y => f y * g y) :=
  ht.mono fun h => tsupport_mul_subset_right.trans h

lemma Tight.conj (h : Tight x f) : Tight x (fun y => conj (f y)) :=
  h.mono fun a => (tsupport_comp_subset (map_zero _) _).trans a

lemma Tight.off (ht : Tight x f) : Ev (∀ y ∉ Metric.closedBall x radius, f y = 0) :=
  ht.mono fun h _ hy =>
    image_eq_zero_of_notMem_tsupport (fun t => hy (Metric.ball_subset_closedBall (h t)))

lemma Amp.mul (h : Amp x f) (k : Amp x g) : Amp x (fun y => f y * g y) := k.cap.mul_left h

lemma Amp.conj (h : Amp x f) : Amp x (fun y => conj (f y)) := h.cap.conj

lemma Amp.complex (h : Amp x ψ) : Amp x (fun y => Complex.ofReal (ψ y)) := h.cap.complex

lemma amp_const (z : ℂ) : Amp x (fun _ => z) :=
  (View.Cap.const (K.const_bd z).modt).restrict View.of_sub_all

lemma Tame.conj (h : Tame x f) : Tame x (fun y => conj (f y)) := by
  obtain ⟨_, h⟩ := h; exact ⟨_, h.conj⟩

lemma Tame.mul (h : Tame x f) (k : Tame x g) : Tame x (fun y => f y * g y) := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, k⟩ := k
  exact ⟨_, (k.mono (le_max_right a b)).mul_left (h.mono (le_max_left _ _))⟩

/-! ## Integrals -/

lemma Smooth.int (h : Smooth x f) (ht : Tight x f) : Ev (Integrable f) := by
  evt [ht.off, h.cOn 0] with off c
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ off
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    (fun _ hy => (c _ hy).continuousAt.continuousWithinAt)

lemma ibp (hf : Smooth x f) (hg : Smooth x g) (ht : Tight x g) (i : Fin 4) :
    Ev ((∫ y, pd i f y * g y) = -(∫ y, f y * pd i g y)) := by
  unfold Tight at ht
  evt [ht, hf.cOn 1, hg.cOn 1] with ht a b
  exact neg_eq_iff_eq_neg.mp (by_parts volume (.mul ℝ ℂ) i (isCompact_closedBall ..)
    (fun _ h => Metric.ball_subset_closedBall (ht h.2)) a b).symm

lemma integral_bound (ht : Tight x f) (h : (spot x).Bd b f) : K.Bd b (∫ y, f y) := by
  have small : K.Bd 0 radius := (K.pow_mag _).bd.mono (neg_nonpos.mpr ampRate_pos.le)
  have vol : K.Bd 0 (volume.real (Metric.closedBall x radius)) := by
    simp (disch := exact spotRadius_pos.le) only [Measure.addHaar_real_closedBall]
    exact ((small.pow _).mul (K.const_bd _)).mono (by simp)
  rw [← zero_add b]
  exact (vol.setIntegral (.all measure_closedBall_lt_top) (View.bd_of.mp h)).congr
    (ht.off.mono fun off => setIntegral_eq_integral_of_forall_compl_eq_zero off)

lemma bound_mul {c : ℝ} (h : (spot x).Bd b f) (k : (spot x).Bd c g) :
    (spot x).Bd (b + c) (fun y => f y * g y) :=
  View.bd_of.mpr fun y hy => (h.of_val y hy).mul (k.of_val y hy)

/-! ## Cancellation -/

section
omit [Epoch]

lemma Cancels.congr (h : Cancels f) (e : Ev (f = g)) : Cancels g :=
  Scale.Negl.congr h (e.mono fun e => by beta_reduce; rw [e])

lemma Cancels.comm (h : Cancels (fun y => f y * g y)) : Cancels (fun y => g y * f y) :=
  h.congr (Ev.all (funext fun _ => mul_comm ..))

lemma Cancels.conj (h : Cancels f) : Cancels (fun y => conj (f y)) := by
  unfold Cancels at *
  have e : Ev (‖∫ y, conj (f y)‖ = ‖∫ y, f y‖) := Ev.all (by intro; rw [integral_conj, Complex.norm_conj])
  vdom [h, e]

end

lemma pair_add (hf : Smooth x f) (hg : Smooth x g)
    (ht : Smooth x t) (s : Tight x t) :
    Ev ((∫ y, (f y + g y) * t y) = (∫ y, f y * t y) + ∫ y, g y * t y) := by
  evt [(hf.mul ht).int s.right, (hg.mul ht).int s.right] with a b
  simp_rw [add_mul, integral_add a b]

lemma pair_null (hf : (spot x).Null f) (s : Tight x t) (u : ∃ b, (spot x).Bd b t) :
    Cancels (fun y => f y * t y) := by
  obtain ⟨c, hc⟩ := u
  intro d
  have k := integral_bound s.right (bound_mul (hf.bd (d - c)) hc)
  rwa [sub_add_cancel] at k

lemma pair_pd (hf : Smooth x f) (ht : Smooth x t) (s : Tight x t) (i : Fin 4)
    (h : Cancels (fun y => f y * pd i t y)) : Cancels (fun y => pd i f y * t y) := by
  unfold Cancels at *
  vdom [h, ibp hf ht s i]

section
variable {ι : Type} {S : ℋ (Finset ι)} {u : ℋ (ι → X 4 → ℂ)}

lemma Smooth.hsum (h : ∀ i : ℋ ι, Ev (i ∈ S) → Smooth x (u i)) :
    Smooth x (fun y => ∑ i ∈ S, u i y) := by
  intro y hy n _
  have e : Ev (∀ i ∈ S, CAt n (u i) y) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => h i hi y hy n le_top
  exact e.mono fun e => ContDiffAt.sum e

omit [Epoch] in
lemma Cancels.hsum (hc : K.Modt (S.card : ℋ ℝ))
    (h : ∀ i : ℋ ι, Ev (i ∈ S) → Ev (Integrable (u i)) ∧ Cancels (u i)) :
    Cancels (fun y => ∑ i ∈ S, u i y) := by
  have e : Ev (∀ i ∈ S, Integrable (u i)) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).1
  have v : K.Negl (∑ i ∈ S, ∫ y, u i y) :=
    Scale.Negl.hsum hc fun i hi => (h i hi).2
  exact v.congr (e.mono fun e => (integral_finsetSum S e).symm)

lemma pair_sum (ht : Smooth x t) (s : Tight x t) (hc : K.Modt (S.card : ℋ ℝ))
    (h : ∀ i : ℋ ι, Ev (i ∈ S) → Smooth x (u i) ∧ Cancels (fun y => u i y * t y)) :
    Cancels (fun y => (∑ i ∈ S, u i y) * t y) := by
  simp_rw [Finset.sum_mul]
  exact Cancels.hsum (u := fun i y => u i y * t y) hc fun i hi =>
    ⟨((h i hi).1.mul ht).int s.right, (h i hi).2⟩
end

/-! ## Waves -/

@[expose] def carrier (φ : X 4 → ℝ) (x : X 4) := Complex.exp (Complex.I * φ x)

@[expose] def dpAmp (φ : X 4 → ℝ) (a : X 4 → ℂ) (i : Fin 4) (x : X 4) : ℂ :=
  pd i a x + Complex.I * grad φ x i * a x

section
omit [Epoch]

lemma wave_eq (φ : X 4 → ℝ) (a : X 4 → ℂ) : wave φ a = fun y => carrier φ y * a y := rfl

lemma wave_mul (φ : X 4 → ℝ) (a g : X 4 → ℂ) (y : X 4) :
    g y * wave φ a y = wave φ (fun z => g z * a z) y :=
  mul_left_comm ..

lemma move_wave (φ : X 4 → ℝ) (a f : X 4 → ℂ) (y : X 4) :
    f y * wave φ a y = wave φ f y * a y := by simp only [wave]; ring

lemma norm_wave (φ : X 4 → ℝ) (a : X 4 → ℂ) (y : X 4) :
    ‖wave φ a y‖ = ‖a y‖ := by simp [wave]

lemma conj_wave (φ : X 4 → ℝ) (a : X 4 → ℂ) (y : X 4) :
    conj (wave φ a y) = wave (fun z => -φ z) (fun z => conj (a z)) y := by
  simp [wave, ← Complex.exp_conj]

variable {p : X 4 → ℝ} {a : X 4 → ℂ} {y : X 4} {n : ℕ∞}

lemma carrier_cAt (h : CAt n p y) : CAt n (carrier p) y :=
  (contDiffAt_const.mul (h.clm Complex.ofRealCLM)).cexp

lemma carrier_pd (i : Fin 4) (h : CAt 1 p y) :
    pd i (carrier p) y = carrier p y * (Complex.I * grad p y i) :=
  pd_of i (((Complex.ofRealCLM.hasFDerivAt.comp y h.diff1.hasFDerivAt).const_mul Complex.I).cexp)

lemma wave_pd (i : Fin 4) (h : CAt 1 p y) (ha : CAt 1 a y) :
    pd i (wave p a) y = wave p (dpAmp p a i) y := by
  rw [wave_eq, pd_mul i (carrier_cAt h).diff1 ha.diff1,
    carrier_pd i h, wave_eq]
  simp only [dpAmp]
  ring

end

lemma Smooth.carrier (h : Smooth x φ) : Smooth x (carrier φ) :=
  fun y hy n hn => (h y hy n hn).mono fun h => carrier_cAt h

lemma Smooth.wave (h : Smooth x φ) (hf : Smooth x f) : Smooth x (wave φ f) :=
  h.carrier.mul hf

lemma Tight.wave (ht : Tight x f) (φ : ℋ (X 4 → ℝ)) : Tight x (wave φ f) :=
  ht.right (f := carrier φ)

lemma Tone.ik (h : Tone x φ) (i : Fin 4) : Amp x (fun y => I * grad φ y i) :=
  (amp_const I).mul (h.amp.cap.eval i).complex

lemma Amp.dpAmp (hf : Amp x f) (h : Tone x φ) (i : Fin 4) : Amp x (dpAmp φ f i) :=
  (hf.cap.pd i).add ((h.ik i).mul hf)

/-- On one side the twisted derivative (inside the wave); on the
other side the ordinary derivative. -/
lemma ibp_wave (h : Smooth x φ) (hf : Smooth x f)
    (ht : Smooth x t) (s : Tight x t) (i : Fin 4) :
    Ev ((∫ y, wave φ (dpAmp φ f i) y * t y) = -(∫ y, wave φ f y * pd i t y)) := by
  evt [h.cOn 1, hf.cOn 1, s.off, ibp (h.wave hf) ht s i] with a b off e
  rw [← e]
  apply congrArg
  funext y
  by_cases hy : y ∈ Metric.closedBall x radius
  · rw [wave_pd i (a y hy) (b y hy)]
  · rw [off y hy, mul_zero, mul_zero]

lemma pair_pd_tight (h : Smooth x φ) (hf : Smooth x f)
    (ht : Smooth x t) (s : Tight x t) (i : Fin 4)
    (c : Cancels (fun y => t y * wave φ (dpAmp φ f i) y)) :
    Cancels (fun y => pd i t y * wave φ f y) := by
  have m := c.comm
  apply Cancels.comm
  unfold Cancels at *
  vdom [m, ibp_wave h hf ht s i]

lemma wave_bound (φ : ℋ (X 4 → ℝ)) (h : (spot x).Bd b f) :
    (spot x).Bd b (wave φ f) := by
  apply View.bd_of.mpr
  intro y hy
  vdom [h.of_val y hy, Ev.all (norm_wave φ f y)]

omit [Epoch] in
lemma grad_neg (f : X 4 → ℝ) : grad (fun y => -f y) = fun y => -grad f y :=
  funext fun _ => funext fun _ => pd_neg _

variable {m : ℋ (X 4 → Mat 4)}

lemma WKB.gradient_band (h : WKB x m φ) (hb : K.Bd b (grad φ x)) :
    (spot x).Band 0 (0.1 * Ep.a) b (grad φ) :=
  View.Band.of_sym fun y hy => (h.bound y hy).mono (by
    simp only [spot, View.of, one_mul]
    vdom [hb])

variable {c d : ℝ} {ι : Type}

/-! ## Weak test orders -/

/-- Order under all tests of fixed phase. Like
`Quiet`, but with a finite power bound instead of negligibility.
The test amplitude's growth `c` is charged in the estimate. -/
structure Mic (x : ℋ (X 4)) (φ : ℋ (X 4 → ℝ)) (b : ℝ) (f : ℋ (X 4 → ℂ)) : Prop where
  smooth : Smooth x f
  pair : Tone x φ → ∀ c (a : ℋ (X 4 → ℂ)), (spot x).Band 0 rate c a → Tight x a →
    K.Bd (b + c) (∫ y, f y * wave φ a y)

lemma Quiet.mic (h : Quiet x φ f) : Mic x φ b f :=
  ⟨h.smooth, fun ht _ a ha s => h.pair ht a ha.cap s _⟩

namespace Mic

lemma quiet (h : ∀ b, Mic x φ b f) : Quiet x φ f := by
  refine ⟨(h 0).smooth, ?_⟩
  rintro ht a ⟨c, ha⟩ s b
  simpa only [sub_add_cancel] using (h (b - c)).pair ht _ a ha s

lemma mono (h : Mic x φ b f) (he : b ≤ d) : Mic x φ d f :=
  ⟨h.smooth, fun ht _ _ ha s => (h.pair ht _ _ ha s).mono (by price only [he])⟩

lemma congr (h : Mic x φ b f) (e : ∀ [Cur] (y : X 4), f y = g y) : Mic x φ b g := by
  have q : @f = @g := by funext; exact e _
  rwa [← q]

lemma of_bound (hs : Smooth x f) (h : (spot x).Bd b f) : Mic x φ b f :=
  ⟨hs, fun _ _ _ ha s => integral_bound (s.wave φ).right
    (bound_mul h (wave_bound φ ha.bd))⟩

lemma zero : Mic x φ b (fun _ => 0) :=
  of_bound View.Null.zero.uc (View.Null.zero.bd b)

lemma add (h : Mic x φ b f) (k : Mic x φ b g) :
    Mic x φ b (fun y => f y + g y) := by
  refine ⟨h.smooth.add k.smooth, ?_⟩
  intro ht c a ha s
  exact ((h.pair ht c a ha s).add (k.pair ht c a ha s)).congr
    ((pair_add h.smooth k.smooth (ht.smooth.wave ha.uc) (s.wave φ)).mono fun e => e.symm)

lemma transfer (h : Mic x φ b f) (hs : Smooth x g)
    (hb : (spot x).Bd b (fun y => g y - f y)) : Mic x φ b g := by
  have s : Smooth x (fun y => g y - f y) := by
    simpa only [sub_eq_add_neg] using hs.add h.smooth.neg
  simpa only [add_sub_cancel] using h.add (of_bound s hb)

lemma replace (h : Mic x φ b f) (hs : Smooth x g)
    (e : ∀ y : ℋ (X 4), (spot x).has y → Ev (f y = g y)) : Mic x φ b g :=
  h.transfer hs (View.bd_of.mpr fun y hy => by vdom [e y hy])

lemma sum (S : Finset ι) {F : ℋ (ι → X 4 → ℂ)}
    (h : ∀ i ∈ S, Mic x φ b (F i)) : Mic x φ b (fun y => ∑ i ∈ S, F i y) := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction _ (Mic x φ b) (fun _ _ => add) zero h

lemma mul (h : Mic x φ b f) (k : (spot x).Band 0 rate c g) :
    Mic x φ (b + c) (fun y => g y * f y) := by
  refine ⟨Smooth.mul k.uc h.smooth, ?_⟩
  intro ht d a ha s
  rw [add_assoc]
  refine (h.pair ht _ _ (ha.mul_left k) s.right).congr ?_
  evt []; simp_rw [mul_comm (g _) (f _), mul_assoc, wave_mul]

lemma const_mul (h : Mic x φ b f) (z : ℂ) :
    Mic x φ b (fun y => z * f y) := by
  simpa only [add_zero] using h.mul ((View.Band.const (K.const_bd z)).restrict View.of_sub_all)

lemma neg (h : Mic x φ b f) : Mic x φ b (fun y => -f y) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

lemma sub (h : Mic x φ b f) (k : Mic x φ b g) :
    Mic x φ b (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

end Mic

/-- A derivative compensated by adding `i k` only costs the amplitude rate. -/
lemma Mic.twist (h : Mic x φ b f) (ht : Tone x φ) (i : Fin 4) :
    Mic x φ (b + rate) (dpAmp φ f i) := by
  refine ⟨(h.smooth.pd i).add ((ht.ik i).smooth.mul h.smooth), ?_⟩
  intro _ c a ha s
  have hd := ha.pd i
  rw [max_eq_left ampRate_pos.le] at hd
  refine ((h.pair ht _ _ hd (s.pd i)).neg.mono (by price only)).congr ?_
  evt [ibp_wave ht.smooth h.smooth ha.uc s i] with e
  simpa only [move_wave] using e.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest

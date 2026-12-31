module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineOsc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDComplex -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Chips -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

-- internal

/-!
# Stability of weak oscillatory tests

`Quiet` and `Span` are both linear, insensitive to negligible terms,
and stable under differentiation, multiplication by amplitudes,
and polynomial-sized sums. Also: reassembly from tests on spots to global cancellation.

For real-valued fields write e.g. `Quiet x φ (fun y => f y i)` (coerced).
For addition etc., moving the cast inside, use
`simpa only [Complex.ofReal_add] using h.add ...`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section
open scoped ComplexConjugate

open scoped Price VDom
open Ep (K)

variable [Epoch] {x : ℋ (X 4)}
variable {f g : ℋ (X 4 → ℂ)} {φ r s : ℋ (X 4 → ℝ)} {m : ℋ (X 4 → Mat 4)}
variable {P Q : (ℋ (X 4 → ℝ)) → Prop}

theorem Tone.neg (h : Tone x φ) : Tone x (fun y => -φ y) := /-impl-/
  ⟨h.smooth.neg, by simp_rw [grad_neg]; exact h.amp.cap.neg⟩

theorem WKB.neg (h : WKB x m φ) : WKB x m (fun y => -φ y) := /-impl-/
  { smooth := h.smooth.neg
    modt := by simp_rw [grad_neg]; vdom [h.modt]
    lo := by simp_rw [grad_neg]; vdom [h.lo]
    bound y hy := by simp_rw [grad_neg, norm_neg]; exact (h.bound y hy).neg
    eikonal := by simp_rw [grad_neg, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg]; exact h.eikonal }

theorem WKB.tone (h : WKB x m φ) : Tone x φ := /-impl-/ by
  obtain ⟨b, hb⟩ := h.modt
  exact ⟨h.smooth, (h.gradient_band hb).cap.mono (by unfold rate; price only [Ep.a_pos])⟩

/-- Localized cancellation implies global. Applicable in particular to a product
where around each point of the support one factor is a wave `φ` and the other is Quiet.
Use of multicenters here does not require compatibility of phases. -/
theorem Cancels.localize {z : ℋ (X 4)} {L : ℋ ℝ}
    (hL : K.Modt L)
    (hp : Ev (Function.support f ⊆ Metric.closedBall z L))
    (h : ∀ w : ℋ (X 4), Ev (f w ≠ 0) →
      Smooth w f ∧ ∀ a : ℋ (X 4 → ℂ), Amp w a → Tight w a →
        Cancels (fun y => a y * f y)) :
    Cancels f := /-impl-/ by
  let r : ℋ ℝ := radius / 2
  have hr : Ev (0 < r) := .all (half_pos spotRadius_pos)
  have lo : K.Lo (-rate) r := by unfold r radius; vdom
  obtain ⟨_, hL⟩ := hL
  obtain ⟨ch, spec, card, amp⟩ := Chips.on_ball hr lo hL hp
  -- On each chip apply the local hypothesis; centers are on the support.
  have hsum : Cancels (fun y => ∑ i ∈ ch.keys, Complex.ofReal (ch.cut i y) * f y) := by
    refine Cancels.hsum (u := fun i y => Complex.ofReal (ch.cut i y) * f y) card.modt ?_
    intro i hi
    obtain ⟨m, p⟩ := h (ch.ctr i) ((spec.and hi).mono fun h => h.1.mem _ h.2)
    have a : Amp (ch.ctr i) (fun y => Complex.ofReal (ch.cut i y)) :=
      Amp.complex ((amp i).cap.restrict View.of_sub_all)
    have s : Tight (ch.ctr i) (fun y => Complex.ofReal (ch.cut i y)) := by
      unfold Tight
      evt [spec, hi]
      exact (tsupport_comp_subset Complex.ofReal_zero _).trans ((spec.supp i hi).trans
        (Metric.closedBall_subset_ball (half_lt_self spotRadius_pos)))
    exact ⟨(a.smooth.mul m).int s.left, p _ a s⟩
  refine hsum.congr ?_
  evt [spec]
  funext y
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hy : f y = 0
  · rw [hy, mul_zero]
  · rw [spec.sum y hy, Complex.ofReal_one, one_mul]

/-- Recover global cancellation against a wave from quietness at all points
of the support (in a moderate-size ball). -/
theorem Cancels.of_quiet {z : ℋ (X 4)} {L : ℋ ℝ}
    (hL : K.Modt L)
    (hp : Ev (Function.support f ⊆ Metric.closedBall z L))
    (h : ∀ w : ℋ (X 4), Ev (f w ≠ 0) → Tone w φ ∧ Quiet w φ f) :
    Cancels (wave φ f) := /-impl-/ by
  refine localize (z := z) hL (hp.mono fun hp _ hx => hp (right_ne_zero_of_mul hx)) ?_
  intro w hw
  obtain ⟨t, q⟩ := h w (hw.mono fun hw => right_ne_zero_of_mul hw)
  refine ⟨t.smooth.wave q.smooth, fun a ha s => Cancels.comm ?_⟩
  simpa only [move_wave] using q.pair t a ha s

/-! ## Quiet -/

theorem Quiet.of_approx (hf : Smooth x f)
    (h : ∀ n : ℕ, ∃ g : ℋ (X 4 → ℂ), Quiet x φ g ∧ (spot x).Bd (-n) (f - g)) :
    Quiet x φ f := /-impl-/ by
  refine Mic.quiet fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  obtain ⟨g, q, u⟩ := h n
  exact (q.mic.transfer hf u).mono (by price only [hn])

theorem Quiet.of_null (h : (spot x).Null f) : Quiet x φ f := /-impl-/
  Mic.quiet fun b => Mic.of_bound h.uc (h.bd b)

theorem Quiet.add (hf : Quiet x φ f) (hg : Quiet x φ g) :
    Quiet x φ (fun y => f y + g y) := /-impl-/
  Mic.quiet fun _ => hf.mic.add hg.mic

theorem Quiet.mul_amp (hf : Quiet x φ f) (hg : Amp x g) :
    Quiet x φ (fun y => f y * g y) := /-impl-/ by
  refine ⟨hf.smooth.mul hg.smooth, ?_⟩
  intro p a ha s
  simpa only [mul_assoc, wave_mul] using hf.pair p _ (hg.mul ha) s.right

theorem Quiet.neg (hf : Quiet x φ f) : Quiet x φ (fun y => -f y) := /-impl-/ by
  simpa only [mul_neg_one] using hf.mul_amp (amp_const (-1))

theorem Quiet.congr (hf : Quiet x φ f) (h : (spot x).Null (fun y => g y - f y)) :
    Quiet x φ g := /-impl-/ by
  simpa only [add_sub_cancel] using hf.add (of_null h)

theorem Quiet.pd (hf : Quiet x φ f) (i : Fin 4) : Quiet x φ (StableAttractors.pd i f) := /-impl-/ by
  refine ⟨hf.smooth.pd i, ?_⟩
  intro p a ha s
  -- With tone now known, use the test calculus to control twisted derivative.
  have twist : Quiet x φ (dpAmp φ f i) := Mic.quiet fun b => by
    simpa only [sub_add_cancel] using
      (hf.mic (b := b-rate)).twist p i
  simpa only [dpAmp, mul_comm, add_neg_cancel_right] using
    (twist.add (hf.mul_amp (p.ik i)).neg).pair p a ha s

theorem Quiet.hsum {ι : Type} {S : ℋ (Finset ι)} {u : ℋ (ι → X 4 → ℂ)}
    (hcard : K.Modt (Nat.cast (R := ℝ) S.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ S) → Quiet x φ (u i)) :
    Quiet x φ (fun y => ∑ i ∈ S, u i y) := /-impl-/ by
  refine ⟨Smooth.hsum (fun i hi => (h i hi).smooth), ?_⟩
  intro p a ha s
  exact pair_sum (p.smooth.wave ha.smooth) (s.wave φ) hcard
    fun i hi => ⟨(h i hi).smooth, (h i hi).pair p a ha s⟩

theorem Quiet.sum {ι : Type} {S : Finset ι} {u : ℋ (ι → X 4 → ℂ)}
    (h : ∀ i ∈ S, Quiet x φ (u i)) :
    Quiet x φ (fun y => ∑ i ∈ S, u i y) := /-impl-/ by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction _ (Quiet x φ) (fun _ _ => add) (of_null View.Null.zero) h

theorem Quiet.ofReal_null (h : (spot x).Null r) :
    Quiet x φ (fun y => r y) := /-impl-/
  of_null h.complex

theorem Quiet.ofReal_pd (h : Quiet x φ (fun y => r y)) (i : Fin 4) :
    Quiet x φ (fun y => Complex.ofReal (StableAttractors.pd i r y)) := /-impl-/ by
  simpa only [pd_ofReal] using h.pd i

theorem Quiet.ofReal_mul (h : Quiet x φ (fun y => r y)) (h' : Amp x s) :
    Quiet x φ (fun y => Complex.ofReal (r y * s y)) := /-impl-/ by
  simp_rw [Complex.ofReal_mul]; exact h.mul_amp h'.complex

theorem Quiet.conj (h : Quiet x φ f) :
    Quiet x (fun y => -φ y) (fun y => conj (f y)) := /-impl-/ by
  refine ⟨h.smooth.conj, ?_⟩
  intro p a ha s
  have k : Tone x φ := by simpa only [neg_neg] using p.neg
  simpa only [map_mul, conj_wave, starRingEnd_self_apply] using
    (h.pair k _ ha.conj s.conj).conj

theorem Quiet.ofReal_neg_phase (h : Quiet x φ (fun y => r y)) :
    Quiet x (fun y => -φ y) (fun y => r y) := /-impl-/ by
  simpa only [Complex.conj_ofReal] using h.conj

/-! ## Span -/

theorem Span.of_null (h : (spot x).Null f) : Span x P f := /-impl-/
  ⟨h.uc, fun _ ht s _ => (pair_null h s ht.bound).comm⟩

theorem Span.add (hf : Span x P f) (hg : Span x P g) :
    Span x P (fun y => f y + g y) := /-impl-/
  ⟨hf.smooth.add hg.smooth, fun t ht s p => by
    apply Cancels.comm
    have a := (hf.pair t ht s p).comm
    have b := (hg.pair t ht s p).comm
    unfold Cancels at *
    vdom [a, b, pair_add hf.smooth hg.smooth ht.smooth s]⟩

theorem Span.mul_amp (hf : Span x P f) (hg : Amp x g) :
    Span x P (fun y => f y * g y) := /-impl-/ by
  refine ⟨hf.smooth.mul hg.smooth, ?_⟩
  intro t ht s p
  have h := hf.pair _ (ht.mul hg.tame) s.left fun ψ q k a ha => by
    simpa only [mul_assoc, wave_mul] using p ψ q k _ (hg.mul ha)
  exact h.comm.congr (.all (funext fun _ => mul_left_comm ..))

theorem Span.neg (hf : Span x P f) : Span x P (fun y => -f y) := /-impl-/ by
  simpa only [mul_neg_one] using hf.mul_amp (amp_const (-1))

theorem Span.congr (hf : Span x P f) (h : (spot x).Null (fun y => g y - f y)) :
    Span x P g := /-impl-/ by
  simpa only [add_sub_cancel] using hf.add (of_null h)

theorem Span.pd (hf : Span x P f) (i : Fin 4) : Span x P (StableAttractors.pd i f) := /-impl-/ by
  refine ⟨hf.smooth.pd i, ?_⟩
  intro t ht s p
  refine (pair_pd hf.smooth ht.smooth s i (hf.pair _ (ht.pd i) (s.pd i) ?_).comm).comm
  intro ψ q k a ha
  exact pair_pd_tight k.smooth ha.smooth ht.smooth s i (p ψ q k _ (ha.dpAmp k i))

theorem Span.hsum {ι : Type} {S : ℋ (Finset ι)} {u : ℋ (ι → X 4 → ℂ)}
    (hcard : K.Modt (Nat.cast (R := ℝ) S.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ S) → Span x P (u i)) :
    Span x P (fun y => ∑ i ∈ S, u i y) := /-impl-/ by
  refine ⟨Smooth.hsum (fun i hi => (h i hi).smooth), ?_⟩
  intro t ht s p
  exact (pair_sum ht.smooth s hcard
    fun i hi => ⟨(h i hi).smooth, ((h i hi).pair t ht s p).comm⟩).comm

theorem Span.sum {ι : Type} {S : Finset ι} {u : ℋ (ι → X 4 → ℂ)}
    (h : ∀ i ∈ S, Span x P (u i)) :
    Span x P (fun y => ∑ i ∈ S, u i y) := /-impl-/ by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction _ (Span x P) (fun _ _ => add) (of_null View.Null.zero) h

theorem Span.ofReal_null (h : (spot x).Null r) :
    Span x P (fun y => r y) := /-impl-/
  of_null h.complex

theorem Span.ofReal_pd (h : Span x P (fun y => r y)) (i : Fin 4) :
    Span x P (fun y => Complex.ofReal (StableAttractors.pd i r y)) := /-impl-/ by
  simpa only [pd_ofReal] using h.pd i

theorem Span.ofReal_mul (h : Span x P (fun y => r y)) (h' : Amp x s) :
    Span x P (fun y => Complex.ofReal (r y * s y)) := /-impl-/ by
  simp_rw [Complex.ofReal_mul]; exact h.mul_amp h'.complex

theorem Span.of_wave (hp : P φ) (hφ : Tone x φ) (ha : Amp x f) :
    Span x P (wave φ f) := /-impl-/
  ⟨hφ.smooth.wave ha.smooth, fun _ _ _ p => p φ hp hφ _ ha⟩

theorem Span.mono (h : Span x P f)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → Q ψ) : Span x Q f := /-impl-/
  ⟨h.smooth, fun t ht s p => h.pair t ht s (fun ψ q => p ψ (hp ψ q))⟩

theorem Span.conj (h : Span x P f)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → Q (fun y => -ψ y)) :
    Span x Q (fun y => conj (f y)) := /-impl-/ by
  refine ⟨h.smooth.conj, ?_⟩
  intro t ht s p
  have r := h.pair _ ht.conj s.conj (fun ψ q k a ha => by
    simpa only [map_mul, conj_wave, neg_neg, starRingEnd_self_apply] using
      (p _ (hp ψ q) k.neg _ ha.conj).conj)
  simpa only [map_mul, starRingEnd_self_apply] using r.conj

theorem Span.re (h : Span x P f)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → P (fun y => -ψ y)) :
    Span x P (fun y => (f y).re) := /-impl-/ by
  simp_rw [Complex.re_eq_add_conj, div_eq_mul_inv]
  exact (h.add (h.conj hp)).mul_amp (amp_const _)

theorem Span.im (h : Span x P f)
    (hp : ∀ ψ : ℋ (X 4 → ℝ), P ψ → P (fun y => -ψ y)) :
    Span x P (fun y => (f y).im) := /-impl-/ by
  simp_rw [Complex.im_eq_sub_conj, sub_eq_add_neg, div_eq_mul_inv]
  exact (h.add (h.conj hp).neg).mul_amp (amp_const _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest

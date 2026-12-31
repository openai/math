module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Band
public import OAI.NumberTheory.Langlands.MeasureMean
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The encoding of a belt's matches

We take means over the sky with respect to the matches of a belt, with
normalization by product of band masses. We use the linear extension
to average even non-measurable dependent quantities, here over a finite
sum of restricted measures. Provides the ticket arithmetic even with
fields of gates allowed to vary arbitrarily.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open _root_.MeasureTheory Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}

namespace Matches

open Langlands

variable (w : Matches B)

def climate (p) : Measure (PhasePair G p) := (legMeasure G p).restrict (w.sel p)

/-- Weather: universal a.e. over contributing primes. -/
def weather : Filter (Sky G) :=
  ⨆ p ∈ w.primes, (ae (w.climate p)).map (Sky.mk p)

lemma often_iff {P : Sky G → Prop} : (∀ᶠ k in w.weather, P k) ↔
    ∀ p ∈ w.primes, ∀ᵐ z ∂w.climate p, P ⟨p,z⟩ := by
  simp only [weather, eventually_iSup, eventually_map]

lemma often {P : Sky G → Prop}
    (h : ∀ p ∈ w.primes, ∀ᵐ z ∂legMeasure G p, P ⟨p,z⟩) :
    ∀ᶠ k in w.weather, P k :=
  w.often_iff.mpr fun p hp => ae_restrict_of_ae (h p hp)

variable {w}

lemma Good.live (h : w.Good) : ∀ᶠ k in w.weather, w.Live k :=
  w.often_iff.mpr fun p hp => (ae_restrict_mem (h.meas p hp)).mono fun _ hz => ⟨hp,hz⟩

variable (w)

def Fair (f : Sky G → ℝ) : Prop :=
  ∀ p ∈ w.primes, Modest (w.climate p) (fun z => f ⟨p,z⟩)

def Clear (f : Sky G → ℝ) : Prop :=
  ∀ p ∈ w.primes, Integrable (fun z => f ⟨p,z⟩) (w.climate p)

variable {w} {f g : Sky G → ℝ}

lemma Clear.fair (h : w.Clear f) : w.Fair f :=
  fun p hp => (h p hp).modest

lemma Fair.zero : w.Fair (fun _ => 0) := fun _ _ => Modest.zero _

lemma Fair.add (h : w.Fair f) (h' : w.Fair g) : w.Fair (fun k => f k + g k) :=
  fun p hp => (h p hp).add (h' p hp)

lemma Fair.sub (h : w.Fair f) (h' : w.Fair g) : w.Fair (fun k => f k - g k) :=
  fun p hp => (h p hp).sub (h' p hp)

lemma Fair.mul (c : ℝ) (h : w.Fair f) : w.Fair (fun k => c * f k) :=
  fun p hp => (h p hp).mul c

lemma Fair.mul' (h : w.Fair f) (c : ℝ) : w.Fair (fun k => f k * c) :=
  (funext fun _ => mul_comm .. : (fun k => c * f k) = fun k => f k * c) ▸ h.mul c

lemma Fair.div (h : w.Fair f) (c : ℝ) : w.Fair (fun k => f k / c) := by
  simpa only [div_eq_mul_inv] using h.mul' c⁻¹

lemma Fair.mono (h : w.Fair f) (d : ∀ᶠ k in w.weather, |g k| ≤ |f k|) : w.Fair g :=
  fun p hp => (h p hp).mono (w.often_iff.mp d p hp)

lemma Fair.below (h : w.Fair f) (d : ∀ᶠ k in w.weather, 0 ≤ g k ∧ g k ≤ f k) : w.Fair g :=
  h.mono (d.mono fun _ h => (abs_of_nonneg h.1).trans_le (h.2.trans (le_abs_self _)))

lemma Fair.congr (h : w.Fair f) (d : f =ᶠ[w.weather] g) : w.Fair g :=
  h.mono (d.mono fun _ h => (congrArg _ h.symm).le)

lemma Fair.sum {ι : Type*} (s : Finset ι) {t : ι → Sky G → ℝ} (h : ∀ i, w.Fair (t i)) :
    w.Fair (fun k => ∑ i ∈ s, t i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Matches

namespace Belt

variable {b a : Band B} (w : Belt b a)

/-- Totalized integral against normalized matches. -/
def air (f : Sky G → ℝ) : ℝ :=
  (∑ p ∈ w.primes, av (w.climate p) (fun z => f ⟨p,z⟩)) / |b.T * a.T|

lemma air_total {f} (h : w.Clear f) :
    w.air f = w.total f / |b.T * a.T| :=
  congrArg (· / _) (Finset.sum_congr rfl fun p hp => av_integrable (h p hp))

variable (f g : Sky G → ℝ)

lemma air_zero : w.air (fun _ => 0) = 0 := by
  unfold air
  simp [show ∀ p, av (w.climate p) (fun _ => 0) = 0 from fun _ => map_zero _]

lemma air_add : w.air (fun k => f k + g k) = w.air f + w.air g := by
  simp only [air,av_add,Finset.sum_add_distrib,add_div]

lemma air_sub : w.air (fun k => f k - g k) = w.air f - w.air g := by
  simp only [air,av_sub,Finset.sum_sub_distrib,sub_div]

lemma air_mul (c : ℝ) : w.air (fun k => c * f k) = c * w.air f := by
  simp only [air,av_mul,← Finset.mul_sum,mul_div_assoc]

lemma air_mul' (c : ℝ) : w.air (fun k => f k * c) = w.air f * c := by
  simp only [mul_comm _ c, air_mul]

lemma air_div (c : ℝ) : w.air (fun k => f k / c) = w.air f / c := by
  simp only [div_eq_mul_inv, air_mul']

lemma air_sum {ι : Type*} (s : Finset ι) (f : ι → Sky G → ℝ) :
    w.air (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, w.air (f i) := by
  simp only [air,av_sum]
  rw [Finset.sum_comm, Finset.sum_div]

lemma air_expect {ι : Type*} (p : FinLaw ι) (f : ι → Sky G → ℝ) :
    w.air (fun k => p.expect fun i => f i k) = p.expect (fun i => w.air (f i)) := by
  simp only [FinLaw.expect_def,air_sum,air_mul]

variable {f g}

lemma air_congr (h : f =ᶠ[w.weather] g) : w.air f = w.air g :=
  congrArg (· / _) (Finset.sum_congr rfl fun p hp =>
    av_congr (w.often_iff.mp h p hp))

lemma air_mono (hf : w.Fair f) (hg : w.Fair g) (h : f ≤ᶠ[w.weather] g) :
    w.air f ≤ w.air g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun p hp => av_mono (hf p hp) (hg p hp) (w.often_iff.mp h p hp))
    (abs_nonneg _)

lemma air_nonneg (hf : w.Fair f) (h : ∀ᶠ k in w.weather, 0 ≤ f k) :
    0 ≤ w.air f :=
  w.air_zero ▸ w.air_mono .zero hf h

/-- Aggregating a local Cauchy–Schwarz bound. -/
lemma air_cs (hf : w.Fair f) (hg : w.Fair g) {cost} (hc : w.Fair cost)
    (h : ∀ᶠ k in w.weather, 0 ≤ f k ∧ 0 ≤ g k ∧ cost k ≤ √(f k) * √(g k)) :
    w.air cost ≤ √(w.air f) * √(w.air g) := by
  rcases le_total (w.air cost) 0 with h₀|h₀
  · exact h₀.trans (by positivity)
  have a := w.air_nonneg hf (h.mono fun _ hk => hk.1)
  have c := w.air_nonneg hg (h.mono fun _ hk => hk.2.1)
  have d : discrim (w.air f) (-(2 * w.air cost)) (w.air g) ≤ 0 := by
    refine discrim_le_zero fun x => ?_
    rcases le_total x 0 with n|n
    · exact add_nonneg (add_nonneg (mul_nonneg a (mul_self_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) n)) c
    have e := w.air_mono (hc.mul (2*x)) ((hf.mul (x^2)).add hg) (h.mono fun k hk => by
      dsimp only
      linear_combination
        2*x * hk.2.2 +
        sq_nonneg (x * √(f k) - √(g k)) +
        x^2 * Real.sq_sqrt hk.1 + Real.sq_sqrt hk.2.1)
    rw [air_add,air_mul,air_mul] at e
    linear_combination e
  rw [← Real.sqrt_mul a]
  refine Real.le_sqrt_of_sq_le ?_
  unfold discrim at d
  linear_combination d / 4

lemma air_triangle (hf : w.Fair f) (hg : w.Fair g) {cost} (hc : w.Fair cost)
    (h : ∀ᶠ k in w.weather, 0 ≤ f k ∧ 0 ≤ g k ∧ √(cost k) ≤ √(f k) + √(g k)) :
    √(w.air cost) ≤ √(w.air f) + √(w.air g) := by
  have a := w.air_nonneg hf (h.mono fun _ hk => hk.1)
  have b := w.air_nonneg hg (h.mono fun _ hk => hk.2.1)
  have e := w.air_cs hf hg ((hc.sub (hf.add hg)).div 2) (h.mono fun k hk => by
    refine ⟨hk.1,hk.2.1,?_⟩
    have d := (Real.sqrt_le_iff.mp hk.2.2).2
    linear_combination (d + Real.sq_sqrt hk.1 + Real.sq_sqrt hk.2.1)/2)
  rw [air_div, air_sub, air_add] at e
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linear_combination 2 * e - Real.sq_sqrt a - Real.sq_sqrt b

end Belt
end OAI.NumberTheory.Langlands.BlochKato.Pump

module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Variation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bidding for a shared event with low-noise offers
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open Filter MeasureTheory
open scoped ENNReal Topology

variable {Ω : Type} (τ : ℝ)

def gain (f : Ω → ℝ) := {ω | τ < f ω}

/-- Fee with a stretch held free. -/
def fee (δ x : ℝ) : ℝ := min x τ + max (x - (τ + δ)) 0

/-- Unit prize: near the boundary we ask -1 rather than +1. -/
def prize (δ x : ℝ) : ℝ := if x ≤ τ then 0 else if x < τ + 2 * δ then -1 else 1

private lemma sample (f d : ℝ) {δ : ℝ} (h : 0 < δ) :
    f + δ * prize τ δ f ≤
      fee τ δ d + (if τ < f then 2 * δ else 0) * (if τ + δ ≤ d then 1 else 0)
        + 3 * max (f - d) 0 := by
  have u := le_max_left (f - d) (0 : ℝ)
  have n := le_max_right (f - d) (0 : ℝ)
  have lo : d - δ ≤ fee τ δ d := by
    unfold fee
    rcases le_total d τ with k | k
    · rw [min_eq_left k]; linarith [le_max_right (d - (τ + δ)) (0 : ℝ)]
    · rw [min_eq_right k]; linarith [le_max_left (d - (τ + δ)) (0 : ℝ)]
  rw [prize]
  split
  · rw [ite_eq_right (by linarith)]
    unfold fee
    rcases le_total d τ with k | k
    · rw [min_eq_left k]; linarith [le_max_right (d - (τ + δ)) (0 : ℝ)]
    · rw [min_eq_right k]; linarith [le_max_right (d - (τ + δ)) (0 : ℝ)]
  · rw [ite_eq_left (show τ < f by linarith)]
    split_ifs <;> linarith

/-- Revenue estimate on a pin-weighted score. -/
lemma prize_pin {T : Type*} [MeasurableSpace T] {m : Measure T} {w d : T → ℝ} (f : ℝ)
    {δ p η : ℝ} (hδ : 0 < δ) (he : 0 < η)
    (nn : ∀ᵐ t ∂m, 0 ≤ w t)
    (one : ∫ t, w t ∂m = 1)
    (iFee : Integrable (fun t => w t * fee τ δ (d t)) m)
    (iHit : Integrable (fun t => w t * (if τ + δ ≤ d t then 1 else 0)) m)
    (iSq : Integrable (fun t => w t * (d t - p) ^ 2) m)
    (noise : (∫ t, w t * (d t - p) ^ 2 ∂m) ≤ η ^ 2) :
    f + δ * prize τ δ f ≤ (∫ t, w t * fee τ δ (d t) ∂m)
      + (if τ < f then 2 * δ else 0) * (∫ t, w t * (if τ + δ ≤ d t then 1 else 0) ∂m)
      + 3 * (max (f - p) 0 + η) := by
  have i : Integrable w m := by
    by_contra h
    rw [integral_undef h] at one
    exact zero_ne_one one
  let loss := max (f - p) 0 + η / 2
  let r := 3 / (2 * η)
  let c := if τ < f then 2 * δ else 0
  have k := integral_mono_ae (i.mul_const (f + δ * prize τ δ f - 3 * loss))
    ((iFee.add (iHit.const_mul c)).add (iSq.const_mul r))
    (nn.mono fun t n => by
      simp only [Pi.add_apply]
      have err : max (f - d t) 0 ≤ loss + (d t - p) ^ 2 / (2 * η) := by
        apply max_le
        · have h : p - d t - η / 2 ≤ (d t - p) ^ 2 / (2 * η) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg (η + d t - p)]
          unfold loss
          linarith [le_max_left (f - p) (0 : ℝ)]
        · exact add_nonneg (add_nonneg (le_max_right ..) (by positivity)) (by positivity)
      have s : f + δ * prize τ δ f - 3 * loss ≤ fee τ δ (d t) +
          c * (if τ + δ ≤ d t then 1 else 0) + r * (d t - p) ^ 2 := by
        have e : r * (d t - p) ^ 2 = 3 * ((d t - p) ^ 2 / (2 * η)) := by unfold r; ring
        rw [e]; dsimp [c]; linarith [sample τ f (d t) hδ]
      exact (mul_le_mul_of_nonneg_left s n).trans (le_of_eq (by ring)))
  rw [integral_mul_const, one, one_mul,
    integral_add' (iFee.add (iHit.const_mul c)) (iSq.const_mul r),
    integral_add' iFee (iHit.const_mul c), integral_const_mul, integral_const_mul] at k
  have k' := mul_le_mul_of_nonneg_left noise (show 0 ≤ r by unfold r; positivity)
  rw [show r * η ^ 2 = 3 * (η / 2) by unfold r; field_simp] at k'
  dsimp only [loss, c] at k
  linarith

variable [MeasurableSpace Ω] {f : Ω → ℝ} {ν : Measure Ω}

namespace Tilt
variable (t : Tilt ν f)
include t

lemma event : MeasurableSet (gain τ f) := measurableSet_lt measurable_const t.meas

variable [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma prize_meas (δ) : Measurable (fun ω => prize τ δ (f ω)) :=
  measurable_const.ite (measurableSet_le t.meas measurable_const)
    (measurable_const.ite (measurableSet_lt t.meas measurable_const) measurable_const)

omit t [MeasurableSpace Ω] in
private lemma bd (δ x) : ‖prize τ δ x‖ ≤ 1 := by unfold prize; split_ifs <;> norm_num

lemma prize_int (δ) : Integrable (fun ω => prize τ δ (f ω)) ν :=
  .of_bound (t.prize_meas τ δ).aestronglyMeasurable 1 (.of_forall fun _ => bd _ _ _)

lemma prize_limit {r : ℝ} (h : r < ν.real (gain τ f)) :
    ∃ δ > 0, r < ∫ ω, prize τ δ (f ω) ∂ν := by
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have c : Tendsto (fun n => ∫ ω, prize τ (u n) (f ω) ∂ν) atTop (𝓝 (ν.real (gain τ f))) := by
    rw [← integral_indicator_one (t.event τ)]
    refine tendsto_integral_of_dominated_convergence _ (fun _ => (t.prize_int τ _).1)
      (integrable_const 1) (fun _ => .of_forall fun _ => bd _ _ _) (.of_forall fun ω => ?_)
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt (f ω) τ with k | k
    · exact .of_forall fun n => by simp [prize, k, gain]
    · filter_upwards [hu'.eventually (gt_mem_nhds (half_pos (sub_pos.mpr k)))] with n hn
      simp [prize, k, k.not_ge, gain, show ¬f ω < τ + 2 * u n by linarith]
  obtain ⟨n, hn⟩ := (c.eventually (lt_mem_nhds h)).exists
  exact ⟨_, hu n, hn⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Choose an offer and accuracies so any threshold reading meeting
the revenue estimate has the desired payoff. -/
theorem threshold {A : Set (Ω → ℝ)} (b : Bids A ν f) {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ A, ∃ δ > 0, ∃ η > 0, ∀ (fee hit : Ω → ℝ) (cost : ℝ),
      Integrable p ν → Integrable fee ν → Integrable hit ν →
      (∀ ω, f ω + δ * prize τ δ (f ω) ≤
        fee ω + (if τ < f ω then 2 * δ else 0) * hit ω
        + 3 * (max (f ω - p ω) 0 + η)) →
      ((∫ ω, fee ω ∂ν) + δ * cost ≤ 0) →
      ν.real (gain τ f) - ε ≤ 2 * (∫ ω in gain τ f, hit ω ∂ν) - cost := by
  obtain ⟨δ, hd, h⟩ := t.prize_limit τ (sub_lt_self _ (half_pos he))
  let η := δ * ε / 12
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨p, k, h'⟩ := b _ hp
  refine ⟨p, k, δ, hd, η, hp, ?_⟩
  intro g y c i j m step cost
  let loss ω := max (f ω - p ω) 0
  have l : Integrable loss ν := (t.integrable.sub i).sup (integrable_const 0)
  have y' := (m.indicator (t.event τ)).const_mul (2 * δ)
  have e := (l.add (integrable_const η)).const_mul 3
  have v := (t.prize_int τ δ).const_mul δ
  have est := integral_mono (t.integrable.add v) ((j.add y').add e) (fun ω => by
    simpa [gain, loss, Set.indicator, apply_ite, ite_mul] using step ω)
  rw [integral_add' t.integrable v, integral_add' (j.add y') e, integral_add' j y',
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add' l (integrable_const η),
    integral_indicator (t.event τ), integral_const, probReal_univ, one_smul, t.mean] at est
  dsimp [loss, η] at est h'
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_lt_mul_of_pos_left h hd]

end Tilt
end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

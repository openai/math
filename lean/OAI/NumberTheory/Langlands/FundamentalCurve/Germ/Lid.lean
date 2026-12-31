module

import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.Langlands.PureSignal
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof

/-!
# Controlled Fourier tails
Alignment vol. input: energy convergence under large symmetric truncation
for profiles with a common square summable spectrum-envelope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ
open _root_.MeasureTheory TimeGroup ArithmeticIntersections Filter Topology
open scoped Analysis.Langlands.Frobenius ENNReal
variable {G : Type} [Group G] [TopologicalSpace G]
  (M : UDual G → Measure ℝ)

def fee (p : TimeMode G) : ℝ := p.predicted M / 2

lemma fee_nn (p : TimeMode G) : 0 ≤ fee M p :=
  div_nonneg (p.predicted_nonneg M) (by norm_num)

lemma fee_pos (p : TimeMode G) : 0 < fee M p ↔ 0 < p.cost M :=
  (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).trans
    (mul_pos_iff_of_pos_left p.weight_pos).symm

lemma fee_mono (p : TimeMode G) {a b : ℝ} (ha : 0 ≤ a) (hab : 0 < p.cost M → a ≤ b) :
    fee M p * a ^ 2 ≤ fee M p * b ^ 2 := by
  rcases (fee_nn M p).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha (hab ((fee_pos ..).mp hp)) _) hp.le

/-- Nonnegative finite-norm envelope. -/
structure Lid (f : TimeMode G → ℝ) : Prop where
  nn (p) : 0 ≤ f p
  summable : Summable (fun p => fee M p * (f p) ^ 2)

variable {M}
namespace Lid
variable {f g : TimeMode G → ℝ}

lemma smaller (h : Lid M f) (nn : ∀ p, 0 ≤ g p) (le : ∀ p, 0 < p.cost M → g p ≤ f p) :
    Lid M g :=
  ⟨nn, h.summable.of_nonneg_of_le (fun p => mul_nonneg (fee_nn M p) (sq_nonneg _))
    (fun p => fee_mono M p (nn p) (le p))⟩

lemma add (h : Lid M f) (k : Lid M g) : Lid M (fun p => f p + g p) where
  nn p := add_nonneg (h.nn p) (k.nn p)
  summable := by
    refine ((h.summable.add k.summable).mul_left 2).of_nonneg_of_le
      (fun p => mul_nonneg (fee_nn M p) (sq_nonneg _)) fun p => ?_
    linarith [mul_nonneg (fee_nn M p) (sq_nonneg (f p - g p))]

lemma mul (h : Lid M f) {a : ℝ} (ha : 0 ≤ a) : Lid M (fun p => a * f p) where
  nn p := mul_nonneg ha (h.nn p)
  summable := (h.summable.mul_left (a ^ 2)).congr fun p => by ring

lemma dual (h : Lid M f) (hs : WaveSpectrum M) : Lid M (fun p => f p.dual) where
  nn p := h.nn _
  summable := by
    have hi : Function.Involutive (TimeMode.dual (G := G)) := TimeMode.dual_dual
    exact (h.summable.comp_injective hi.injective).congr
      (fun p => by simp [fee, hs.predicted_dual])

lemma zero : Lid M (fun _ => 0) := ⟨fun _ => le_rfl, by simp⟩

open scoped Classical in
lemma sum {ι : Type} {f : ι → TimeMode G → ℝ} (s : Finset ι) (h : ∀ i, Lid M (f i)) :
    Lid M (fun p => ∑ i ∈ s, f i p) :=
  Finset.induction_on s (by simpa using (zero (M := M)))
    (fun i s hi ih => by simpa [hi] using (h i).add ih)

end Lid

open scoped Classical in
/-- Rate of decay on one angular mode. -/
def rad (ρ : UDual G) (p : TimeMode G) : ℝ :=
  if p.1 = ρ then (1 + |p.2|)⁻¹ else 0

lemma lid_rad (hs : WaveSpectrum M) (ρ : UDual G) : Lid M (rad ρ) where
  nn p := by unfold rad; split <;> positivity
  summable := by
    classical
    let f (t : ℝ) := ((1 + |t|)⁻¹) ^ 2
    let g (t : ℝ) := (M ρ).real {t} * f t
    have h : Summable g := by
      refine summable_of_sum_le (c := ∫ t, f t ∂M ρ)
        (fun t => mul_nonneg measureReal_nonneg (sq_nonneg _)) fun s => ?_
      simp_rw [g, ← smul_eq_mul, ← integral_singleton (μ := M ρ) f]
      rw [← integral_biUnion_finset]
      · exact setIntegral_le_integral (hs.decay ρ) (.of_forall fun _ => sq_nonneg _)
      · exact fun _ _ => measurableSet_singleton _
      · exact fun _ _ _ _ => Set.disjoint_singleton.mpr
      · exact fun _ _ => (hs.decay ρ).integrableOn
    have hi : Function.Injective (fun t => ((ρ, t) : TimeMode G)) :=
      fun _ _ e => congrArg Prod.snd e
    apply (hi.summable_iff _).mp
    · refine (h.mul_left (ρ.dim / (2 * Real.pi) / 2)).congr fun t => ?_
      simp [Function.comp, rad, g, f, fee, TimeMode.predicted, TimeMode.dim]
      ring
    · rintro ⟨σ, t⟩ hp
      have hne : σ ≠ ρ := by rintro rfl; exact hp ⟨t, rfl⟩
      simp [rad, hne]

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] (M)

def term (P : LProfile G) (p : TimeMode G) : ℝ := fee M p * ‖P.coord p‖ ^ 2

lemma term_nn (P : LProfile G) (p : TimeMode G) : 0 ≤ term M P p :=
  mul_nonneg (fee_nn M p) (sq_nonneg _)

def bill (P : LProfile G) : ℝ := ∑' p, term M P p

lemma bill_nn (P : LProfile G) : 0 ≤ bill M P := tsum_nonneg (term_nn M P)

lemma bill_rev (P : LProfile G) : bill M P.rev = bill M P := by simp [bill, term]

lemma norm_dual (P : LProfile G) (p : TimeMode G) :
    ‖P.coord p.dual‖ = ‖P.coord p‖ := by
  simpa only [P.csig_conj, atMode_csig, norm_star] using (norm_atMode_conj p P.integrable_csig).symm

def stop (P : LProfile G) (T : ℝ) : LProfile G := .ofProfile (P.trunc T) (P.trunc_lower T)

lemma stop_apply (P : LProfile G) (T : ℝ) (z) :
    stop P T z = if |z.1.toAdd| < T then P z else 0 := by
  simp [stop, LProfile.trunc_coe, Set.indicator]

lemma stop_add (P Q : LProfile G) (T : ℝ) : stop (P + Q) T = stop P T + stop Q T := by
  ext z; simp only [stop_apply, LProfile.add_apply]; split <;> simp

lemma stop_rev (P : LProfile G) (T : ℝ) : stop P.rev T = (stop P T).rev := by
  ext z; simp [stop_apply, mul_ite]

private lemma norm_stop (P : LProfile G) (T : ℝ) (p : TimeMode G) :
    ‖(stop P T).coord p‖ = ‖sample (clip 0 T P.csig) p.1 p.2‖ := by
  have e : clip 0 T P.csig = (stop P T).csig := by
    funext z
    simp only [clip, LProfile.csig, LProfile.signal, stop_apply, sub_zero]
    split <;> simp
  rw [e, ← norm_star ((stop P T).coord p), ← atMode_csig]; rfl

lemma tendsto_stop (P : LProfile G) (p : TimeMode G) :
    Tendsto (fun T => ‖(stop P T).coord p‖) atTop (𝓝 ‖P.coord p‖) := by
  simp_rw [norm_stop]
  rw [← norm_star (P.coord p), ← atMode_csig]
  exact (tendsto_clip_sample P.integrable_csig ..).norm

/-- Eventual uniform envelope for late truncations. -/
def Good (P : LProfile G) : Prop :=
  ∃ f, Lid M f ∧ ∀ᶠ T in atTop, ∀ p, 0 < p.cost M → ‖(stop P T).coord p‖ ≤ f p

variable {M} {P Q R : LProfile G}

lemma coord_congr (he : P =ᵐ[kappa G] Q) (p : TimeMode G) :
    P.coord p = Q.coord p :=
  integral_congr_ae (he.mono fun z hz => by dsimp; rw [hz])

namespace Good

lemma rev (h : Good M P) : Good M P.rev := by simpa [Good, stop_rev] using h

lemma add (h : Good M P) (k : Good M Q) : Good M (P + Q) := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, k⟩ := k
  refine ⟨_, hf.add hg, ?_⟩
  filter_upwards [h, k] with T hT kT p hp
  rw [stop_add, LProfile.coord_add]
  exact (norm_add_le ..).trans (add_le_add (hT p hp) (kT p hp))

lemma of_add (h : Good M R) (k : Good M P) (he : (P + Q : LProfile G) =ᵐ[kappa G] R) :
    Good M Q := by
  obtain ⟨_, hf, h⟩ := h
  obtain ⟨_, hg, k⟩ := k
  refine ⟨_, hf.add hg, ?_⟩
  filter_upwards [h, k] with T hT kT p hp
  have hs : stop (P + Q) T =ᵐ[kappa G] stop R T := by
    filter_upwards [he] with z hz
    rw [stop_apply, stop_apply, hz]
  have e := coord_congr hs p
  rw [stop_add, LProfile.coord_add] at e
  rw [show (stop Q T).coord p = (stop R T).coord p - (stop P T).coord p by rw [← e]; abel]
  exact (norm_sub_le ..).trans (add_le_add (hT p hp) (kT p hp))

lemma summable (h : Good M P) : Summable (term M P) := by
  obtain ⟨f, hf, h⟩ := h
  exact (hf.smaller (fun p => norm_nonneg (P.coord p)) (fun p hp =>
    le_of_tendsto (tendsto_stop P p) (h.mono fun T hT => hT p hp))).summable

lemma tendsto_bill (h : Good M P) :
    Tendsto (fun T => bill M (stop P T)) atTop (𝓝 (bill M P)) := by
  obtain ⟨f, hf, h⟩ := h
  apply tendsto_tsum_of_dominated_convergence hf.summable
  · exact fun p => tendsto_const_nhds.mul ((tendsto_stop P p).pow 2)
  filter_upwards [h] with T hT p
  rw [Real.norm_of_nonneg (term_nn ..)]
  exact fee_mono M p (norm_nonneg _) (hT p)

lemma stop_energy (h : Good M P) (hs : WaveSpectrum M) :
    ∀ᶠ T in atTop, spectralEnergy M (stop P T).csig =
      ENNReal.ofReal (bill M (stop P T)) := by
  obtain ⟨f, hf, h⟩ := h
  filter_upwards [h] with T hT
  have sm : Summable (term M (stop P T)) :=
    (hf.smaller (fun _ => norm_nonneg _) hT).summable
  rw [hs.energy, bill, ENNReal.ofReal_tsum_of_nonneg (term_nn M _) sm]
  simp [atMode_csig, term, fee]

lemma stopped (h : Summable (term M P)) (hP : ∀ᶠ T in atTop, stop P T = P) :
    Good M P :=
  ⟨_, ⟨fun _ => norm_nonneg _, h⟩, hP.mono fun T he p _ => by rw [he]⟩

lemma stopped_energy (hs : WaveSpectrum M) (h : spectralEnergy M P.csig ≠ ∞)
    (hP : ∀ᶠ T in atTop, stop P T = P) : Good M P := by
  simp only [hs.energy, atMode_csig, norm_star] at h
  exact stopped ((ENNReal.summable_toReal h).congr
    (fun p => ENNReal.toReal_ofReal (term_nn ..))) hP

lemma pure_wave (hs : WaveSpectrum M) {p : TimeMode G} (h : PureWave M p P) :
    Good M P := by
  classical
  obtain ⟨s, ht⟩ := h.csig.clip.tail
  choose C hC using h.csig.clip.decay
  refine ⟨_, Lid.sum s (fun ρ => (lid_rad hs ρ).mul (abs_nonneg (C ρ))), .of_forall ?_⟩
  intro T q _
  rw [norm_stop]
  have nn (ρ) := mul_nonneg (abs_nonneg (C ρ)) ((lid_rad hs ρ).nn q)
  by_cases hq : q.1 ∈ s
  · apply le_trans _ (Finset.single_le_sum (fun ρ _ => nn ρ) hq)
    rw [rad, ite_eq_left rfl, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (hC ..).trans (le_abs_self _)
  rw [ht _ hq, norm_zero]
  exact Finset.sum_nonneg fun ρ _ => nn ρ

lemma zero : Good M 0 := by
  refine stopped ?_ (.of_forall ?_)
  · exact summable_zero.congr (by simp [term])
  intro T; ext z; simp [stop_apply]

end Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ

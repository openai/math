module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import Mathlib.Analysis.Analytic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Mean

/-!
# Subharmonicity of determinant and specifications for sector estimates
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol
open Potential _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter MeasureTheory
open scoped ENNReal Topology

open Metric

universe u v

variable {P : Probe.{u}} [P.Saturated] {ι : Type v}

theorem NSeries.subharmonic {Y : Entire (Ban ℂ P)} {f : Y ⟶ Y}
    (h : NSeries (f - 𝟙 _)) :
    Subharmonic (ld f) := by
  exact JImpl.subharmonic h

variable {X : ι → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i}

theorem Sector.subharmonic (h : Sector f) (i : ι) :
    Subharmonic (ld (f i)) := (h.nuc i).subharmonic

lemma abs_eq_add (x : EReal) : x.abs = x.toENNReal + (-x).toENNReal := by
  induction x
  · simp
  · rename_i x
    rcases le_total 0 x with h | h
    · simp [EReal.abs_def, abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    · simp [EReal.abs_def, abs_of_nonpos h, ENNReal.ofReal_of_nonpos h]
  · simp

lemma continuous_eabs : Continuous EReal.abs := by
  simp_rw [show EReal.abs = _ from funext abs_eq_add]
  exact EReal.continuous_toENNReal.add (EReal.continuous_toENNReal.comp continuous_neg)

theorem measurable_absSum [Countable ι] (h : ∀ i, NSeries (f i - 𝟙 _)) :
    Measurable (absSum f) :=
  Measurable.tsum fun i ↦ continuous_eabs.measurable.comp (h i).subharmonic.measurable

theorem measurable_pot {Y : ℤ → Entire (Ban ℂ P)} {g : ∀ i, Y i ⟶ Y i}
    (h : ∀ i, NSeries (g i - 𝟙 _)) :
    Measurable (pot g) :=
  Measurable.tsum fun i ↦ measurable_const.mul (h i).subharmonic.measurable_toReal

/-- Universal quantitative sector estimates. -/
structure Bounds (C : ℝ) : Prop where
  pos : 0 < C
  halfplane {P : Probe.{u}} [P.Saturated] {ι : Type v} [Countable ι]
      {X : ι → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i} (hn : ∀ i, NSeries (f i - 𝟙 _))
      {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ {z | 0 < z.re})
      {K : ℝ} (hK : 0 ≤ K)
      (h : ∀ z : ℂ, 0 < z.re → ∀ t : ℝ, 0 ≤ t →
        jointCost f (φ z) t ≤ ENNReal.ofReal (K * Real.exp (t / 4) / (1 + ‖z‖)^3)) :
    ∫⁻ z in {z | 0 < z.re}, absSum f (φ z) ≤ ENNReal.ofReal (C*K)
  sector {P : Probe.{u}} [P.Saturated] {ι : Type v} [Countable ι]
      {X : ι → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i} (hn : ∀ i, NSeries (f i - 𝟙 _))
      {x : ℂ} {K H : ℝ} (hK : 0 ≤ K) (h : Decay f x K) (hH : 1 ≤ H) :
    ∫⁻ z in closedBall (x + H) (H/2), absSum f z ≤ ENNReal.ofReal (C*K)
  disk {P : Probe.{u}} [P.Saturated] {ι : Type v} [Countable ι]
      {X : ι → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i} (hn : ∀ i, NSeries (f i - 𝟙 _))
      {c : ℂ} {K H M : ℝ} (hK : 0 ≤ K) (h : Decay f (c + H) K) (hH : 1 ≤ H)
      (hM : 0 ≤ M)
      (hg : ∀ z ∈ closedBall c (100*H), ∀ t : ℝ, 0 ≤ t →
        jointCost f z t ≤ ENNReal.ofReal (M * Real.exp (t / 4))) :
    (∫⁻ z in closedBall c H, absSum f z ≤ ENNReal.ofReal (C*(M+K)*H^2)) ∧
      ∑' i, riesz (ld (f i)) (closedBall c H) ≤ ENNReal.ofReal (C*(M+K))

/-- Qualitative global conclusions. -/
structure Global (f : ∀ i, X i ⟶ X i) : Prop where
  ae : ∀ᵐ z ∂volume, Regular f z
  polar : ∃ g : ℂ → EReal, Subharmonic g ∧
    (∀ z, g z ≠ ⊥ ↔ Regular f z) ∧
    ∀ z, Regular f z → g z = ↑(∑' i, (ld (f i) z).toReal)
  majorant : Normalized (fun z ↦ (absSum f z).toReal)
  curvature : HasCurvature (fun z ↦ ∑' i, (ld (f i) z).toReal)
    (.ofMeasure (Measure.sum fun i ↦ riesz (ld (f i))))

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer

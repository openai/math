module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
import OAI.NumberTheory.Langlands.ArtinBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.LieTheory.Langlands.Local
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Artin comparison for the wave
-/

public section

open MeasureTheory
open scoped ContDiff Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open LieTheory.Langlands

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

omit [IsGalois ℚ K] in
private lemma induction_char {P : (Gal(K/ℚ) → ℂ) → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (simple : ∀ ρ : UDual Gal(K/ℚ), P ρ.char)
    (X : FRep ℂ Gal(K/ℚ)) : P X.char := by
  induction X using FRep.ses_induction with
  | zero X hz =>
    rwa [((X.iso_zero_iff).mpr hz).char, FRep.char_zero]
  | step A B C e ha ih =>
    rw [e.char]
    refine add _ _ ?_ ih
    have hc : A.IsContinuous := fun _ _ ↦ continuous_of_discreteTopology
    obtain ⟨U,hU⟩ := hc.unitary
    have h := hU.trans U.cl_iso.symm
    let ρ : UDual Gal(K/ℚ) := ⟨U.cl, h.simple.mp ha⟩
    have h' : A.char = ρ.char := h.char.trans ρ.urep.char_rep
    rw [h']
    exact simple _

variable [ArtinComparison]

private lemma induction_artin {P : (Gal(K/ℚ) → ℂ) → ExplicitData → Prop}
    (zero : P 0 0)
    (add : ∀ f g D E, P f D → P g E → P (f + g) (D + E))
    (simple : ∀ ρ : UDual Gal(K/ℚ), P ρ.char (artinExplicit ρ.char))
    (X : FRep ℂ Gal(K/ℚ)) : P X.char (artinExplicit X.char) := by
  have : ∃ D, IsArtinExplicit X.char D ∧ P X.char D := by
    refine induction_char (P := fun f ↦ ∃ D, IsArtinExplicit f D ∧ P f D)
      ⟨0, .zero, zero⟩ ?_ (fun ρ ↦ ⟨_, ArtinComparison.spec ρ, simple ρ⟩) X
    rintro f g ⟨D,hD,hf⟩ ⟨E,hE,hg⟩
    exact ⟨_, hD.add hE, add _ _ _ _ hf hg⟩
  obtain ⟨D,hD,hd⟩ := this
  rwa [hD.artinExplicit_eq]

lemma ArtinComparison.spec_char (X : FRep ℂ Gal(K/ℚ)) :
    IsArtinExplicit X.char (artinExplicit X.char) :=
  induction_artin .zero (fun _ _ _ _ ↦ IsArtinExplicit.add) ArtinComparison.spec X

/-- P1 theorem uni:artin. -/
theorem IsLieWave.artin
    {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
    {W : LieWave Gal(K/ℚ)} (hw : IsLieWave S h W)
    (hm : MatchesFrob K S h) (X : FRep ℂ Gal(K/ℚ))
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    W.L (fun z ↦ f z.1.toAdd * X.char z.2) = (artinExplicit X.char).trace f := by
  have : IsCompactLie Gal(K/ℚ) := .mk
  have ht (χ : Gal(K/ℚ) → ℂ) :
      IsGroupTest (fun z : TimeGroup Gal(K/ℚ) ↦ f z.1.toAdd * χ z.2) := by
    have h1 := TimeGroup.isGroupTest_time (G := Gal(K/ℚ)) hf hc
    refine ⟨h1.smooth.mul ?_, h1.hasCompactSupport.mul_right⟩
    refine isC_iff_isCAt.mpr fun z ↦
      (isCAt_const (c := χ z.2)).congr_of_eventuallyEq ?_
    exact (continuous_snd.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 z.2, x = z.2 by simp [nhds_discrete])).mono
      (fun _ ↦ congrArg χ)
  refine induction_artin (P := fun χ D ↦ W.L (fun z ↦ f z.1.toAdd * χ z.2) = D.trace f)
    ?_ ?_ ?_ X
  · simpa using! hw.smul 0 (ht 0)
  · intro a b D E ha hb
    simpa only [Pi.add_apply, mul_add, ExplicitData.add_trace _ _ hc, ← ha, ← hb]
      using! hw.add (ht a) (ht b)
  · intro ρ
    rw [hw.char ρ hf hc]
    exact ArtinComparison.smooth hw.spectrum hm ρ hf hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections

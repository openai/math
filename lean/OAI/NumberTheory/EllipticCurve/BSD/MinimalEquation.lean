module

public import Mathlib
public import OAI.NumberTheory.EllipticCurve.BSD.HeightComparison
public import OAI.NumberTheory.EllipticCurve.BSD.MinimalFactors
public import OAI.NumberTheory.EllipticCurve.TateShafarevich.AllPlaces
import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.PadicTamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Mount
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.BridgeAI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Finish

noncomputable section

namespace OAI.NumberTheory.EllipticCurve.BSD

open OAI.NumberTheory.BirchSwinnertonDyer
open BirchSwinnertonDyer.BSD.Common BirchSwinnertonDyer.BSD.Common.Cubic
open BirchSwinnertonDyer.BSD.Comparator.Elliptic BSDSpec.Elliptic
open _root_.WeierstrassCurve CategoryTheory
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

open OAI.AlgebraicGeometry Rational TateShafarevich

private lemma intrinsic_value (C : VariableChange ℚ) (m : IsGloballyMinimal (C • E)) :
    (ec (C • E)).B =
      ((C • E).baseChange ℝ).omegaIntegral * (ec E).regulator *
      Nat.card (LocallyTrivialClasses E) / (Nat.card (mordellWeilTorsion E) : ℝ)^2 *
      (∏ᶠ p, tamagawaNumber E p : ℕ) := by
  let i : (ec (C • E)).toGS ≅ (ec E).toGS := Change.iso C rfl
  have htors : (ec (C • E)).torsCount = Nat.card (mordellWeilTorsion E) := by
    rw [AV.torsCount_congr _ (ec E).toAV (GS.isoPt i (algebraMap ℚ ℚ)), ← torsCount]
    unfold torsion
    rw [← Submodule.torsion_int]
    rfl
  have hsha : Nat.card (ec (C • E)).Sha = Nat.card (LocallyTrivialClasses E) :=
    Nat.card_congr ((GS.shaCongr i).toEquiv.trans
      ((shaEquiv E).symm.trans (allPlacesEquiv E).symm))
  obtain ⟨_, P, hP⟩ := has_basis (C • E)
  have minimal : Minimal (C • E) := fun p => m.2 p
  rw [← arithmeticValue_eq _ minimal hP (period_on_minimal _ m),
    arithmeticValue, regulator_eq _ P hP, regulator_change, torsCount,
    Nat.card_congr (shaEquiv (C • E))]
  change _ * _ * (Nat.card (ec (C • E)).Sha : ℝ) / _ * _ = _
  rw [hsha, htors]
  simp_rw [local_factor_eq E C m]

private lemma entire_eq {L : ℂ → ℂ} (h : EntireL E L) : L = (ec E).entireL :=
  ((ec E).entireL_eq_of h.1 (fun s hs => (h.2 s hs).trans (LSeries_eq E hs))).symm

/-- Compute the leading coefficient on a minimal equation, transporting the
regulator and the orders of Sha and torsion to the original curve. -/
private lemma minimal_value {L : ℂ → ℂ} (hL : EntireL E L)
    (C : VariableChange ℚ) (m : IsGloballyMinimal (C • E)) :
    let r := Module.finrank ℤ E.toAffine.Point
    iteratedDeriv r L 1 / r.factorial =
      (((C • E).baseChange ℝ).omegaIntegral * (ec E).regulator *
        Nat.card (LocallyTrivialClasses E) / (Nat.card (mordellWeilTorsion E) : ℝ)^2 *
        (∏ᶠ p, tamagawaNumber E p : ℕ) : ℝ) := by
  have h : EntireL (C • E) L := ⟨hL.1, fun s hs => (hL.2 s hs).trans (invariant E C s hs)⟩
  let i : (ec (C • E)).toGS ≅ (ec E).toGS := Change.iso C rfl
  have hr : (ec (C • E)).rank = Module.finrank ℤ E.toAffine.Point :=
    (AV.rank_congr _ _ (GS.isoPt i (algebraMap ℚ ℚ))).trans (rank_points E).symm
  dsimp only
  rw [entire_eq _ h, ← hr, (BirchSwinnertonDyer.BSD.P6.Interpolation.bsd (ec (C • E))).2.2.2, intrinsic_value E C m]

/-- Strong Birch–Swinnerton-Dyer over ℚ. The arithmetic data exist, and the leading
coefficient formula holds for every choice of minimal equation and lattice basis.
The period includes the entire real locus. The pairing uses the height for `2[0]`. -/
public theorem strong_bsd :
    let r := Module.finrank ℤ E.toAffine.Point
    let Continues (L : ℂ → ℂ) := Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
    Module.Finite ℤ E.toAffine.Point ∧
    Finite (mordellWeilTorsion E) ∧
    Finite (LocallyTrivialClasses E) ∧
    Nonempty (Module.Basis (Fin r) ℤ (MordellWeilLattice E)) ∧
    (∃! b, IsNeronTatePairing E b) ∧
    (∃ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E)) ∧
    (∃! c, HasTamagawaNumbers E c) ∧
    (∀ c, HasTamagawaNumbers E c → {p | c p ≠ 1}.Finite ∧ ∀ p, 0 < c p) ∧
    (∃! L, Continues L) ∧
    ∀ L, Continues L → analyticOrderAt L 1 = r ∧
      ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
      ∀ c, HasTamagawaNumbers E c →
      ∀ b, IsNeronTatePairing E b →
      ∀ e : Module.Basis (Fin r) ℤ (MordellWeilLattice E),
        let Ω := ((C • E).baseChange ℝ).omegaIntegral
        let R := (Matrix.of fun i j => b (e i) (e j)).det
        iteratedDeriv r L 1 / r.factorial =
          ((Ω * R * Nat.card (LocallyTrivialClasses E) * (∏ᶠ p, c p : ℕ) /
            (Nat.card (mordellWeilTorsion E) : ℝ) ^ 2 : ℝ) : ℂ) := by
  have hf := points_finite E
  have hs := (BirchSwinnertonDyer.BSD.P6.Interpolation.bsd (ec E)).1
  refine ⟨hf, ?_, ?_, ?_, exists_pairing E, (localFactorFormulas E).exists_globallyMinimal,
    ?_, ?_, ?_, ?_⟩
  · have h := torsion_finite E
    unfold torsion at h
    rw [← Submodule.torsion_int] at h
    exact h
  · exact Finite.of_equiv _ ((allPlacesEquiv E).trans (shaEquiv E)).symm
  · rw [← finrank_mordellWeilLattice E]
    exact ⟨Module.finBasis ℤ _⟩
  · exact ⟨tamagawaNumber E, (hasTamagawaNumbers_iff E).mpr rfl,
      fun _ h => (hasTamagawaNumbers_iff E).mp h⟩
  · intro c hc
    rw [(hasTamagawaNumbers_iff E).mp hc]
    refine ⟨(localFactorFormulas E).finite_support, fun p => ?_⟩
    have : Fact p.val.Prime := ⟨p.prop⟩
    unfold tamagawaNumber baseChange
    exact OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.tamagawaNumber_pos _
  · exact ⟨(ec E).entireL, ⟨(ec E).entireL_differentiable, fun s hs =>
      ((ec E).entireL_eq_L hs).trans (LSeries_eq E hs).symm⟩, fun _ h => entire_eq E h⟩
  · intro L hL
    constructor
    · rw [entire_eq E hL, rank_points, (BirchSwinnertonDyer.BSD.P6.Interpolation.bsd (ec E)).2.2.1]
    · intro C m c hc b hb e
      dsimp only
      rw [determinant E hb e, (hasTamagawaNumbers_iff E).mp hc, minimal_value E hL C m]
      congr 1
      ring

end OAI.NumberTheory.EllipticCurve.BSD

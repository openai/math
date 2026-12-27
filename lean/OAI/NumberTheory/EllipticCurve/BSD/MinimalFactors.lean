module

public import OAI.NumberTheory.EllipticCurve.Rational.LocalFactorFormulas
public import OAI.AlgebraicGeometry.WeierstrassCurve.RealDifferentialDensity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Integral
import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.NonsingularReduction
import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.ReductionIndex
import Mathlib

noncomputable section

namespace OAI.NumberTheory.EllipticCurve.BSD

open _root_.WeierstrassCurve IsLocalRing MeasureTheory
open OAI.AlgebraicGeometry
open OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic
open OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
open scoped Classical

private lemma reduction {p : ℕ} [Fact p.Prime] (M : WeierstrassCurve ℤ_[p])
    (P : (M.baseChange ℚ_[p]).toAffine.Point) :
    HasNonsingularReduction M ℚ_[p] P ↔ Component.good (M.baseChange ℚ_[p]) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    have test (a b : ℤ_[p]) (h : M.toAffine.Equation a b) :
        (M.map (residue ℤ_[p])).toAffine.Nonsingular (residue ℤ_[p] a) (residue ℤ_[p] b) ↔
        Component.test (M.baseChange ℚ_[p]) a b := by
      rw [Affine.nonsingular_iff', and_iff_right (h.map _)]
      unfold Component.test
      rw [imp_iff_right a.prop, imp_iff_right b.prop, or_comm]
      have k (z : ℤ_[p]) : residue ℤ_[p] z ≠ 0 ↔ ‖algebraMap ℤ_[p] ℚ_[p] z‖ = 1 :=
        (residue_ne_zero_iff_isUnit z).trans PadicInt.isUnit_iff
      have y' := k (2*b + M.a₁*a + M.a₃)
      have x' := k (M.a₁*b - (3*a^2 + 2*M.a₂*a + M.a₄))
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at x' y'
      exact or_congr y' x'
    have eqn (a b : ℤ_[p]) (ha : algebraMap ℤ_[p] ℚ_[p] a = x)
        (hb : algebraMap ℤ_[p] ℚ_[p] b = y) : M.toAffine.Equation a b :=
      (Affine.map_equation M.toAffine (f := algebraMap ℤ_[p] ℚ_[p])
        (fun _ _ => PadicInt.ext) a b).mp (by rw [ha, hb]; exact h.1)
    rw [Component.good]
    constructor
    · intro g hx hy
      let a : ℤ_[p] := ⟨x,hx⟩
      let b : ℤ_[p] := ⟨y,hy⟩
      exact (test a b (eqn a b rfl rfl)).mp (g a b rfl rfl) hx hy
    · intro g a b ha hb
      apply (test a b (eqn a b ha hb)).mpr
      rw [PadicInt.algebraMap_apply] at ha hb
      rwa [ha, hb]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

public theorem local_factor_eq (C : VariableChange ℚ) (m : Rational.IsGloballyMinimal (C • E))
    (p : Nat.Primes) :
    Rational.tamagawaNumber E p = tamagawa (C • E) p := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  let V := (C • E).baseChange ℚ_[p]
  have hm : V.IsMinimal ℤ_[p] := m.2 p
  obtain ⟨M, hM⟩ := Component.has_model hm
  have hmin : IsMinimalFor M (E.baseChange ℚ_[p]) := by
    refine ⟨by rw [hM] at hm; exact hm, C.map (algebraMap ℚ ℚ_[p]), ?_⟩
    unfold baseChange
    rw [map_variableChange]
    exact hM
  have hi : HasNonsingularReductionIndex M ℚ_[p] (Rational.tamagawaNumber E p) :=
    ((Rational.localFactorFormulas E).atPrime p).hasIndex M hmin
  obtain ⟨H, h, i⟩ := hi
  have h' : ∃ H : AddSubgroup V.toAffine.Point, (∀ x, x ∈ H ↔ Component.good V x) ∧
      H.index = Rational.tamagawaNumber E p := by
    rw [hM]
    exact ⟨H, fun x => (h x).trans (reduction M x), i⟩
  obtain ⟨G, hg, hg'⟩ := h'
  have eq : G = smoothSubgroup (C • E) p := by
    ext x
    rw [hg, (component (E := C • E) (fun q => m.2 q) p).1 x]
    cases x <;> rfl
  rw [← hg', eq]
  rfl

public theorem period_on_minimal (m : Rational.IsGloballyMinimal E) :
    IsPeriod E (E.baseChange ℝ).omegaIntegral := by
  apply ((period_integral E inferInstance (fun p => m.2 p)).2 _).mpr
  rw [WeierstrassCurve.omegaIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 1
    ext x
    rw [WeierstrassCurve.omegaDensity_eq, div_eq_mul_inv]
    have he : ((E.baseChange ℝ).twoTorsionPolynomial.toPoly.eval x) = radicand E x := by
      simp [twoTorsionPolynomial, Cubic.toPoly, radicand, b₂, b₄, b₆]
      ring
    rw [he]
  · intro x hx
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hx), div_zero]

end OAI.NumberTheory.EllipticCurve.BSD

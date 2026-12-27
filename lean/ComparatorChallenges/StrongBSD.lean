module

public import Mathlib

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.WeierstrassCurve

open OAI.AlgebraicGeometry _root_.WeierstrassCurve MeasureTheory

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) in
/-- Denominator of the invariant differential in affine coordinates. -/
def omegaDenom : R := 2 * y + W.a₁ * x + W.a₃

variable (W : WeierstrassCurve ℝ)

/-- The y coordinates of the real points above `x`. -/
abbrev RealFiber (x : ℝ) := {y : ℝ // W.toAffine.Equation x y}

/-- Sum the absolute Weierstrass differential over one fiber. At a vertical
tangent the summand is zero by convention. -/
def omegaDensity (x : ℝ) : ℝ :=
  ∑' y : W.RealFiber x, |W.omegaDenom x y.val|⁻¹

/-- The integral of the absolute Weierstrass differential. -/
def omegaIntegral : ℝ := ∫ x, W.omegaDensity x ∂volume

end OAI.AlgebraicGeometry.WeierstrassCurve

namespace OAI.NumberTheory.EllipticCurve

open Filter Height
open scoped Topology

variable {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k)

abbrev mordellWeilTorsion : Submodule ℤ E.toAffine.Point :=
  Submodule.torsion ℤ E.toAffine.Point

abbrev MordellWeilLattice := E.toAffine.Point ⧸ mordellWeilTorsion E

abbrev LatticeBilinearForm := MordellWeilLattice E →ₗ[ℤ] MordellWeilLattice E →ₗ[ℤ] ℝ

variable [AdmissibleAbsValues k]

/-- Symmetry and the x-height normalization on rational points. -/
def IsNeronTatePairing (b : LatticeBilinearForm E) : Prop :=
  (∀ x y, b x y = b y x) ∧ ∀ P : E.toAffine.Point,
    Tendsto (fun j : ℕ => ((2 ^ j : ℕ) • P).naiveHeight / 4 ^ j) atTop
      (𝓝 (b (Submodule.Quotient.mk P) (Submodule.Quotient.mk P)))

end OAI.NumberTheory.EllipticCurve

namespace OAI.NumberTheory.EllipticCurve.TateShafarevich

open IsDedekindDomain NumberField WeierstrassCurve.Affine
open scoped Classical NumberField

universe u

variable {k : Type u} [Field k] (E : WeierstrassCurve k)

/-- The restricted cocycle is a coboundary over `L`, for every choice of
embedding of algebraic closures. -/
def IsCoboundaryOver
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point)
    (L : Type u) [Field L] [Algebra k L] : Prop :=
  ∀ j : AlgebraicClosure k →ₐ[k] AlgebraicClosure L,
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure L)).Point,
      ∀ (σ : Gal(AlgebraicClosure L/L)) (τ : Gal(AlgebraicClosure k/k)),
        (∀ x, j (τ x) = σ (j x)) →
        Point.map j (z τ) = Point.map (σ.toAlgHom.restrictScalars k) P - P

/-- Continuous cocycles locally trivial at every place. -/
def IsLocallyTrivialCocycle [NumberField k]
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point) : Prop :=
  IsLocallyConstant z ∧
  (∀ σ τ, z (σ * τ) = z σ + Point.map σ.toAlgHom (z τ)) ∧
  (∀ v : InfinitePlace k, IsCoboundaryOver E z v.Completion) ∧
  ∀ v : HeightOneSpectrum (𝓞 k), IsCoboundaryOver E z (v.adicCompletion k)

/-- Locally trivial Galois cocycles modulo global coboundaries. -/
def LocallyTrivialClasses [NumberField k] : Type u :=
  Quot fun z w : {z // IsLocallyTrivialCocycle E z} =>
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure k)).Point,
      ∀ σ, z.val σ - w.val σ = Point.map σ.toAlgHom P - P

end OAI.NumberTheory.EllipticCurve.TateShafarevich

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

open IsLocalRing _root_.WeierstrassCurve
open scoped Classical

section Reduction

variable {R : Type*} [CommRing R] [IsLocalRing R] (M : WeierstrassCurve R)
  (K : Type*) [Field K] [Algebra R K]

/-- Pointwise criterion for membership in the subgroup of nonsingular reduction. -/
def HasNonsingularReduction : (M.baseChange K).toAffine.Point → Prop
  | .zero => True
  | .some x y _ =>
    ∀ X Y : R, algebraMap R K X = x → algebraMap R K Y = y →
      (M.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y)

/-- The points of nonsingular reduction form a subgroup of index `n`. -/
def HasNonsingularReductionIndex (n : ℕ) : Prop :=
  ∃ H : AddSubgroup (M.baseChange K).toAffine.Point,
    (∀ P, P ∈ H ↔ HasNonsingularReduction M K P) ∧ H.index = n

end Reduction

variable {R : Type*} {K : Type*} [CommRing R] [Field K] [Algebra R K]
  [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- An equation for `E` which is integral and minimal over `R`. -/
def IsMinimalFor (M : WeierstrassCurve R) (E : WeierstrassCurve K) : Prop :=
  (M.baseChange K).IsMinimal R ∧ ∃ C : VariableChange K, C • E = M.baseChange K

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

namespace OAI.NumberTheory.EllipticCurve.Rational

open WeierstrassCurve
open OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
  (IsMinimalFor HasNonsingularReductionIndex)

variable (E : WeierstrassCurve ℚ) in
/-- The equation is integral over ℤ and minimal over every ℤₚ. -/
def IsGloballyMinimal : Prop :=
  E.IsIntegral ℤ ∧ ∀ (p : ℕ) [Fact p.Prime], (E.baseChange (Padic p)).IsMinimal (PadicInt p)

/-- Each entry is the index of the nonsingular-reduction subgroup
on some minimal equation at that prime. -/
def HasTamagawaNumbers (E : WeierstrassCurve ℚ) (c : Nat.Primes → ℕ) : Prop :=
  ∀ p : Nat.Primes,
    letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
    ∃ M : WeierstrassCurve (PadicInt p), IsMinimalFor M (E.baseChange (Padic p)) ∧
      HasNonsingularReductionIndex M (Padic p) (c p)

end OAI.NumberTheory.EllipticCurve.Rational

namespace OAI.NumberTheory.EllipticCurve.BSD

open OAI.AlgebraicGeometry Rational TateShafarevich

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- Strong Birch–Swinnerton-Dyer over ℚ. The arithmetic data exist, and the leading
coefficient formula holds for every choice of minimal equation and lattice basis.
The period includes the entire real locus. The pairing uses the height for `2[0]`. -/
theorem strong_bsd :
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
  sorry

end OAI.NumberTheory.EllipticCurve.BSD

end

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Specification: BSD period archimedean factor as an integral

See `Comparison`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral

open MeasureTheory Filter
open scoped ENNReal

variable {K : Type} [Field K] {A : Points K} {d : ℕ}
variable (F : Type) [RCLike F]

abbrev Coord (d : ℕ) := EuclideanSpace F (Fin d)

/-- Analytic parametrization at a point via an affine probe. -/
def RegularAt (G : Points F) (φ : Coord F d → G.rational) (x : Coord F d) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (y : G.pts S)
    (a : Coord F d → S →ₐ[F] F),
    (∀ s, AnalyticAt F (fun z => a z s) x) ∧
    ∀ᶠ z in nhds x, G.map (a z).toRingHom (a z).comp_algebraMap y = φ z

variable [Algebra K F] [MeasurableSpace F]

/-- Integration patch. `D`: differential in translation-invariant basis `b`. -/
structure Patch (b : A.LieBasis d) where
  domain : Set (Coord F d)
  measurableSet : MeasurableSet domain
  φ : Coord F d → (A.over F).rational
  D : Coord F d → (Coord F d ≃ₗ[F] Coord F d)
  regular : ∀ x ∈ domain, RegularAt F (A.over F) φ x
  differential : ∀ x ∈ domain, ∀ u : Coord F d,
    Velocity F (A.over F) (fun t => φ (x + t • u) - φ x)
      (A.lincomb b.b (algebraMap K F) (D x u))
  continuous_det : ContinuousOn (fun x => (D x).toLinearMap.det) domain

/-- A partition into (finitely many) coordinate patches. -/
structure Atlas (b : A.LieBasis d) where
  Index : Type
  [fintype : Fintype Index]
  patch : Index → Patch F b
  partition : Function.Bijective (fun z : (i : Index) × (patch i).domain =>
    (patch z.1).φ z.2.val)

attribute [instance] Atlas.fintype

/-- Integral of |ω| for ω normalized by b, computed using the given patches.
At a complex place, twice Lebesgue per complex coordinate, and squared norm
of the coefficient. -/
def mass [BorelSpace F] {b : A.LieBasis d} (p : Atlas F b) : ℝ≥0∞ :=
  let n := Module.finrank ℝ F
  (n : ℝ≥0∞) ^ d * ∑ i, ∫⁻ x in (p.patch i).domain,
    ‖((p.patch i).D x).toLinearMap.det‖ₑ ^ n ∂volume

/-- Comparison for the archimedean period factor in `Strong`. -/
def Comparison : Prop :=
  ∀ (K : Type) [Field K] (A : Points K), A.IsAV →
    ∀ (d : ℕ) (b : A.LieBasis d) (F : Type) [RCLike F] [Algebra K F]
      [MeasurableSpace F] [BorelSpace F],
      Nonempty (InfData F b) ∧ Nonempty (Atlas F b) ∧
      ∀ (e : InfData F b) (p : Atlas F b),
        0 < archFactor F e ∧ mass F p = ENNReal.ofReal (archFactor F e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Integral

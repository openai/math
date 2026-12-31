module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charge
public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.HilbRep.ASmooth

/-!
# Determinant charge for a cusp vector
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.MeasureTheory SatakeEq MGL
open scoped InnerProductSpace ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- A smooth cusp vector in the representation, of unit L²-norm on the
probability space. The last condition places `Φ` in a copy of the representation
and imposes smoothness. Here we express this by Gram data as in `UCusp`: there is a
smooth vector of the unitary representation whose translates have the same inner
products as the right translates of our form. Overall positive scaling in this
condition doesn't matter; we use `autoMeasure` as in the definition of `UCusp`. We do
not need the theorem's extra hypothesis of finiteness under a maximal compact. -/
structure IsVector (π : UCusp F n) (Φ : AutoSpace n F → ℂ) : Prop where
  continuous : Continuous Φ
  cusp : IsCuspidal (fun g => Φ (toAuto g))
  norm : ∫ d, conj (Φ d) * Φ d ∂markMeasure n F = 1
  coeff : ∃ v : π.rep.ASmooth, ∀ g, l2Corr (fun x => Φ (toAuto x)) g =
    ⟪π.rep.aVal v, π.rep.ρ g (π.rep.aVal v)⟫_ℂ

def AtLevel (Φ : AutoSpace n F → ℂ) (b : ℕ) : Prop :=
  ∀ (d) {k : MGL n (Adele F)}, k ∈ levelK n F b → Φ (k • d) = Φ d

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- Theorem 1.4.2 for a cusp vector. -/
def Construction.WorksForCusps (c : Construction K) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ}, 2 ≤ n → ∀ π : UCusp F n, π.Centered →
    ∀ {Φ}, IsVector π Φ →
      (∃ b, 0 < b ∧ AtLevel Φ b) ∧
      ∀ {b}, 0 < b → AtLevel Φ b →
        ∃ B : Basic F n b, B.Φ = Φ ∧ B.roots = π.satake ∧
          ∃ t, c.makes ι B t ∧ t.Equations motionWeight (motionPlacements K ι) π.satake

/-- The analytic inputs to the reduction. -/
class HaveVectors : Prop where
  exists_vector {F : Type} [Field F] [NumberField F]
    {n : ℕ} [NeZero n] (π : UCusp F n) (hc : π.Centered) :
    ∃ Φ, IsVector π Φ
  exists_level {F : Type} [Field F] [NumberField F]
    {n : ℕ} [NeZero n] (π : UCusp F n) (hc : π.Centered) {Φ} (hv : IsVector π Φ) :
    ∃ b, 0 < b ∧ AtLevel Φ b
  basic {F : Type} [Field F] [NumberField F]
    {n : ℕ} [NeZero n] (π : UCusp F n) (hc : π.Centered) {Φ} (hv : IsVector π Φ)
    {b : ℕ} (hb : 0 < b) (hl : AtLevel Φ b) :
    ∃ B : Basic F n b, B.Φ = Φ ∧ B.roots = π.satake

end OAI.NumberTheory.Langlands.ArithmeticShtukas

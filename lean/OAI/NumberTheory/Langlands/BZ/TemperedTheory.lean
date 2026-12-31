module

public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
public import OAI.NumberTheory.Langlands.Uniformizer
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# The tempered and square integrable dual

Throughout working with smooth representations. In particular all
coefficient conditions here concern smooth matrix coefficients, i.e.
vectors in the representation and in the smooth dual (not the
completion nor the full algebraic dual).

In positive rank, being unitary square integrable modulo center
is shown equivalent to being a single segment representation
with centered exponent. For this criterion we even substitute
"unitary center" for unitarizability as a hypothesis, since that
suffices; unitarizability is included as a conclusion.

Likewise being tempered (defined by block exponents) is shown
equivalent to unitary center and L^{2+} coefficients.

Integrability modulo center is expressed using a fundamental domain
for powers of the scalar uniformizer: a concrete integration
convention since remaining scalar subgroup is compact and coefficient
norms are invariant when the center acts by a unitary character.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open _root_.MeasureTheory

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}

variable (K) in
/-- Fundamental domain for powers of the scalar uniformizer
(or everything in rank zero). -/
def centerDomain (n : ℕ) : Set (MGL n K) :=
  {g | ordInt (MGL.det g : K) ∈ Set.Ico 0 (max (n : ℤ) 1)}

variable [MeasurableSpace K]

/-- All smooth matrix coefficients are L^p modulo center.
The usage presupposes unitary central character for the 'modulo center'
terminology. -/
def HasLpCoefficients (π : SmRep (MGL n K)) (μ : Measure (MGL n K)) (p : ℝ) : Prop :=
  ∀ (v : π) (l : π.dual),
    IntegrableOn (fun g => ‖π.eval l (π.ρ g v)‖ ^ p) (centerDomain K n) μ

end

class TemperedTheory (K : Type) [NontriviallyNormedField K] : Prop where
  tempered_unitary [LocalFld K] [IsUltrametricDist K] {n : ℕ} {π : SmRep (MGL n K)}
      (hπ : π.Irred) (ht : (Irr.ofRep π).Tempered) :
    π.Unitarizable
  tempered_iff [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
      {n : ℕ} {π : SmRep (MGL n K)} (hπ : π.Irred)
      (μ : Measure (MGL n K)) [μ.IsHaarMeasure] :
    (Irr.ofRep π).Tempered ↔ (central π).IsUnitary ∧ ∀ p > 2, HasLpCoefficients π μ p
  square_iff [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
      {n : ℕ} (hn : 0 < n) {π : SmRep (MGL n K)} (hπ : π.Irred)
      (μ : Measure (MGL n K)) [μ.IsHaarMeasure] :
    ((central π).IsUnitary ∧ HasLpCoefficients π μ 2) ↔
      ∃ s : Seg K, s.exp = 0 ∧ Irr.ofRep π = s.st
  compact_iff [LocalFld K] [IsUltrametricDist K] {n : ℕ} {π : SmRep (MGL n K)} (hπ : π.Irred) :
    CompactCoefficients π ↔ Cuspidal π

abbrev AllTemperedTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], TemperedTheory K

export TemperedTheory (
  tempered_unitary
  tempered_iff
  square_iff
  compact_iff)

end OAI.NumberTheory.Langlands.BZ

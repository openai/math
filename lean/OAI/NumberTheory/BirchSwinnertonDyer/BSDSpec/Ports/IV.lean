module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Missing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pantry.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open Abelian MeasureTheory Filter InnerProductSpace Set

/-- Additive errors in the expansion. Annotation of the degree
terms: we specify their numerical/geometric property, *not* their
construction from local charges (on that see the proof side).
The terms are only prescribed for abelian varieties, and the split
torus coefficient (one real number). -/
structure Offsets where
  δ : Points ℚ → ℝ
  torus : ℝ

instance : Zero Offsets := ⟨⟨fun _ => 0, 0⟩⟩

/-- Error on the Bloch extension. -/
def Offsets.bloch (t : Offsets) (A : Points ℚ) : ℝ :=
  t.δ A + A.rank * t.torus

/-- Degrees respect geometric isogenies between products,
with *no* rank condition. -/
def Offsets.Invariant (t : Offsets) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J]
    (A : I → Points ℚ) (B : J → Points ℚ),
    (∀ i, (A i).IsAV) → (∀ j, (B j).IsAV) →
    (Points.pi A).GeomIsogenous (Points.pi B) →
    (∑ i, t.δ (A i)) = ∑ j, t.δ (B j)

namespace Pantry

/-- A central value in planar density; if there is a harmonic
representative on a punctured neighborhood, it extends harmonically
with that value. -/
structure CentralValue (f : ℂ → ℝ) (c : ℝ) : Prop where
  limit : Near 0 f c
  extend : ∀ s : Set ℂ, IsOpen s → 0 ∈ s → ∀ g : ℂ → ℝ,
    HarmonicOnNhd g (s \ {0}) → f =ᵐ[volume.restrict (s \ {0})] g →
    ∃ h, HarmonicOnNhd h s ∧ f =ᵐ[volume.restrict s] h ∧ EqOn h g (s \ {0}) ∧ h 0 = c

variable (X : Machine) (P : Pantry X.M)

/-- Restored half-potential. D: Euler data of A. -/
def R (A : Points ℚ) (D : EulerProduct ℚ) (S : Finset Nat.Primes) :=
  restore D (P.primary X A 1 S) S

/-- Common function per puncture set. -/
def gamma (S : Finset Nat.Primes) :=
  -(P.R X gm tateEuler S)

def Relative (t : Offsets) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J]
    (A : I → Points ℚ) (B : J → Points ℚ)
    (C : ∀ i, Arithmetic (A i)) (E : ∀ j, Arithmetic (B j))
    (D : I → EulerProduct ℚ) (F : J → EulerProduct ℚ),
    (∀ i, (A i).IsAV) → (∀ j, (B j).IsAV) →
    (∀ i, IsEuler (A i) (D i)) → (∀ j, IsEuler (B j) (F j)) →
    ((∑ i, (A i).rank) = ∑ j, (B j).rank) →
    ((∑ i, t.δ (A i)) = ∑ j, t.δ (B j)) →
    ∀ S, Guard S → (∀ i, (A i).GoodOutside S) → (∀ j, (B j).GoodOutside S) →
      CentralValue ((∑ i, P.R X (A i) (D i) S) - ∑ j, P.R X (B j) (F j) S)
        (Real.log ((∏ i, (C i).B) / ∏ j, (E j).B))

def Expansion (t : Offsets) : Prop :=
  ∀ (A : Points ℚ) (C : Arithmetic A) (D : EulerProduct ℚ),
    A.IsAV → IsEuler A D →
    ∀ S, Guard S → A.GoodOutside S →
      Near 0 (fun z => P.R X A D S z - A.rank * P.gamma X S z) (Real.log C.B + t.bloch A)

/-!
Exact decomposition says the marked series equals the primary plus r
torus copies; for a summand, take r the projected rank.
Even pointwise wherever all the series in this equality converge absolutely
and all their terms are finite.
-/

def Decomposes (qm qa qt : Pair X.D) (r : ℕ) : Prop :=
  let eqn z := qm.potential z = qa.potential z + r * qt.potential z
  Copolar eqn ∧ (∀ᵐ z ∂volume, eqn z) ∧
    ∀ z, qm.regular z → qa.regular z → (r ≠ 0 → qt.regular z) → eqn z

def ExactDecomposition : Prop :=
  ∀ (A : Points ℚ) (ha : A.IsAV)
    (S : Finset Nat.Primes) (hs : Guard S)
    (hg : P.ready S _ (P.bloch_valid A ha))
    (he : P.ready S _ (P.av ha))
    (b : A.Coeff) (hb : IsIdempotentElem b),
    Decomposes X
      (P.orderBloch X S hs A ha hg b hb)
      (P.order X S hs A (P.av ha) he b hb)
      (P.order X S hs gm P.gm_valid (P.gm_entry S) 1 .one)
      (projRank A b)

/-- Central calculation for Bloch. -/
def MarkedLimit (t : Offsets) : Prop :=
  ∀ (A : Points ℚ) (ha : A.IsAV) (C : Arithmetic A) (D), IsEuler A D →
    ∀ S, Guard S → A.GoodOutside S →
      Near 0 (P.marked X A ha 1 S)
        (2 * (Real.log (C.B * ‖gap D S 0‖ * ‖gap tateEuler S 0‖ ^ A.rank) + t.bloch A))

/-- Central calculation restricted by a projector (torsion of the
fold; no explicit arithmetic expression asserted for the projection).
Taking the identity projector this gives the same limit as `MarkedLimit`. -/
def Torsion : Prop :=
  ∀ (A : Points ℚ) (ha : A.IsAV),
    ∀ S, Guard S → A.GoodOutside S → ∀ b : A.Coeff, IsIdempotentElem b →
      ∃ τ, P.center X S A ha b τ ∧ Near 0 (P.marked X A ha b S) τ

end Pantry

structure PaperIV (X : Machine) (P : Pantry X.M) (t : Offsets) : Prop where
  invariant : t.Invariant
  relative : P.Relative X t
  expansion : P.Expansion X t
  decomposition : P.ExactDecomposition X
  marked : P.MarkedLimit X t
  torsion : P.Torsion X
  ready (A : Points ℚ) (ha : A.IsAV) (S) : P.ready S A (P.av ha) ↔ A.GoodOutside S
  bloch (A : Points ℚ) (ha : A.IsAV) (S) : A.GoodOutside S →
    P.ready S _ (P.bloch_valid A ha)
  footing (A : Points ℚ) (ha : A.IsAV) : Footing A
  rank (A : Points ℚ) (ha : A.IsAV) : projRank A 1 = A.rank
  guarded : ∀ᶠ S in atTop, Guard S
  prime (p : Nat.Primes) : ∃! v : FinitePrime ℚ, q v = p.val
  gap_av (A : Points ℚ) (ha : A.IsAV) (D) (hD : IsEuler A D) (S) : gap D S 0 ≠ 0
  gap_gm (S) : gap tateEuler S 0 ≠ 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Book
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Grade
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# Vertical spectrum: output interface for a fixed system

A system here already includes the choice of a state (a sequence of states over an
ultrafilter); its holding predicate is an input to this definition.

This interface exposes:
* the valued algebras and the idempotents representing binary letter values;
* cell projections with contractivity and the local criterion for grade;
* transport (a relation) for bounded vertical frequencies;
* the untilt steps of the copying lemma.

Does **not** assert e.g. that tilt onto untilt mod p is surjective, even off the center.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

/-- Bounded in vertical frequency. -/
def Cell.CompactVert (c : Cell Plane) : Prop := ∃ r, ∀ z : Plane, z ∈ c → |z.im| ≤ r

/-- Placement relative to `(0,t)`. -/
def Apt.atTime {N : Type*} (a : Apt N) (t : ℝ) (v : Plane) : Book N :=
  (a.star v.re, t + v.im)

/-- Spectrum with the above outputs. -/
structure Spectrum (p : ℕ) [Fact p.Prime] {N L : Type}
    (holds : Book N → Set L → Prop) where
  /-- Untilted algebra at a vertical point. -/
  A : ℝ → Type 1
  [ring : ∀ t, NormedCommRing (A t)]
  [alg : ∀ t, NormedAlgebra (Cp p) (A t)]
  [normOne : ∀ t, NormOneClass (A t)]
  [spectral : ∀ t, NormPowClass (A t)]
  [ultra : ∀ t, IsUltrametricDist (A t)]
  [complete : ∀ t, CompleteSpace (A t)]
  /-- Indicator as signal; unspecified when the bit isn't held. -/
  bit (t : ℝ) : Set L → A t
  bit_empty (t) : bit t ∅ = 0
  bit_univ (t) : bit t Set.univ = 1
  bit_compl {t u} (hu : holds (0,t) u) :
    bit t (uᶜ) = 1 - bit t u
  bit_inter {t u v} (hu : holds (0,t) u) (hv : holds (0,t) v) :
    bit t (u ∩ v) = bit t u * bit t v
  /-- Frequency projections. -/
  cuts (t : ℝ) : Apt N → CellCuts Plane (A t)
  proj_smul {t} (a c) (r : Cp p) (x : A t) :
    (cuts t a).proj c (r • x) = r • (cuts t a).proj c x
  norm_proj_le {t} (a c) (x : A t) :
    ‖(cuts t a).proj c x‖ ≤ ‖x‖
  /-- Local criterion, giving the cell rule (measure is Lebesgue). -/
  glue {t a} {x : A t} {r} {c : Cell Plane} (hc : ¬c.IsCentral)
    (h : ∀ᵐ z : Plane ∂volume, z ∈ c → ∃ d : Cell Plane, z ∈ d ∧ Grade ((cuts t a).proj d x) r) :
    Grade ((cuts t a).proj c x) r
  /-- Site, not apartment, determines the range. -/
  half_iff {t} {a b : Apt N} {v w r} {hr} (h : a.site v = b.site w) (x : A t) :
    (cuts t a).On (Cell.halfCell v r hr) x ↔ (cuts t b).On (Cell.halfCell w r hr) x
  /-- Sufficiency for copying, untilted form. -/
  copy {t a v u} (hu : holds (0,t) u)
    (h : ∀ (c : Cell Plane) r, (∀ z ∈ c, r ≤ ⟪v, z⟫) →
      Grade ((cuts t a).proj c (bit t u)) r) :
    holds (a.atTime t v) u
  /-- Necessary condition on a small octave. -/
  copied {t} {a : Apt N} {v u} (hu : holds (0,t) u) (hv : holds (a.atTime t v) u)
    {c : Cell Plane} {b r} (hb : 0 < b) (hb' : p * b < Real.log p)
    (hc : ∀ z ∈ c, ⟪v, z⟫ ∈ Set.Ioo b (p * b))
    (hr : ∀ z ∈ c, r ≤ ⟪v, z⟫) :
    Grade ((cuts t a).proj c (bit t u)) r
  /-- Transport relation. -/
  rel : {s t : ℝ} → A s → A t → Prop
  rel_bit {s t u} (hs : holds (0,s) u) (ht : holds (0,t) u)
    (a) {c : Cell Plane} (hc : c.CompactVert) :
    rel ((cuts s a).proj c (bit s u)) ((cuts t a).proj c (bit t u))
  rel_scalar (s t) (r : Cp p) :
    rel (algebraMap (Cp p) (A s) r) (algebraMap (Cp p) (A t) r)
  rel_add {s t} {x x' : A s} {y y' : A t} :
    rel x y → rel x' y' → rel (x+x') (y+y')
  rel_mul {s t} {x x' : A s} {y y' : A t} :
    rel x y → rel x' y' → rel (x*x') (y*y')
  rel_proj {s t} {x : A s} {y : A t} (a c) :
    rel x y → rel ((cuts s a).proj c x) ((cuts t a).proj c y)
  rel_symm {s t} {x : A s} {y : A t} : rel x y → rel y x
  /-- Grade comparison on bounded vertical frequencies. -/
  secant {s t} {x : A s} {y : A t} (h : rel x y) (a)
    {c : Cell Plane} (hc : c.CompactVert) {r r'}
    (hle : ∀ z ∈ c, r' ≤ r - (t-s) * z.im)
    (hx : Grade ((cuts s a).proj c x) r) :
    Grade ((cuts t a).proj c y) r'

namespace Spectrum

attribute [instance] ring alg normOne spectral ultra complete

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)

instance (t : ℝ) : NormedAlgebra ℚ_[p] (S.A t) :=
  NormedAlgebra.restrictScalars ℚ_[p] (Cp p) (S.A t)

instance (t : ℝ) : IsScalarTower ℚ_[p] (Cp p) (S.A t) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end Spectrum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

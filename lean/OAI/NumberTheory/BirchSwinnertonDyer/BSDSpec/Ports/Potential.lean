module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock.Emission

/-!
# Potential via determinants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSDSpec.Ports

open MeasureTheory

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

namespace Pair

variable {D : Dock B} (Q : Pair D)

/-- Pivot operator series on a lane (square-root growth, speed one). -/
def term (i : ℤ) (n : ℕ) : D.lane (Q.R i) ⟶ D.lane (Q.R i) :=
  D.emit (Q.p i) 1 1 n

/-- Evaluation of pivot series. -/
def operator (i : ℤ) (z : ℂ) : D.lane (Q.R i) ⟶ D.lane (Q.R i) :=
  ∑' n, (z ^ n) • Q.term i n

/-- Log determinant in one degree, with value `-∞` if singular. -/
def det (i : ℤ) (z : ℂ) : EReal :=
  B.logDet (Q.operator i z)

/-- Absolute log determinant series. -/
def absSum (z : ℂ) : ℝ≥0∞ :=
  ∑' i, (Q.det i z).abs

/-- Regular points for the prescription (all log determinants
finite and the series converging absolutely). -/
def regular (z : ℂ) : Prop :=
  Q.absSum z < ∞

/-- Potential. Real rank convention. No halving yet —
this is the full complex potential.

At regular points the summands use only finite values and the
sum converges. This is the intended wherever-pointwise meaning;
the formula assigns dummy values elsewhere. -/
def potential (z : ℂ) : ℝ :=
  ∑' i, (-1) ^ (i+1) * (Q.det i z).toReal

/-- Stretched-exponential decay in disk integrals to the right. -/
def Tapered (f : ℂ → ℝ≥0∞) : Prop :=
  ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ R : ℝ in atTop,
    (∫⁻ z in Metric.closedBall (R : ℂ) (β * R), f z)
      ≤ ENNReal.ofReal (Real.exp (-(R ^ ξ)))

/-- Validity of prescription and normalization. In particular:

* The degreewise pivot operators are indeed realized, uniquely, by
  the specified depth matrices; evaluation and log-determinant
  limits exist (log-det `-∞` by definition in the singular case).
* The prescription works off a polar set.
* This gives a locally integrable potential. The strict pointwise
  values wherever prescribed are bona fide values in planar density.
-/
structure Valid : Prop where
  emits (i n g) : D.Emits (Q.p i) 1 1 n g ↔ g = Q.term i n
  eval (i z) : HasSum (fun n => (z ^ n) • Q.term i n) (Q.operator i z)
  priceable (i z) : B.Priceable (Q.operator i z)
  subharmonic (i) : Subharmonic (Q.det i)
  copolar : Copolar Q.regular
  majorant : Normalized (fun z => (Q.absSum z).toReal)
  tapered : Tapered Q.absSum
  normalized : Normalized Q.potential
  precise (z) : Q.regular z → Near z Q.potential (Q.potential z)

end Pair

/-- Determinant stability of a dock:

* the potential prescription works for **every** paired complex
  meeting `Jumps`;
* it gives an invariant of the realized cohomology
  (the pointwise comparison holds wherever both series are regular).
-/
structure Dock.Stable (D : Dock B) : Prop where
  valid (Q : Pair D) : Q.Jumps → Q.Valid
  invariant (Q R : Pair D) : Q.Jumps → R.Jumps → Similar Q R →
    Q.potential =ᵐ[volume] R.potential ∧
      ∀ z, Q.regular z → R.regular z → Q.potential z = R.potential z

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer

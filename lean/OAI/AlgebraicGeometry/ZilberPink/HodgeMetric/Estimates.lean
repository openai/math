module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# Metric claims

 We group our native claims on a BoundaryPair into
one structure, and then give a class `Rules` gathering this on
all Beds. Convenience wrappers for some fields also provided.
This class is to be discharged by a separate file.

Credits as PeriodVariation.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]

open FlagGeneration.GrowthBounds
open OAI.NumberTheory.Transcendence.Groups (FI)

structure Claims (B : BoundaryPair E ι) : Prop where
  nonempty : Nonempty (NearbyMark B)
  boundaryVariation [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n] (b : NearbyMark B)
    {V : PeriodVariation B n} (h : V.Good) : Nonempty (BoundaryVariation b V)
  leg_zero (y : B.D.Mark) (a : ι → ℂ) : leg B y a 0 = y
  vine {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}
    (h : V.Good) {G : VariationBase B} (g : G.Generates V.toArithmeticSystem) :
    V.vine.Good G
  cyclo [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n] {b : NearbyMark B} {V : PeriodVariation B n}
    (c : BoundaryVariation b V) (x y p) :
    (c.panel.tr x y p).val * c.N.map (algebraMap ℚ ℚ_[2]) =
      ((B.D.chi 2 p).val : ℚ_[2]) •
        (c.N.map (algebraMap ℚ ℚ_[2]) * (c.panel.tr x y p).val)
  pol [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n] {b : NearbyMark B} {V : PeriodVariation B n}
    (c : BoundaryVariation b V) (h : V.Good) {a : ℂ}
    (ha : ∀ x, (V.P x).valᵀ * V.pairing.Q * (V.P x).val =
       a • V.J.map (B.loc.pt (B.U.loc x)))
    (y) : (c.P y).valᵀ * V.pairing.Q * (c.P y).val =
      a • V.J.map (faceVal B y)
  unit [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}
    (h : V.Good) (y : B.D.Mark) :
    IsUnit (V.J.map (faceVal B y))
  leg_diff [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n] {b : NearbyMark B} {V : PeriodVariation B n}
    (c : BoundaryVariation b V) (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (h : ContinuousAt (leg B y a) s)
    (hy : ∀ᶠ t in nhds s, center B (leg B y a t) = center B y + t • a) :
    HasDerivAt (fun t => (c.P (leg B y a t)).val)
      ((c.P (leg B y a s)).val *
        ∑ i, a i • (V.ω (some i)).map (faceVal B (leg B y a s))) s
  inertia [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n]
    (b : NearbyMark B) (V : ArithmeticSystem 2 B.U n) (y : B.D.Mark) :
    V.tr (b.funnel.lift y) (b.funnel.lift y) (B.edge.inertia (b.funnel.runs y)) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (turn b V)⁻¹
  cuspEstimate [Tangent.Current] {n : ℕ → FI} {b : NearbyMark B}
    {V : ∀ m, PeriodVariation B (n m)} {c : ∀ m, BoundaryVariation b (V m)}
    {G : VariationBase B} (h : UniformPeriod G c) {S : Set B.D.Mark} (hS : Window S) (a : GrowthTerm) :
    BoundExists fun t => ∀ m, CuspEstimate S (c m) (a.eval m) (t.eval m)
  precise [Tangent.Current] {n : ℕ → FI} {b : NearbyMark B}
    {V : ∀ m, PeriodVariation B (n m)} {c : ∀ m, BoundaryVariation b (V m)}
    {G : VariationBase B} (h : UniformPeriod G c) {S : Set B.D.Mark} (hS : Window S) (m : ℕ) :
    ∃ K, Precise S (c m) K
  fd_fits {n : Type} [DecidableEq n] [Fintype n] {V : PeriodVariation B n}
    (h : V.Good) (x) : FlagInterpolation.Fits V.pairing.L (V.Fd x)
  fiber_fits [Tangent.Current] {n : Type} [DecidableEq n] [Fintype n] {b : NearbyMark B} {V : PeriodVariation B n}
    (c : BoundaryVariation b V) (h : V.Good) (y : B.D.Mark) :
    FlagInterpolation.Fits V.pairing.L (c.fiber y).F

class Rules : Prop where
  claims {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] (B : BoundaryPair E ι) : Claims B

variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {b : NearbyMark B} {V : PeriodVariation B n}
variable [Rules]

def nearbyMark (B : BoundaryPair E ι) : NearbyMark B := Classical.choice (Rules.claims B).nonempty

lemma leg_zero (B : BoundaryPair E ι) (y : B.D.Mark) (a : ι → ℂ) : leg B y a 0 = y :=
  (Rules.claims B).leg_zero y a

def PeriodVariation.Good.boundaryVariation [Tangent.Current] (h : V.Good) (b : NearbyMark B) : BoundaryVariation b V :=
  Classical.choice <| (Rules.claims B).boundaryVariation b h

lemma PeriodVariation.Good.vine
    (h : V.Good) {G : VariationBase B} (g : G.Generates V.toArithmeticSystem) :
    V.vine.Good G :=
  (Rules.claims B).vine h g

lemma BoundaryVariation.cyclo [Tangent.Current]
    (c : BoundaryVariation b V) (x y p) :
    (c.panel.tr x y p).val * c.N.map (algebraMap ℚ ℚ_[2]) =
      ((B.D.chi 2 p).val : ℚ_[2]) •
        (c.N.map (algebraMap ℚ ℚ_[2]) * (c.panel.tr x y p).val) :=
  (Rules.claims B).cyclo c x y p

lemma BoundaryVariation.pol [Tangent.Current]
    (c : BoundaryVariation b V) (h : V.Good) {a : ℂ}
    (ha : ∀ x, (V.P x).valᵀ * V.pairing.Q * (V.P x).val =
       a • V.J.map (B.loc.pt (B.U.loc x)))
    (y) : (c.P y).valᵀ * V.pairing.Q * (c.P y).val =
      a • V.J.map (faceVal B y) :=
  (Rules.claims B).pol c h ha y

lemma PeriodVariation.Good.unit [Tangent.Current]
    (h : V.Good) (y : B.D.Mark) :
    IsUnit (V.J.map (faceVal B y)) :=
  (Rules.claims B).unit h y

lemma BoundaryVariation.leg_diff [Tangent.Current]
    (c : BoundaryVariation b V) (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (h : ContinuousAt (leg B y a) s)
    (hy : ∀ᶠ t in nhds s, center B (leg B y a t) = center B y + t • a) :
    HasDerivAt (fun t => (c.P (leg B y a t)).val)
      ((c.P (leg B y a s)).val *
        ∑ i, a i • (V.ω (some i)).map (faceVal B (leg B y a s))) s :=
  (Rules.claims B).leg_diff c y a s h hy

lemma NearbyMark.inertia [Tangent.Current]
    (b : NearbyMark B) (V : ArithmeticSystem 2 B.U n) (y : B.D.Mark) :
    V.tr (b.funnel.lift y) (b.funnel.lift y) (B.edge.inertia (b.funnel.runs y)) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (turn b V)⁻¹ :=
  (Rules.claims B).inertia b V y

lemma UniformPeriod.cuspEstimate [Tangent.Current] {n : ℕ → FI} {b : NearbyMark B}
    {V : ∀ m, PeriodVariation B (n m)} {c : ∀ m, BoundaryVariation b (V m)}
    {G : VariationBase B} (h : UniformPeriod G c) {S : Set B.D.Mark} (hS : Window S) (a : GrowthTerm) :
    BoundExists fun t => ∀ m, CuspEstimate S (c m) (a.eval m) (t.eval m) :=
  (Rules.claims B).cuspEstimate h hS a

lemma UniformPeriod.precise [Tangent.Current] {n : ℕ → FI} {b : NearbyMark B}
    {V : ∀ m, PeriodVariation B (n m)} {c : ∀ m, BoundaryVariation b (V m)}
    {G : VariationBase B} (h : UniformPeriod G c) {S : Set B.D.Mark} (hS : Window S) (m : ℕ) :
    ∃ K, Precise S (c m) K :=
  (Rules.claims B).precise h hS m

lemma PeriodVariation.Good.fd_fits
    (h : V.Good) (x) : FlagInterpolation.Fits V.pairing.L (V.Fd x) :=
  (Rules.claims B).fd_fits h x

lemma BoundaryVariation.fiber_fits [Tangent.Current]
    (c : BoundaryVariation b V) (h : V.Good) (y : B.D.Mark) :
    FlagInterpolation.Fits V.pairing.L (c.fiber y).F :=
  (Rules.claims B).fiber_fits c h y

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

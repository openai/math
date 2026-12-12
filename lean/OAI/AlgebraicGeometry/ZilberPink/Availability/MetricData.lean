module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound

/-!
# Prepared metric packet
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Transport HodgeMetric FlagGeneration.GrowthBounds
open PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

/-- Data packed for use with internal coordinates. -/
structure HodgeEstimate (n : Type) [DecidableEq n] [Fintype n] where
  E : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ E]
  ι : Type
  [fin : Fintype ι]
  B : BoundaryPair E ι
  G : VariationBase B
  b : NearbyMark B
  V : PeriodVariation B n
  c : BoundaryVariation b V
  g : Matrix n n B.A
  e : n → ℤ
  K : ℕ
  q : ℕ
  S : Set B.D.Mark

namespace HodgeEstimate

attribute [instance] fd fin

variable {n : Type} [DecidableEq n] [Fintype n] (X : HodgeEstimate n)

structure Good (d : ℕ) : Prop where
  periodVariation : X.V.Good
  cuspEstimate : CuspEstimate X.S X.c X.q X.K
  adapts : X.V.Adapts X.g X.e
  withinBound : HeightBound.withinBound .two X.q X.g
  K_le : X.K ≤ d
  w_le : X.V.w.natAbs ≤ d
  L_le : X.V.pairing.L ≤ d

def shot (p : EmbeddingReturn X.B.D) : PointComparison n :=
  {p.shot X.c.panel with N := X.c.N, nil := X.c.nil}

def frame (y : X.B.D.Mark) : Matrix n n ℂ :=
  X.g.map (faceVal X.B y)

def form (y : X.B.D.Mark) (a : X.ι → ℂ) : Matrix n n ℂ :=
  ∑ i, a i • (X.V.ω (some i)).map (faceVal X.B y)

/-- Quantitative input floor at a marking. -/
def floor (y : X.B.D.Mark) : ℝ :=
  max (bulk X.B y) <|
  max ‖(X.frame y)⁻¹‖ ‖(X.V.J.map (faceVal X.B y))⁻¹‖

/-- Input admits neighborhood estimates with depth u. -/
structure Ready (y : X.B.D.Mark) (u : ℝ) : Prop where
  mem : y ∈ X.S
  unit : IsUnit (X.frame y)
  one_le : 1 ≤ u
  room : X.floor y ≤ Real.exp u

variable {X} {y : X.B.D.Mark} {u : ℝ} {d : ℕ}

lemma Ready.bulk (r : X.Ready y u) : bulk X.B y ≤ Real.exp u :=
  le_trans (le_max_left ..) r.room

lemma Good.neighborhood (h : X.Good d) (r : X.Ready y u)
    {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) :
    Neighborhood X.K u X.c y a X.g :=
  h.cuspEstimate.neighborhood X.g X.e h.adapts h.withinBound y r.mem a u r.one_le r.bulk ha r.unit
    (max_le_iff.mp (max_le_iff.mp r.room).2).1
    (max_le_iff.mp (max_le_iff.mp r.room).2).2

end HodgeEstimate
end OAI.AlgebraicGeometry.ZilberPink.Availability

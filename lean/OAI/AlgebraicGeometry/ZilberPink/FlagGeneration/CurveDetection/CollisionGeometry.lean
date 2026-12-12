module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MovingPuncture
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MobiusBoundary
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CurveFamily

/-!
# Geometry of a family with colliding punctures
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {B : BoundaryPair E ι}

structure CollisionGeometry (G : Geometry B) where
  t : ι
  spot : ℂ
  cove : MobiusBoundary B.face

namespace CollisionGeometry
variable {G : Geometry B} (D : CollisionGeometry G)

structure Good : Prop where
  core : G.Good
  /-- A rational calibration point. -/
  center : ∃ x : Option ι → E, (algebraMap E ℂ) ∘ x ∈ B.open.good ∧ x none = 1
  slides : MovingPuncture.ConfigSlices G.toStrip (some D.t) D.spot
  monic : D.cove.out.poly.Monic
  sep : D.cove.out.poly.Separable
  ne_speed (p : B.D.Pt) : B.face.coord p G.u ≠ 0
  /-- As w moves away from 0 at a given boundary point, we have the
  same roots except for an extra root u·w. -/
  wind (p : B.D.Pt) (x : B.H.Pt) (e : B.coord x ∘ some = B.face.coord p) (z) :
    G.toStrip.Good x z ↔ D.cove.out.Good p z ∧ z ≠ B.face.coord p G.u * B.coord x none

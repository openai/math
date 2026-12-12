module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TwistedFamily
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMarkedFibers
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.HodgeDetectors

/-!
# The convolved variation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

structure ConvolvedVariation (D : CollisionGeometry G) (T : LineCohomology.Line G n) (W : PeriodVariation B (G.Index n)) : Prop where
  geo : D.Good
  big : 2 ≤ Fintype.card n
  wt : T.V.w = -2
  line : T.Good (pilot G)
  signConditions : MovingPuncture.SignConditions G.toStrip (some D.t) D.spot T.V.toArithmeticSystem
  carries : HasExtension (pilot G) T
  rise : T.SweepEstimates (pilot G) W

namespace ConvolvedVariation
variable (h : ConvolvedVariation D T W)
include h

lemma good : W.Good := h.rise.good

lemma weight : W.w = -1 := by rw [h.rise.weight,h.wt]; rfl

lemma tandem :
    BlockExtension (T.V.toArithmeticSystem.pull (pilot G).lift)
      (W.toArithmeticSystem.pull (pilot G).openBase) T.L := by
  rw [h.rise.rod]
  exact h.carries.tandem

lemma boundary (p : B.D.Pt) : T.Boundary W (B.base.pt p) :=
  h.rise.boundary _ (dry p)

lemma speed : GeometricDetection.Speed G.u W where
  conn p := by
    have k := (h.boundary p).speed
    rw [B.coord_base] at k
    exact k
  static p q e := h.rise.scales _ _
    ⟨dry p,dry q,fun i hi => by rw [B.coord_base,B.coord_base]; exact e i hi⟩

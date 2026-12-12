module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitCollisionLoop
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitCompatibility
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitVariation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BlockShift

/-!
# Specializing a convolved variation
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

variable {b : NearbyMark B}

lemma ConvolvedVariation.lap (f : ConvolvedVariation D T W) (a : SlitMarking D b) :
    ∃ k, (a.lap T.L).val = fromBlocks 1 k 0 (turn b W.toArithmeticSystem).val := by
  obtain ⟨k,g⟩ := f.tandem.shift _ _ (a.rotate (hot D b (LimitFiber D).zero))
  use k
  rw [SlitMarking.lap,g,a.turn_shift,a.turn_shift,a.lap_top,a.lap_bottom]
  · rfl
  · exact hot ..
  · exact hot ..

abbrev SlitMarking.chill (a : SlitMarking D b) (T : LineCohomology.Line G n) :=
  T.V.pull a.face

variable [Tangent.Current]

abbrev SlitMarking.frost (a : SlitMarking D b) (T : LineCohomology.Line G n) :=
  a.funnel.pull T.L

lemma ConvolvedVariation.frost (f : ConvolvedVariation D T W) (a : SlitMarking D b) (c : BoundaryVariation b W) :
    BlockExtension (a.chill T).toArithmeticSystem (c.panel.toArithmeticSystem.pull (proj D)) (a.frost T) := by
  intro x y r
  obtain ⟨k,g⟩ := f.tandem _ _ (a.coast.edge.up (a.runs (hot D b x)) (a.runs (hot D b y)) r)
  erw [a.through_tr, a.via_base] at g
  exact ⟨k,g⟩

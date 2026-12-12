module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMeridianQuotient
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CyclotomicConjugation

/-!
# Arithmetic transport on the meridian quotient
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

open Filter _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

local notation "ψ₂" => (algebraMap ℚ ℚ_[2])

open Coefficients

variable [Tangent.Current] {J : Hall} {k : Type} [DecidableEq k] [Fintype k]

namespace Band
variable {a : SlitMarking D b} {j : Pass J B.D} {V : Panel 2 J k}
  (g : Band a T j V) {x : J.Mark} (S : MarkedSector D (j.lift x))

variable (f : ConvolvedVariation D T W) (c : BoundaryVariation b W)
include f c

private lemma motion :
    ((a.frost T).tr _ _ S.twinkle.inertia)⁻¹.val =
      fromBlocks ((S.north a T).val.map ψ₂) ((S.residueBlock a T).map ψ₂) 0 1 := by
  rw [MarkedSector.twinkle,S.inertia_tr,map_inv,inv_inv]
  change (S.wind _).val.map ψ₂ = _
  rw [S.wind_eq a f c,fromBlocks_map,Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma ar {x'} (S' : MarkedSector D (j.lift x')) (r : J.Route (J.loc x) (J.loc x')) :
    (V.tr x x' r).val * (g.bet S).map ψ₂ =
      (g.bet S').map ψ₂ * ((c.panel.toArithmeticSystem.pull j).tr x x' r).val := by
  obtain ⟨q,h⟩ := f.frost a c _ _ (S.twinkle.up S'.twinkle (j.send rfl rfl r))
  have sc := CyclotomicConjugation.scales (H := B.D) S.twinkle S'.twinkle (j.send rfl rfl r) (a.frost T)
  rw [h,S.base_tr,motion _ f c,motion _ f c] at sc
  rw [bet,bet,Matrix.map_mul,Matrix.map_mul]
  refine sc.row (by simp) ?_ ?_
  · rw [← Matrix.map_mul,g.fixed]
  · rw [g.height.tr,Matrix.mul_smul]
    exact congrArg _ (g.link.ar _ _ S.twinkle S'.twinkle r).symm

lemma const {x'} (S' : MarkedSector D (j.lift x')) : g.bet S = g.bet S' := by
  let p : Path.Homotopic.Quotient x x' := .mk (PathConnectedSpace.somePath _ _)
  have e := g.ar S f c S' (J.sail (p.map J.loc))
  rw [V.tr_sail,ArithmeticSystem.tr_sail,Units.val_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] at e
  exact Matrix.map_injective (ψ₂).injective e

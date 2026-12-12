module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitFixedSpaceBound
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitCoinvariants
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.NilpotentExponential
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Turn
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnLog

/-!
# The socle at the collision limit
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

open MiddleConvolution
variable [Tangent.Current]

abbrev hem {V : PeriodVariation B n} (c : BoundaryVariation b V) := LinearMap.range c.nc.mulVecLin
abbrev fold {V : PeriodVariation B n} (c : BoundaryVariation b V) := LinearMap.ker c.nc.mulVecLin ⊔ hem c

def rim (b : NearbyMark B) (V : PeriodVariation B n) : GL n ℂ := GeneralLinearGroup.map σ (turn b V.toArithmeticSystem)

lemma hem_diff {V : PeriodVariation B n} (c : BoundaryVariation b V) : hem c = (diff (rim b V)).range := by
  rw [diff_mat, ← show exp c.nc = (rim b V).val from c.exp]
  exact Submodule.ext fun x => (exp_image_iff c.nil_nc x).symm

lemma fold_diff {V : PeriodVariation B n} (c : BoundaryVariation b V) :
    fold c = (diff (rim b V)).ker ⊔ hem c := by
  rw [diff_mat, ← show exp c.nc = (rim b V).val from c.exp,fold]
  congr 1
  exact Submodule.ext fun x =>
    (show c.nc *ᵥ x = 0 ↔ (exp c.nc - 1) *ᵥ x = 0 from
      by simpa using (exp_mulVec_pow_iff c.nil_nc 1 x).symm)

namespace ConvolvedVariation

variable [CocycleExtension] (f : ConvolvedVariation D T W) (a : SlitMarking D b) (c : BoundaryVariation b W)
include f

include a in
lemma hem_dim : Module.finrank ℂ (hem c) = Fintype.card n := by
  obtain ⟨S⟩ := markedSector_exists f.geo B.D.zero
  obtain ⟨K⟩ := S.eulerFrame_exists a f
  exact K.dim_range c f

include a in
lemma nonzero : c.N ≠ 0 := by
  intro h
  have z : c.nc = 0 := by simp [BoundaryVariation.nc,h]
  have d := f.hem_dim a c
  rw [hem,z, mulVecLin_zero, LinearMap.range_zero, finrank_bot] at d
  have := f.big
  omega

lemma verticals : Verticals D.cove.out (a.frost T) (hem c) := by
  refine MiddleConvolution.verticals (CocycleExtension.crisp (cold_crisp f.geo)).1 (hem c)
    (f.hem_dim a c) (fun x => ?_) (f.verticalFixed_bound a)
  rw [hem_diff]
  let g := GeneralLinearGroup.map σ (a.lap T.L)
  refine diff_to_verticalFixed (f.frost a c) g (rim b W) ?_ x ?_
  · obtain ⟨k,e⟩ := f.lap a
    refine ⟨k.map σ,?_⟩
    change (a.lap T.L).val.map σ = _
    rw [e, fromBlocks_map, Matrix.map_one σ (map_zero _) (map_one _), Matrix.map_zero σ (map_zero _)]
    rfl
  · intro r
    let mv := (LimitFiber D).covering.monodromy (.mk r) ⟨x,rfl⟩
    exact ((a.lap_commutes T.L mv.property).symm.map (GeneralLinearGroup.map σ)).map (Units.coeHom _)

variable {s : Set ℂ} (d : ConfigFamily D.cove.out s) (o : PuncturedPlane s)
  (y : B.D.Mark) (e : B.D.loc y = d.param o)

lemma cold_convolution (h : d.ConfigSigns D.spot (a.chill T).toArithmeticSystem) :
    ConvolutionCriterion n (d.band c.panel.toArithmeticSystem o y e) (hem c) :=
  d.convolution (proj D) rfl (galleries f.geo) (f.frost a c) h (f.verticals a c) o y e

lemma cold_simpleSocle (h : d.ConfigSigns D.spot (a.chill T).toArithmeticSystem) (wider : ¬ fold c ≤ hem c) :
    SimpleSocle (d.band c.panel.toArithmeticSystem o y e) (hem c) (fold c) := by
  refine (f.cold_convolution a c d o y e h).lock f.big (B := medal W) ?_ ?_ ?_
    (hem_diff c) (fold_diff c) wider
  · rintro _ ⟨p,rfl⟩
    let mv := B.D.covering.monodromy (FundamentalGroup.mapOfEq d.param e.symm p) ⟨y,rfl⟩
    change Keeps _ (GeneralLinearGroup.map σ ((b.funnel.pull W.toArithmeticSystem).shift mv.val y mv.property))
    rw [← b.nearby_shift W.toArithmeticSystem mv.property (b.bound_home _)]
    exact medal_keeps f.good _ _ _
  · exact medal_keeps f.good _ _ _
  · rintro _ ⟨p,rfl⟩
    let mv := B.D.covering.monodromy (FundamentalGroup.mapOfEq d.param e.symm p) ⟨y,rfl⟩
    exact ((b.shift_commutes W.toArithmeticSystem mv.property).symm.map (GeneralLinearGroup.map σ)).map
      (Units.coeHom _)

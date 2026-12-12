module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitVariation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.UniformPeriods
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalIrreducibility
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalLoops

/-!
# A family of middle convolutions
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

open Groups (FI)
open HodgeMetric GrowthBounds

variable [Tangent.Current] {S : Hall} {k : Type} [DecidableEq k] [Fintype k]
  {V : Panel 2 S k} {j : Pass S B.D} {n : ℕ → FI}

abbrev indices (G : Geometry B) (n : ℕ → FI) : ℕ → FI :=
  fun m => .of (G.Index (n m))

structure ConvolutionFamily (D : CollisionGeometry G) (V : Panel 2 S k) (j : Pass S B.D) (n : ℕ → FI)
    (T : ∀ m, LineCohomology.Line G (n m)) (W : ∀ m, PeriodVariation B (G.Index (n m))) : Prop where
  geo : D.Good
  speed (x) : B.face.coord (j.pt x) G.u = 1
  flight (m) : ConvolvedVariation D (T m) (W m)
  wide (m) : ∃ h, (∀ p, (T m).High p h) ∧ ∀ s, (V.fiber s).F (h+1+m) = ⊤
  beacon (f : Pass (LimitFiber D) G.H) (e : G.toStrip.Over D.cove.out B.base f.toHom) :
    GateAmplification D.cove.edge D.cove.out.z n (fun m => (T m).V.pull f) j.toHom V
  affordable : BoundedSeries T
  economic : GeometricDetection.UniformCost (n := indices G n) W

lemma convolutionFamily_exists [CocycleExtension] [LineCohomology.Rules]
    {P : ∀ m, CoefficientLattice G.toStrip (n m)} (a : TwistedData V D j n P) :
    ∃ T W, ConvolutionFamily D V j n T W := by
  choose h s width using a.wide
  have b := a.afloat.1
  have d := a.afloat.2
  let M := pilot G
  let U := fun m => (P m).V.toArithmeticSystem.pull M.lift
  have hu m : (U m).Integral ∧ (U m).BettiIntegral ∧ NoVerticalInvariants G.open.base (U m) :=
    ⟨(s m).coeff.integral.pull _, (s m).coeff.bettiIntegral.pull _,
      ((s m).signConditions.shines.over M.lift (lift_over G)).noVerticalInvariants (s m).big⟩
  obtain ⟨X,L,p,q,r⟩ := CocycleExtension.carry (crisp a.good.core) M.openBase rfl n U hu b.card
    (fun x y e => b.tariff _ _ (M.lift.overlaps e))
  let T : ∀ m, LineCohomology.Line G (n m) := fun m => ⟨(P m).V,(P m).K,X m,L m⟩
  have afford : BoundedSeries T := {
    shifts := q
    ext_shifts := r
    upper := by
      intro P g k
      start_ticket
      intro m x
      exact ((b.upper P g k).pay m x).val
    prices := by
      start_ticket
      intro m
      have v := b.grade.pay m
      have w := d.pay m
      exact .pair (b.card.pay m) (.pair v.snd (.pair v.fst
        (.pair w.fst (.pair w.snd.fst (.pair w.snd.snd.fst
        (.pair w.snd.snd.snd.fst w.snd.snd.snd.snd.val)))))) }

  have g := pilot_good a.good.core
  have l m : (T m).Good M ∧ ∀ x, (T m).High x (h m) :=
    (s m).line M (X m) (L m) g (p m)
  obtain ⟨W,rise,econ⟩ := LineCohomology.Rules.rise M T a.good.core g (fun m => (l m).1) afford
  exact ⟨T,W,a.good,a.speed,
    fun m => ⟨a.good,(s m).big,(s m).wt,(l m).1,(s m).signConditions,p m,rise m⟩,
    fun m => ⟨h m,(l m).2,width m⟩,
    a.beacon,afford,econ⟩

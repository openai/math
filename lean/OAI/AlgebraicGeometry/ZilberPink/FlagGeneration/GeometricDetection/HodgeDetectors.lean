module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.CostConditions

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Scalar detection by variations of the limiting Hodge filtration
-/

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric GrowthBounds Matrix Filter _root_.Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [DecidableEq ι] [Fintype ι] {B : BoundaryPair E ι}
variable {S : Hall}
variable {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

/-- A coordinate u scaling tangential speed. -/
structure Speed (u : ι) (W : PeriodVariation B n) : Prop where
  conn (y : B.D.Pt) :
    B.face.coord y u • (W.ω (some u)).map (B.base.pt y) = W.res y
  static (x y : B.D.Pt) :
    (∀ i, i ≠ u → B.face.coord x i = B.face.coord y i) →
      (W.Fd (B.base.pt x) = W.Fd (B.base.pt y) ∧ W.res x = W.res y)

variable [Tangent.Current] {b : NearbyMark B}

/-- Detection by monodromy variation in the limit face. Along a germ,
any operator H of loss ≤m on the quotient by N which descends to
a given target via β, descends as a scalar. -/
def ScalarTest (m : ℕ) (t : ι) {W : PeriodVariation B n}
    (c : BoundaryVariation b W) (y : B.D.Mark) (β : Matrix k n ℂ) : Prop :=
  ∀ a : ℂ → B.D.Mark, a 0 = y →
    (∀ᶠ z in 𝓝 0, ContinuousAt a z ∧
      center B (a z) = center B y + z • Pi.single t 1) →
    ∀ (H : Matrix n n ℂ) (D : Matrix k k ℂ), H * c.nc = 0 → β * H = D * β →
      (∀ᶠ z in 𝓝 0,
        ∀ p, ∀ v ∈ (c.fiber (a z)).F p, H *ᵥ v ∈
          (c.fiber (a z)).F (p-m) ⊔ LinearMap.range c.nc.mulVecLin) →
        ∃ s : ℂ, D = s • (1 : Matrix k k ℂ)

/-- Geometric detection at width `m`. -/
structure HodgeTest (m : ℕ) {j : Pass S B.D} (G : VariationBase B) (u t : ι)
    {V : Panel 2 S k} {W : PeriodVariation B n} {c : BoundaryVariation b W}
    (π : (c.panel.pull j).Map V) : Prop where
  good : W.Good
  gen : G.Generates W.toArithmeticSystem
  nonzero : c.N ≠ 0
  speed : Speed u W
  epi : π.Epi
  kills : π.β * c.N = 0
  scalarTest (s : S.Mark) : ScalarTest m t c (j.lift s) (π.β.map (algebraMap ℚ ℂ))

/-- Geometric detectors of all widths for a target `V`, all based on a
single parameter space varied in fixed directions. -/
def DetectorFamily (V : Panel 2 S k) : Prop :=
  ∃ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E)
    (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι)
    (B : BoundaryPair E ι) (G : VariationBase B) (b : NearbyMark B) (j : Pass S B.D) (u t : ι)
    (n : ℕ → FI) (W : ∀ m, PeriodVariation B (n m))
    (c : ∀ m, BoundaryVariation b (W m)) (π : ∀ m, ((c m).panel.pull j).Map V),
    G.center none = 1 ∧
    (∀ x, B.face.coord (j.pt x) u = 1) ∧
    (∀ m, HodgeTest m G u t (π m)) ∧ UniformCost (n := n) W ∧
    BoundExists fun a => ∀ m, WithinBound ⟨m,.two⟩ ((π m).β,(π m).dR) a

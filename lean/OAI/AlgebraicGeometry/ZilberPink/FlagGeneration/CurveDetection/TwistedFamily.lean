module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionGeometry
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientLattice
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitQuotients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodConditions

/-!
# Twisted families with moving punctures

What we retain after adding the last signs. This suffices for the
construction and verification of detectors. For each width we build
the corresponding coefficient lattice (on the full parameter space
including collision, away from the punctures). It has sign and
irreducibility properties with the puncture motion. At collision,
the resulting system links into the target at a specified section,
with a Tate twist.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open LineCohomology Transport
open Groups (FI)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B}

section

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Extra Betti property of a line. -/
def HasExtension (M : G.Choice) (line : Line G n) : Prop :=
  Payload M.openBase (line.V.toArithmeticSystem.pull M.lift) line.X line.L

/-- Bundle of spar conditions. For the conditions on the full Line,
simply ask for success given a good Choice and Betti extension
carrying the necessary properties. -/
structure TwistConditions (D : CollisionGeometry G) (T : CoefficientLattice G.toStrip n) (h : ℤ) : Prop where
  big : 2 ≤ Fintype.card n
  wt : T.V.w = -2
  coeff : T.V.Good
  signConditions : MovingPuncture.SignConditions G.toStrip (some D.t) D.spot T.V.toArithmeticSystem
  line (M : G.Choice) (X L) :
    let Y : Line G n := ⟨T.V,T.K,X,L⟩
    M.Good → HasExtension M Y → Y.Good M ∧ ∀ p, Y.High p h

end

variable [Tangent.Current] {S : Hall} {k : Type} [DecidableEq k] [Fintype k]

/-- Conditions on residueExp data, for an actual target. -/
structure TwistedData (V : Panel 2 S k) (D : CollisionGeometry G) (j : Pass S B.D)
    (n : ℕ → FI) (T : ∀ m, CoefficientLattice G.toStrip (n m)) : Prop where
  good : D.Good
  speed (x) : B.face.coord (j.pt x) G.u = 1
  wide (m) : ∃ h, TwistConditions D (T m) h ∧ ∀ s, (V.fiber s).F (h+1+m) = ⊤
  afloat : FamilyBounds n T
  beacon (f : Pass D.cove.out.total.H G.H)
    (e : G.toStrip.Over D.cove.out B.base f.toHom) :
    GateAmplification D.cove.edge D.cove.out.z n (fun m => (T m).V.pull f) j.toHom V

/-- A residueExp for the target. -/
def TwistedFamily (V : Panel 2 S k) : Prop :=
  ∃ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E)
    (ι : Type) (_ : Fintype ι) (B : BoundaryPair E ι)
    (G : Geometry B) (D : CollisionGeometry G) (j : Pass S B.D)
    (n : ℕ → FI) (T : ∀ m, CoefficientLattice G.toStrip (n m)),
    TwistedData V D j n T

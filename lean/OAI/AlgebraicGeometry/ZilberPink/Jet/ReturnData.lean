module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Rank
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Rules

/-!
# Arithmetic requests and comparison frames
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

variable [M : World] [Arith M]

/-- Controlled expression syntax. -/
abbrev FinStock (e : ★ TensorExpr) := Standard ☆(stock e)

abbrev IxOf (X : InternalSystem) (e : ★ TensorExpr) := (X.track e).E

abbrev Hall' := ★ Hall
abbrev Pass' (H : Hall') (X : InternalSystem) := ★ (Pass H X.X.H)
abbrev Anchor' (H : Hall') := ★ H.Anchor
abbrev PRoot (X : InternalSystem) := ★ (GL X.X.n ℂ)

abbrev center {X : InternalSystem} (P : PRoot X) (e : ★ TensorExpr) [Finite (IxOf X e)] :=
  asGL ℂ (IxOf X e) ✧(e.eval P)

abbrev rider [TwoAdic M] {X : InternalSystem} {H : Hall'}
    (f : Pass' H X) (a : Anchor' H) (e : ★ TensorExpr) [Finite (IxOf X e)] :=
  asGL ℤ_[2] (IxOf X e) ✧(MumfordTate.gammaOn X.X f e a)

abbrev column {R : Type} [Nonempty R] {I : Type} [FrameIx I] (w : iVec R I) :
    Matrix I Unit (★ R) :=
  Matrix.replicateCol Unit (asVec R I w)

/-- Packet request. -/
structure Request (H : Hall) (I : Type) where
  dart : ArithmeticOrbits.Dart H
  tag : I → dart.I
  home : I

abbrev Ask (H : Hall') (I : Ix) := ★ (Request H I.α)

abbrev Routes {H : Hall'} {I : Ix} (o : Ask H I) (i : I.E) (a : Anchor' H) :=
  ☆(o.dart.act a (o.tag o.home) = o.tag i)

abbrev Allows {H : Hall'} {I : Ix} (k δ : ★ ℝ) (o : Ask H I) :=
  ☆(↑(Nat.card o.dart.I) ≤ k ^ δ)

/-- Orbit reward, indexed by expression, at polynomial price. -/
def Compensates {X : InternalSystem} {H : Hall'} (k : ★ ℝ) (G : GSpace X) (f : Pass' H X) : Prop :=
  ∀ e, FinStock e → ∃ h : ★ ℝ, Poly k h ∧ ☆(MumfordTate.OrbitEstimate G e (MumfordTate.gammaOn X.X f e) h)

abbrev CField := IntermediateField ℚ (★ ℂ)

end OAI.AlgebraicGeometry.ZilberPink.Jet

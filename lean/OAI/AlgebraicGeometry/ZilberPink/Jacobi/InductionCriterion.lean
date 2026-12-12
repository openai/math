module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.Chart
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.PrincipalOpen

/-!
# Interface for the projection and sign-inducing step

 This adapts the curve detection criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

/-- Smooth affine chart, projecting to the target. On its central divisor
sections exist avoiding any vanishing condition in the exists_legendre coordinates. -/
structure CurveInduction (S : Hall) where
  Y : AffineChart S.E
  x : Hom Y.H S
  ι : Type
  [fin : Finite ι]
  ξ : ι → Y.A
  t : Y.A
  chart : Charted S.E (splice ξ t)
  reach (f : MvPolynomial ι S.E) (h : f ≠ 0) :
    ∃ j : Hom S Y.H, x.comp j = Hom.id S ∧ j.ψ t = 0 ∧
      j.ψ (MvPolynomial.aeval ξ f) ≠ 0
  star : AffineChart.Away Y t

attribute [instance] CurveInduction.fin

variable [Current] {S : Hall} {m n : Type}
  [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- Local pre-DegenerationData conditions. -/
structure AtProjection (V : Panel 2 S m) (b : CurveInduction S) (L : Coeff b.star.U.H n) : Prop where
  inhabited : Nonempty n
  good : L.Good
  wt : L.w = 0
  rich : Rich L.toArithmeticSystem
  /-- Growth along a marking with an asymptotic log of `t` if `t` tends to zero. -/
  mild (p : I → b.star.U.H.Mark) (hp : ContinuousOn p (Set.Ioi 0))
    (z : I → ℂ) (hz : ContinuousOn z (Set.Ioi 0))
    (y : b.Y.Pt)
    (lim : Tendsto (fun i => b.star.loc.pt (b.star.U.H.loc (p i))) (𝓝[>] 0) (𝓝 y))
    (rat : y b.t = 0 → Tendsto (fun i => Puiseux.q (z i) /
      b.star.U.H.eval (p i) (b.star.loc.ψ b.t)) (𝓝[>] 0) (𝓝 1)) :
    ∃ k : ℕ,
      (fun i => (L.P (p i)).val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^k) ∧
      (fun i => (L.P (p i))⁻¹.val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^k)

  /-- Requirement on a linked edge: the bank chart supplies the interior
  system and the target projection at the face. The edge parameter may
  differ by a unit specializing to 1. -/
  link (S' U : Hall) (e : Edge S'.A U.A)
    (f : Pass U b.star.U.H) (g : Pass S' S) (a : b.Y.A →+* e.A)
    (onOpen : f.ψ.comp b.star.loc.ψ = e.loc.comp a)
    (onFace : g.ψ = (e.base.comp a).comp b.x.ψ)
    (d : e.A) (unit : IsUnit d) (one : e.base d = 1)
    (coord : e.t = a b.t * d) :
    Nonempty (Link e (L.pull f) (Hom.id S') (V.pull g))

class InductionAvailable : Prop where
  anchor (S : Hall) (m : Type) [DecidableEq m] [Fintype m]
    (V : Panel 2 S m)
    (i : Complex.I ∈ S.E)
    (fl : ∃ h : ℤ, ∀ s, (V.fiber s).F h = ⊤)
    (b : CurveInduction S)
    (n : Type) [DecidableEq n] [Fintype n]
    (L : Coeff b.star.U.H n)
    (h : AtProjection V b L) : Anchor V

end OAI.AlgebraicGeometry.ZilberPink.Jacobi

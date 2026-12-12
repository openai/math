module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcSamples
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Generation
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport

/-!
# Arc certification: input

One joint_construction and possibly several affine arcs along the face.
Require exact agreement of the formal and pulled-back connections
and adapted frames along straight legs, mediated by rational functions
(`SpecializesOn`). This replaces evaluating an arbitrary infinite series.

This follows §§G6–8 of the Zilber–Pink manuscript.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Period Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

open Transport
open scoped LaurentSeries

variable [Tangent.Current]
section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]

open HodgeMetric FlagGeneration.GeometricDetection

/-- Bundling all variables, also through Nonstandard. No nonempty assumption. -/
abbrev EstimateFamily (n : Ix) := ★(HodgeEstimate n.α)

def HodgeEstimate.flower {n : Type} [DecidableEq n] [Fintype n] (X : HodgeEstimate n) :
    SeedFamily n := ⟨X.E,X.ι,X.B,X.G,X.V.vine⟩

-- Via an accessor, to avoid proof-abstraction sensitivity when referring
-- to the dependent marking type in the Nonstandard DSL.
namespace HodgeEstimate

variable {n : Type} [DecidableEq n] [Fintype n] (X : HodgeEstimate n)

abbrev basePt := center X.B
abbrev bulkAt := bulk X.B
abbrev hodge (y : X.B.D.Mark) := (X.c.fiber y).F
abbrev weight (y : X.B.D.Mark) (p : ℤ) := (X.c.fiber y).W (-p)
abbrev gaugeAt := gauge X.b X.V
abbrev Sharp := Precise X.S X.c
abbrev Straight (y : X.B.D.Mark) (a : X.ι → ℂ) (s : ℂ) :=
  X.basePt (X.walk y a s) = X.basePt y + s • a

abbrev Continues (y : X.B.D.Mark) (a : X.ι → ℂ) (s : ℂ) :=
  ContinuousAt (X.walk y a) s

end HodgeEstimate

abbrev HodgeEstimate.hall {n : Type} [DecidableEq n] [Fintype n] (X : HodgeEstimate n) := X.B.D

namespace EstimateFamily

variable {n : Ix} (X : EstimateFamily n)

abbrev Axis := ★(X.ι)
abbrev Mark := ★(X.hall.Mark)
abbrev Step := ★(EmbeddingReturn X.hall)
abbrev Slope := ★(X.ι → ℂ)

abbrev flower : Scale.Fl n := ☆X.flower

abbrev startPt (x : X.Mark) (i : X.Axis) : ★ℂ := ☆(X.basePt x i)
abbrev valAt (a : X.Slope) (i : X.Axis) : ★ℂ := ☆(a i)
abbrev landing (u : X.Step) : X.Mark := ☆u.y
abbrev bulk (y : X.Mark) : ★ℝ := ☆(X.bulkAt y)

abbrev visit (y : X.Mark) (a : X.Slope) (z : ★ℂ) : X.Mark :=
  ☆(X.walk y a z)

abbrev straight (y : X.Mark) (a : X.Slope) (z : ★ℂ) : Prop :=
  ☆(X.Straight y a z)
abbrev continuous (y : X.Mark) (a : X.Slope) (z : ★ℂ) : Prop :=
  ☆(X.Continues y a z)

abbrev flag (y : X.Mark) := asFlt ℂ n.E ✧(X.hodge y)
abbrev weight (y : X.Mark) := asFlt ℂ n.E ✧(X.weight y)

/-- Hypothesis for identifying the induced weight gauge. -/
def Sharp : Prop := ∃ b : ★ℕ, Standard b ∧ ☆(X.Sharp b)

variable (S : Scale)

/-- Bulk of sufficiently low depth for the sharp comparison. -/
def ReturnEstimates (y : X.Mark) : Prop :=
  S.dust (sLog (2 + X.bulk y))

structure Admitted (p : S.Pick) (x : X.Mark) (u : X.Step) : Prop where
  right : ☆(u.x = x ∧ u.φ = (⬡(p.aut)).toRingHom)
  mem : ☆(u.y ∈ X.S)
  unit : ☆(IsUnit (X.frame u.y))
  soft : S.Soft ☆(X.floor u.y)

/-- A metric certificate with cost parameter d. Rootedness is
used for transport from smooth samples. -/
structure Cert (d : ℕ) (x : X.Mark) (j : S.Pick → X.Step) : Prop where
  good : ☆(X.Good ⬡((d : ★ℕ)))
  rooted : S.Rooted X.flower
  pin (i) : X.startPt x i ∈ S.K
  admits (p) : X.Admitted S p x (j p)

abbrev direction (p : S.Pick) (a : X.Slope) : X.Slope :=
  ☆((⬡(p.aut)) ∘ a)

abbrev form (y : X.Mark) (a : X.Slope) := asMat ℂ n.E n.E ✧(X.form y a)

abbrev frame (y : X.Mark) := asMat ℂ n.E n.E ✧(X.frame y)

structure FormalSpecialization (p : S.Pick) (y : X.Mark) (a : X.Slope) (W : FormalTransport S.K n.E) : Prop where
  form (r c) :
    SpecializesOn (S.twist p) {z | X.straight y a z} (W.ω r c)
      (fun z => X.form (X.visit y a z) a r c)
  frame (r c) :
    SpecializesOn (S.twist p) {z | X.straight y a z} (W.G r c)
      (fun z => X.frame (X.visit y a z) r c)

variable [Finite n.E]

structure ArcInput (j : S.Pick → X.Step) (a : X.Slope) (W : FormalTransport S.K n.E) : Prop where
  pin (i) : X.valAt a i ∈ S.K
  labels : (fun r => (W.e r : ★ℤ)) = asVec ℤ n.E ✧X.e
  ready : W.Ready
  horizontal : W.F.Griff (cov dsLaurent 0)
  strings (p) : X.FormalSpecialization S p (X.landing (j p)) (X.direction S p a) W

def snap (j : S.Pick → X.Step) : ComparisonFamily S.diagram n.E :=
  ComparisonFamily.fromPointComparison S.twist _ (fun p => ✧(X.shot ⬡(j p)))

end EstimateFamily
end
end OAI.AlgebraicGeometry.ZilberPink.Availability

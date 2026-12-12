module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Shift
public import OAI.AlgebraicGeometry.ZilberPink.Transport.FiniteGates
public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridData
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DigitPair

/-! PiecewiseMinimality property for a single wire: the contract for downstream
recipe, laurentComplex-filter and sampling work.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Grid Nonstandard OAI.NumberTheory.Transcendence Groups PeriodBounds HodgeBounds DiagramBounds FourierGates
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [M : World]

abbrev pairedTest (R : Region) (n : FI) := DigitWindows.PairedData.stereo n.α R

abbrev stereo (n : ★ FI) (R : ★ Region) : Wire :=
  ☆(pairedTest R n)

abbrev JointSamples (n : ★ FI) (a : ★ Arena) :=
  ★(Spin → BlockStates (JointEstimates n) PermutationBound a)

abbrev note {n : ★ FI} {a : ★ Arena} (R : ★ Region) (song : JointSamples n a) (θ : ★ Spin) :
    (stereo n R).Register a :=
  ☆(song θ () R ())

variable [Arith M] (S : Scale)

abbrev Scale.Dist := ★(PacketField ⬡(S.L))

abbrev Scale.SampleContract (n : ★ FI) (d : S.Dist) (p : ★ TestPlan) :=
  ★(Contract n p d.K ⬡(S.k))

variable [ExactWireKit M]
namespace Protocol

variable {S} {P : Protocol S} {n : ★ FI} {R : ★ Region} {d : S.Dist} {p : ★ TestPlan}
variable (x : P.Sample (stereo n R)) (J : ★ ℝ) (t : ★ unitInterval) (τ : ★ ℝ)

structure PlaysAt (c : S.SampleContract n d p) (q : P.GridSite) (song : JointSamples n q.thermalData.arena) : Prop where
  plays : ☆(c.Plays ⬡(q.β) ⬡(q.thermalData) (d.sel ⬡(q.pick)) R J ⬡(P.t.width) t τ song)
  rep (θ : ★ Spin) :
    ∃ z : S.Phase q.β, z.s = ☆(swirl ⬡(S.k ^ q.β) θ) ∧
      q.bench.Rep ((note R song θ).shift P.t.lo) (x ⟨q,z⟩)

structure Budgets (c : S.SampleContract n d p) : Prop where
  std : Standard ☆(c.M)
  paid (β : ★ ℝ) (h : β ∈ Set.Icc S.b₀ S.b₁) : ☆(c.Paid β ⬡(S.X))
  audible (q : P.GridSite) : ∃ song, PlaysAt x J t τ c q song

variable (d p)

def LimitedEstimate (A : ★ ℝ) : Prop :=
  ∀ (t : ★ unitInterval) (τ : ★ ℝ), 0 < ☆(t : ℝ) → Limited τ → st ☆(t : ℝ) * st A < st τ →
    ∃ c : S.SampleContract n d p, Budgets x J t τ c

structure UniformTransport : Prop where
  played (p : ★ TestPlan) (h : ☆(p.Fits R)) (J : ★ ℝ) (hJ : Limited J) (hJ' : 0 ≤ J) :
    ∃ A : ★ ℝ, 1 ≤ A ∧ Limited A ∧ LimitedEstimate d p x J A

inductive PiecewiseMinimality : Prop where
  | mk (d₀ : S.Dist) (works : ∀ d : S.Dist, ☆(d₀.K ≤ d.K) → UniformTransport d x)

end Protocol
end OAI.AlgebraicGeometry.ZilberPink.Transport

module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.FiniteGates
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Tolerance
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.SampleChoices

/-!
# The specialization transaction

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds FourierGates VolumeComparison PriceSelection Groups Grid Transport Filter Arena
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable {I : Type} {L : Leaf I} {d : PacketField L} {k : ℝ}

abbrev LengthDiagram (n : FI) := Diagram (JointEstimates n) PermutationBound

/-- One request; Agenda's β field is unused, as this one request will run at
multiple β. -/
structure Call (d : PacketField L) (k : ℝ) where
  P : Settings
  t : unitInterval
  n : FI
  p : TestPlan
  m : LengthDiagram n
  c : Contract n p d.K k

namespace Call

variable (b : Call d k)

/-- The geometric circumstances under which we'll compare lengths. -/
structure RealizationData (β C : ℝ) (H : SampleChoice d k) where
  i : I
  s : ThermalData k
  pick : Pick L i
  matchS : s = H.thermalData i
  matchP : pick = H.pick i
  song : Spin → BlockStates (JointEstimates b.n) PermutationBound s.c.fuel.A
  band : Region
  play : b.c.Plays β s (d.sel pick) band b.P.J b.P.T b.t b.P.τ song
  tune (θ) : Basket.BoundedBlocks (JointEstimates b.n) b.P.T (song θ)
  self (θ) :
    let z := b.m.plate.src.emit b.P.T (song θ)
    displacement id z z ≤ b.P.ε / 16 / 24 * √(Real.log k)
  y : ℂ → s.c.fuel.A b.m.Y
  disk : DiskAt b.P.T (k^β) y
  error : D (y 0) (y 0) ≤ (100*b.P.ε)*Real.log k

  circle (θ) :
    dist (y (swirl (k^β) θ)) (b.m.sample b.P.T (song θ)) ≤ b.P.ε / 16 * √(Real.log k)
  near (z : ℂ) (hz : ‖z‖ ≤ Real.exp (-C*k)) : dist (y z) (y 0) ≤ b.P.ε / 16 * √(Real.log k)

abbrev RealizationData.cost {b : Call d k} {β C : ℝ} {H : SampleChoice d k} (r : b.RealizationData β C H) :=
  b.m.cost k (r.y 0)

abbrev RealizationData.sought {b : Call d k} {β C : ℝ} {H : SampleChoice d k} (r : b.RealizationData β C H) (q : Probe b.m.Y) :=
  q.sought k b.P.heat (r.y 0)

def Common (β C : ℝ) : Set (SampleChoice d k) :=
  { H | ∀ r r' : b.RealizationData β C H, r.cost - r'.cost ≤ b.P.tol }

structure Valid : Prop where
  big : 2 ≤ k
  good : b.P.Good
  count : b.p.N = b.P.N
  t_pos : 0 < (b.t:ℝ)
  t_le : (b.t:ℝ) ≤ 1/2
  cutoff : b.P.cutoff ≤ √(Real.log k)
  ready : Ready k b.m.plate b.p.plan

variable {b}

lemma Valid.one (h : b.Valid) : 1 < k := one_lt_two.trans_le h.big

lemma Valid.log (h : b.Valid) : 0 < Real.log k := Real.log_pos h.one

lemma Valid.width_le (h : b.Valid) : width b.m.Y ≤ b.P.D * Real.log k := by
  rw [Settings.D, ← h.count]
  exact b.m.plate.pat.width_le.trans (h.ready.fits.width_le h.one.le)

end Call
end OAI.AlgebraicGeometry.ZilberPink.Lengths

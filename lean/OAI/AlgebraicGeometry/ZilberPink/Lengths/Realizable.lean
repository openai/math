module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.LogMesh

/-!
# Showcases independent of settings

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds FourierGates VolumeComparison PriceSelection Groups Grid Transport Filter Arena
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable {I : Type} {L : Leaf I} {d : PacketField L} {k : ℝ}

variable {n : FI} {p : TestPlan}

/-- A scene presented with its inputs. -/
structure TransportData (T J τ : ℝ) (t : unitInterval)
    (c : Contract n p d.K k) (H : SampleChoice d k)
    (β : ℝ) (i : I) (pick : Pick L i) (s : ThermalData k)
    (band : Region) (song : Spin → BlockStates (JointEstimates n) PermutationBound s.c.fuel.A) : Prop where
  matchS : s = H.thermalData i
  matchP : pick = H.pick i
  play : c.Plays β s (d.sel pick) band J T t τ song

/-- Realization of the input/output relation by any disk. -/
structure LengthData (m : LengthDiagram n) (T β tol C output : ℝ) (s : ThermalData k)
    (song : Spin → BlockStates (JointEstimates n) PermutationBound s.c.fuel.A)
    (y : ℂ → s.c.fuel.A m.Y) : Prop where
  tune (θ) : Basket.BoundedBlocks (JointEstimates n) T (song θ)
  self (θ) :
    let z := m.plate.src.emit T (song θ)
    displacement id z z ≤ tol * √(Real.log k)
  disk : DiskAt T (k^β) y
  error : D (y 0) (y 0) ≤ tol * Real.log k
  circle (θ) :
    dist (y (swirl (k^β) θ)) (m.sample T (song θ)) ≤ tol * √(Real.log k)
  near (z : ℂ) (hz : ‖z‖ ≤ Real.exp (-C*k)) : dist (y z) (y 0) ≤ tol * √(Real.log k)
  reads : m.cost k (y 0) = output

def Realizable (m : LengthDiagram n) (T J τ : ℝ) (t : unitInterval)
    (c : Contract n p d.K k) (H : SampleChoice d k) (β tol C output : ℝ) :=
  ∃ i pick s band song, TransportData T J τ t c H β i pick s band song ∧
    ∃ y, LengthData m T β tol C output s song y

def Settings.margin (P : Settings) := P.ε / 16 / 24

lemma Settings.Good.margin_pos {P : Settings} (g : P.Good) : 0 < P.margin := by
  unfold Settings.margin
  have := g.ε_pos
  positivity

open Nonstandard in
@[fun_prop] lemma margin_budgeted : Budgeted Settings.margin := by
  unfold Settings.margin
  fun_prop (disch := positivity)

lemma Call.toScene {b : Call d k} (v : b.Valid)
    {H : SampleChoice d k} {β C C' x} (le : C ≤ C')
    (h : Realizable b.m b.P.T b.P.J b.P.τ b.t b.c H β b.P.margin C x) :
    ∃ r : b.RealizationData β C' H, r.cost = x := by
  obtain ⟨i,pick,s,band,song,a,y,z⟩ := h
  have he := v.good.ε_pos
  have e : b.P.margin * √(Real.log k) ≤ b.P.ε / 16 * √(Real.log k) :=
    mul_le_mul_of_nonneg_right (by unfold Settings.margin; linarith) (Real.sqrt_nonneg _)
  refine ⟨⟨i,s,pick,a.matchS,a.matchP,song,band,a.play,z.tune,z.self,y,z.disk,
    z.error.trans ?_, fun θ => (z.circle θ).trans e, fun w hw => (z.near w ?_).trans e⟩,
    z.reads⟩
  · exact mul_le_mul_of_nonneg_right (by unfold Settings.margin; linarith) v.log.le
  · exact hw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg le) (zero_le_one.trans v.one.le)))

end OAI.AlgebraicGeometry.ZilberPink.Lengths

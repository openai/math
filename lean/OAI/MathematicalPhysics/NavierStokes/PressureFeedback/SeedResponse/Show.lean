module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Unlock


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer FirstVariation
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {w : World I} {J : ℕ}

/-- Parameters of a flight performance. Units are those of the frozen cell stack.
Indexed by stack height (final slot number `J`). -/
structure Play (w : World I) (J : ℕ) where
  probe : I
  /-- Labels where wave excitation is permitted. -/
  lanes : Set AsymptoticVector3
  /-- Log wavenumber at the last cell. -/
  k : ℝ
  /-- Log rise; as in `Trial`, in *box* coordinates. -/
  rise : Rise
  /-- Price of the actuator, not in log units. -/
  price : ℝ
  /-- Time through which we read the output. -/
  stop : 𝓡
  /-- Nominal seed excitation. -/
  seed : Stack.Seed w.Sym
  /-- Actuator launch in the last cell. -/
  pulse : DifferentialLayer.Vec w.Sym
  /-- The law for the root stress, given a history of relative frame change. -/
  ring : AsymptoticVector3 → (𝓡 → AsymptoticMatrix3) → 𝓡 → AsymptoticMatrix3

variable (p : Play w J) [Params]

/-- No activity outside lanes. -/
def Muted (a : w.Sym) : Prop :=
  ∀ q ∈ w.S, q.2.1 ∉ p.lanes → a (w.here q) = 0

/-- Probe standard frequencies, no zero mode, zero outside lanes. -/
def Song (a : w.Sym) : Prop :=
  w.Sane p.probe a ∧ tone p.probe a ∧ Muted p a

/-- Result of a performance on the flight, from one starting
variation of deformation. Includes both legs and the interaction,
as a leading solution — not claiming here that these truly
model the dynamics. In `output`, we specify the root stress via
a test history of frame deformation. And we have all costs,
given a budget on the actuator and starting variation. -/
structure Reads (s : Score w J) (b : Flight w J)
    (dF : DifferentialLayer.Defo w.Sym) (f : Fast w.box) (l : Late w.box J) : Prop where
  wave : DifferentialLayer.SPred (Song p) f.X
  echo : DifferentialLayer.SPred (Muted p) (l.X (Fin.last J))
  facts : Flight.LateFacts s p.probe l
  output (x) : x.1 ∈ w.W → EqOn (w.pathM x (l.S 0))
    (p.ring x.1 (b.test (b.early s dF) 0 x)) (uIcc w.start p.stop)
  trial (σ) : p.price ≤ Real.exp σ →
    (Gauge.norm _).defo.B dF (σ + Flight.driveFee) →
      Trial p.probe s.stack b.frame p.k p.rise p.seed p.pulse (b.early s dF) f l σ

/-- Such results are available for all admissible starting variations.
Adds conditions also on the fixed data (seed, pulse, output rule). -/
structure Plays (s : Score w J) (b : Flight w J) : Prop where
  seedOK : SeedOK p.k p.seed
  writes : DifferentialLayer.SPred (Song p) p.seed.state
  actuator : DifferentialLayer.VPred (Song p) p.pulse
  ring_congr (x) {M N} : EqOn M N (uIcc w.start p.stop) → p.ring x M = p.ring x N
  static (i) : A.start (p.pulse i) = p.pulse i
  echo (dF) : b.Varies s 0 dF → ∃ f l, Reads p s b dF f l

end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes

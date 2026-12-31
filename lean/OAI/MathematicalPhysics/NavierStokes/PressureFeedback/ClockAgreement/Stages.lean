module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ClockAgreement

open Analysis.AsymptoticField BufferedCylinder LaunchDepth Cadence Ports SupplementaryPaths

variable [Scale] [p : Params]

/-- A route, two gates and two budgets. For this comparison the
long source path gets rolled through intermediate gates; our probes
need Euler patches only up to and including the shallow gate. -/
structure PathPair where
  track : LaunchDepth.Track
  deep : ℕ
  shallow : ℕ
  floor : ℝ
  fee : ℝ

def PathPair.comparison (q : PathPair) : Comparison where
  U := Track.screen q.track q.deep
  a := q.track.start q.deep
  U' := Track.screen q.track q.shallow
  a' := q.track.start q.shallow
  S := hours ∩ (Track.suffixBand q.track) q.shallow
  tilt := q.floor ^ 3
  fee := q.fee

namespace PathPair

def roll (q : PathPair) : Roll := ⟨q.track, q.shallow⟩

lemma long_open (q : PathPair) : IsOpen q.comparison.U :=
  (Track.open_screen q.track _).isOpen

lemma short_open (q : PathPair) : IsOpen q.comparison.U' :=
  (Track.open_screen q.track _).isOpen

/-- Timetable for the rank argument (`w` and `ε` as in Reach). -/
structure Layout (q : PathPair) (w ε : ℝ) : Prop where
  jumps : q.deep < q.shallow
  roll : q.roll.OK w ε
  fee_pos : 0 < q.fee
  floor_pos : 0 < q.floor

lemma Layout.ok {q : PathPair} {w ε} (h : q.Layout w ε) : q.comparison.OK where
  ord := Track.ord_screen q.track _
  ord' := Track.ord_screen q.track _
  unique := q.long_open.uniqueDiffOn
  unique' := q.short_open.uniqueDiffOn
  mem := h.roll.piece_screen (h.roll.start_piece h.jumps.le)
  mem' := h.roll.piece_screen (h.roll.start_piece le_rfl)
  sub := fun _ ht => ⟨ht.1, h.roll.enter h.jumps.le le_rfl ht.2⟩
  sub' := fun _ ht => ⟨ht.1, h.roll.enter le_rfl le_rfl ht.2⟩
  fee_pos := h.fee_pos

end PathPair

variable [Day] [Hall]

def shortE := node Day.loom (p.B 403)
def shortP := node Day.loom (p.B 437)

/-- Auxiliary gates for clock comparisons on T1. -/
class ShortGates : Prop where
  nearE : Near R₁ Day.passes shortE (p.B 403)
  nearP : Near R₁ Day.passes shortP (p.B 437)
  n_e : nodeN < shortE
  e_j : shortE < nodeJ
  star_p : nodeStar < shortP
  p_n : shortP < nodeN

/-- T1 reference, deep gate N. -/
def pairE : PathPair :=
  ⟨t1, nodeN, shortE, Real.exp (p.B 403), Real.exp (p.B 402)⟩

/-- T1 ghost, deep gate ★. -/
def pairP : PathPair :=
  ⟨t1, nodeStar, shortP, Real.exp (p.B 437), Real.exp (p.B 435)⟩

/-- T2 clearing, deep gate V. -/
def pairK [Encore] [Act] : PathPair :=
  ⟨t2, nodeV, t2.m, Real.exp rNeck, Real.exp (p.B 799)⟩

variable [Encore] [Act] [GridOK] [Calendar] [Routes]

lemma layoutE [ShortGates] : pairE.Layout aperture scoreErr :=
  ⟨ShortGates.n_e, Roll.ok₁ ShortGates.nearE.lt.le, Real.exp_pos _, Real.exp_pos _⟩

lemma layoutP [ShortGates] : pairP.Layout aperture scoreErr :=
  ⟨ShortGates.star_p, Roll.ok₁ ShortGates.nearP.lt.le, Real.exp_pos _, Real.exp_pos _⟩

lemma layoutK : pairK.Layout encoreW 1 :=
  ⟨GridOK.v.lt, Roll.ok₂ le_rfl, Real.exp_pos _, Real.exp_pos _⟩

end PressureFeedback.ClockAgreement

end

end OAI.MathematicalPhysics.NavierStokes

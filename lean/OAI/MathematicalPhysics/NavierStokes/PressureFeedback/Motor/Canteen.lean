module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Drive
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Attach
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Resort

/-!
# Canteen

Station motion and layer elimination (Paper III). We pass deformation
data to layer elimination and pick up stresses. Billing one tray at
a time means we can do this at the appropriate radius, e.g., at a
large radius if consuming through a short prefix. An estimate of
stress minus leader on the tray (`Item`) then gives the corresponding
coupon after sliding to correct for motion. Leader and actual stress
here are already sums (through a prefix, or on a segment). We do not
need the slots or equations themselves.

The quantitative hypotheses and Layer setup are supplied per campaign.
Here we also handle interaction with the K sector geometry; layers
operate sparsely within the workspace, charges are made on a larger
(expanding) domain and corrections sold there.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField StressInverse MovingDomain Set PressureFeedback NonlinearStack
open scoped FastCol Matrix Matrix.Norms.Elementwise
open Real (exp log)

variable [Scale] [Params] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I}

/-- Deformation pair of the reference motion, in relative convention in K. -/
def anchor (d : StressInverse.ProbeBudget) (w : World I) : DifferentialLayer.Defo w.Sym :=
  (w.writeM (aside (MovingDomain.frame d.Y)),
   if d.tier = .K then 0 else w.writeM (aside (MovingDomain.frame (MovingDomain.dot d.Y))))

/-- Correction velocity for relative deformation; zero except in K. -/
def correction (d : StressInverse.ProbeBudget) (v : Vec) : Vec :=
  if d.tier = .K then MovingDomain.dot d.Y ∘ MovingDomain.along (relabel d v) else 0

/-- Deformation input for a batch: gradients of root and (actual or
relative) velocity. -/
def motor (d : StressInverse.ProbeBudget) (w : World I) (v : Vec) : DifferentialLayer.Defo w.Sym :=
  (w.writeM (aside (MovingDomain.frame (root d v))),
   w.writeM (aside (MovingDomain.frame (MovingDomain.dot (root d v) - correction d v))))

/-- Tariff on stress errors: no loss in E, speed elsewhere. -/
abbrev tariff (d : StressInverse.ProbeBudget) : ℝ :=
  exp (d.tier.which 0 ((inferInstance : Params).B 456.7) ((inferInstance : Params).B 813))

/-! ## Guarantees to callers -/
variable (d : StressInverse.ProbeBudget) (s : Score w J) (l : Pantry w)

/-- One reference anchor. Coarse pricing; in E/P applications the
reference itself often needs sharper or different units. -/
structure BaseFrame : Prop where
  read : ∀ p ∈ w.S,
    let q := (p.1, p.2.1)
    SymbolAlgebra.A.mat (w.here p) (anchor d w).1 = MovingDomain.frame d.Y q ∧
    SymbolAlgebra.A.mat (w.here p) (anchor d w).2 =
      if d.tier = .K then 0 else MovingDomain.frame (MovingDomain.dot d.Y) q
  cost {p} : d.tier.resolution ^ 3 ≤ exp p → l.stock.F.B (anchor d w) p
  exactK {p} : d.tier = .K → d.tier.resolution ≤ exp p → l.stock.F.B (anchor d w) p
  loc {J : ℕ} {s : Score w J} : DifferentialLayer.DPred (s.stack.pref 0) (anchor d w)

/-- The deformation input at a candidate. -/
structure Fed (v : Vec) (b : ℝ) : Prop where
  near {p} : b * d.tier.speed ≤ exp p →
    l.stock.F.B (motor d w v - anchor d w) p
  loc : DifferentialLayer.DPred (s.stack.pref 0) (motor d w v)
  restore {z : DifferentialLayer.Run w.Sym J} :
    z.F 0 = motor d w v → (∀ p ∈ d.eraLedger.dom, (MovingDomain.frame (root d v) p).det = 1) →
    s.Root z (root d v) (correction d v)

variable [HarmonicTransfer.Return.Baseline]

structure Service : Prop where
  /-- Reference. -/
  base : _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.BaseFrame d l
  /-- Running at a given velocity. -/
  feed {v b} : Mild d v b →
    _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Fed d s l v b
  /-- Marked for plots. -/
  pulse {v b} : (∀ z : 𝓡, ‖z‖ < 1 → Mild d (v z) b) → Pulse d.D v →
    (Mark.analytic _).defo.ok (motor d w ∘ v)

  /-- Price a symbol as a station stress. -/
  loan {S p} : DifferentialLayer.MPred s.Seal S → l.stock.S.B S p →
    MovingDomain.LineExtensionBound d.L (mute (w.padM S)) (exp p)
  slid {S p v b} : DifferentialLayer.MPred s.Seal S → l.stock.S.B S p → Mild d v b →
    MovingDomain.LineExtensionBound d.L (slide d v (mute (w.padM S))) (exp p)
  force {F p} : DifferentialLayer.VPred s.Seal F → l.stock.shift.B F p →
    MovingDomain.LineExtensionBound d.L (mute (w.padV F)) (exp p)
  rough {S p} : d.tier = .E → DifferentialLayer.MPred s.Seal S → l.stock.S.B S p →
    d.Rough (mute (w.padM S)) 0 (exp p)

  /-- Price a whole tray. -/
  offer {X : Type} [AddCommGroup X] [Module 𝓡 X] {c : Account d X}
      {A L : Candidate X → DifferentialLayer.Mat3 w.Sym} {price discount k b} :
    c.Road b →
    (∀ x, c.Here x → Item s l (A x) (L x) price discount) →
    (∀ P, c.Plot P → (Mark.analytic _).mat.ok (A ∘ P)) →
    (∀ P, c.Plot P → (Mark.analytic _).mat.ok (L ∘ P)) →
    tariff d * exp discount ≤ k / 2 →
    b * d.tier.speed ^ 2 * exp price ≤ k / 2 →
    k ≤ c.radius →
    c.Offer (fun x => slide d x.1.v (mute (w.padM (A x))))
      (fun x => mute (w.padM (L x))) k

  /-- Extra bill, for P forces and their returned stress corrections.
  The same ceiling for both. -/
  disturbance {X : Type} [AddCommGroup X] [Module 𝓡 X] {c : Account d X}
      {F : 𝓡 → Candidate X → DifferentialLayer.Vec w.Sym}
      {S : 𝓡 → Candidate X → DifferentialLayer.Mat3 w.Sym} {b p} :
    c.Road b →
    (∀ z, ‖z‖ < 1 → ∀ x, c.Here x →
      DifferentialLayer.VPred s.Seal (F z x) ∧ l.stock.shift.B (F z x) p ∧
      DifferentialLayer.MPred s.Seal (S z x) ∧ l.stock.S.B (S z x) p) →
    (∀ Z, Disc Z → (∀ z, ‖z‖ < 1 → ‖Z z‖ < 1) → ∀ P, c.Plot P →
      (Mark.analytic _).vec.ok (fun z => F (Z z) (P z)) ∧
      (Mark.analytic _).mat.ok (fun z => S (Z z) (P z))) →
    (∀ x, c.Here x → F 0 x = 0 ∧ S 0 x = 0) →
    d.tier.speed * exp p ≤ c.radius / 2 →
    c.Disturbance (fun z x =>
      d.raw (slide d x.1.v (mute (w.padV (F z x)))) +
      d.stress (slide d x.1.v (mute (w.padM (S z x)))))

/-- Motion pricing theorem. -/
class Canteen : Prop where
  base {d : StressInverse.ProbeBudget} {I : Type} [Fintype I] [DecidableEq I] {w : World I}
      {l : Pantry w} : Arena d l → d.Climate → BaseFrame d l
  service {d : StressInverse.ProbeBudget} {I : Type} [Fintype I] [DecidableEq I] {w : World I}
      {J} {s : Score w J} {l : Pantry w} :
    Matches d s l → d.Climate → Service d s l

alias Arena.base := _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen.base
alias Matches.service :=
  _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen.service

end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes

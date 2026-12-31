module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCloseCuts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitLocus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineInterference
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadius

/-!
# The plant reduction: open-cut input/output formulation

Our contract with the circuit compiler. The past test is stated using arcs: a would-be linearized
solution supplies target desk variations, and if we realize these in the
`total` coordinate then the corresponding `miss` variation must vanish
on past and `metric` recover the given solution variation there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open ER Fifth

@[expose] section
variable [Epoch]

/-- Working cap index. -/
def Closing (x : ℝ) : Prop := eps0 ≤ x ∧ x ≤ 0.05

/-- A field and the tapes at memory/drive cuts in external units. -/
abbrev Desk := TenF × Cuts

def Desk.range (d : View K (X 4)) (x c : ℝ) : Range Desk :=
  (Range.band d 0 x (-c)).prod (Cuts.range x c)

def Desk.capRange (d : View K (X 4)) (x : ℝ) : Range Desk :=
  (range d x 0).on fun p => ∃ c, (range d x c).good p

/-- The plant, in open-cut form.
First coordinate of its input is external low metric increment from gStar,
on work55. Thus via fullLF we can supply LF and settings.
The cut values are imposed as inputs for the whole open circuit.
Outputs include the low bound field, raw residual, cut returns, full metric.
The interference `noise` acts instead on a field on work20. -/
structure Machine where
  bound : Desk → TenF
  residual : Desk → TenF
  reply : Desk → Cuts
  metric : Desk → TenF
  noise : TenF → TenF

namespace Machine

local notation "Ω" => (workV 20)
local notation "Ωu" => (workV 55)
local notation "Ωe" => (workV 25)

def total (M : Machine) (p : Desk) : Desk :=
  (p.1 + M.bound p, p.2)

def miss (M : Machine) (p : Desk) : Desk :=
  (M.residual p, p.2 - M.reply p)

def box (x : ℝ) : Range Desk := Desk.range Ωu x b

/-- Matched input (residual zero, cuts agree). -/
structure Solves (M : ℋ Machine) (p : ℋ Desk) : Prop where
  good : (box eps0).good p
  zero : (Ω).Null (M.residual p)
  cuts : Cuts.Similar p.2 (M.reply p)

/-- Raw equations and regularity. -/
structure Works (M : ℋ Machine) : Prop where
  bound {x : ℝ} : Closing x →
    Regular (box x) (.band Ω 0 x (-(1.1 * b))) M.bound
  /-- Fixed upper price here (a finite upper bound is enough). -/
  outputs {x : ℝ} : Closing x →
    ∃ c : ℝ, Regular (box x) (.band Ω 0 x c) M.residual ∧
      Regular (box x) (Cuts.range x (-c)) M.reply
  metric {x : ℝ} : Closing x →
    Regular (box x) (.band Ωe 0 1 0) M.metric
  solves {p : ℋ Desk} : Solves M p →
    (Ωe).Band 0 1 (-0.9 * b) (M.metric p - gStar) ∧
    (Ω).Null (law.F (M.metric p))
  /-- The past linear necessity test. -/
  necessity {p : ℋ Desk} : Solves M p →
    let collar := workV (20 + K.val ^ (-0.0005 : ℝ))
    ∀ u : ℋ TenF, collar.Cap (Epoch.big 500000) u →
    collar.past.Null (law.linF (M.metric p) u) →
    ∃ (target : ℋ Desk) (C : ℝ),
      (Desk.capRange Ω 0.05).good target ∧
      ∀ (r : ℋ ℝ), K.Bd (-C) r → ∀ f : ℋ (ℝ → Desk),
      Ev (f 0 = p) →
      (∀ t : ℋ ℝ, K.Bd 0 t → (box 0.05).good (f t)) →
      (box 0.05).plot f →
      (Desk.capRange Ω 0.05).agrees .here
        (K.pcoeff .arc (fun t => M.total (f t)) 1) (r • target) →
      (Desk.capRange Ω 0.05).agrees .test
        (K.pcoeff .arc (fun t => M.miss (f t)) 1) 0 ∧
      RefTime.test.Agrees Ω
        (K.pcoeff .arc (fun t => M.metric (f t)) 1) (r • u)

/-- Further sizes for sharp plant tests. -/
structure Sharp (x : ℝ) (p : ℋ Desk) : Prop where
  good : (box x).good p
  paid : Cuts.Paid x (uBudget-10^7) p.2
  lf : lfView.Band root x (0.11*b) (fullLF p.1)

/-- Detector samples, from the contribution of a given low field at
the bus. The reading is insensitive to changes invisible at detector
events. -/
def readings [Cur] (f : LF) : Samples :=
  fun i j k => sensor i j k (fun x => (f x).1)

/-- Programmed by an emission prescription (on low inputs;
`raster` for a given Album), and a reply program. -/
structure Programmed (M : ℋ Machine) (emit : ℋ (Fifth.Low → TenF))
    (R : ℋ Bus.Reply) : Prop extends Works M where
  interference {x : ℝ} : Closing x → Interference bendRadius x M.noise
  /-- Comparison interference stationary at the base. -/
  stationary (τ : RefTime) : τ.Batch → τ.Agrees Ω (M.noise 0) (M.noise 0)
  emission {x : ℝ} {p : ℋ Desk} {h : ℋ TenF} {l : ℋ LF} :
    Closing x → Sharp x p →
    (Ω).Band root x (-1.69 * b) h →
    strongView.Null (fullLF p.1 - fullLF (outward h)) →
    LFGood z b l →
    lfView.Bd (-(0.45 * s * z)) (fullLF p.1 - l) →
    (Ω).Low root (-(5 * theta))
      (M.residual p - (law.F (gStar + p.1) - M.noise h - emit (l, p.2.lowDrive)))
  /-- Readings taken on a field agreeing with the actual one on the bus,
  but quieter at top order elsewhere. -/
  send {x : ℝ} {p : ℋ Desk} {f : ℋ LF} :
    Closing x → Sharp x p →
    lfView.Band root x (-(uBudget-10^6)) f →
    lfView.Band root 0 (-(uBudget-10^6)) (fun x => (f x).2) →
    busView.Null (fullLF p.1 - f) →
    Cuts.Paid x (uBudget+10^5) (M.reply p - returnTpl R p.2 (readings f))

end Machine
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

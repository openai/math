module

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Agenda
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertionProbe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeHarmonicGrading


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open Cadence SymbolAlgebra DifferentialLayer
open BufferedCylinder (Day)
open scoped Matrix.Norms.Elementwise

variable [Scale] [p : Params]

lemma seed_disc [HarmonicTransfer.FarApart] : ‖tau / slack‖ < 1 := by tfast

lemma seed_slack : tau / slack * slack = tau :=
  div_mul_cancel₀ _ (cpowN_pos _).ne'

/-!
## Q input

The Q construction supplies scripts for slots 0, 1: an `Isle` over the
`root` frame, with readiness and pricing guarantees. Note the
`voices` price for static launch amplitudes as opposed to solver
rates. Also `shore`, keeping track of the Q lanes.
-/

section

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Material.Farm]

/-- For Q slots. -/
def buy : Set AsymptoticVector3 :=
  (⋃ i, (Station.beacon i).U) ∪ ⋃ i, (Station.ordinary i).U

/-- For KH slots. -/
def sell : Set AsymptoticVector3 := ⋃ i, (Station.port i).U

theorem apart [StationLaw] {y : AsymptoticVector3} (hs : y ∈ sell) : y ∉ buy := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs
  rintro (hh | hh) <;> obtain ⟨j, hj⟩ := mem_iUnion.mp hh <;> cases StationLaw.unique hi.2 hj.2

variable [Room] [Stage] [Gates] [InsertionBounds]

/-- User interface for Q island (see Volley.Reception). -/
class Radio where
  isle : Isle Room.world 16

class Receives [Radio] : Prop where
  start : Radio.isle.start = 0
  shore : Radio.isle.shore ⊆ buy
  base : Radio.isle.base = root
  flat (i) : i < 2 → (Radio.isle.jar i).cup.small = 0
  ready (dark) : Radio.isle.Ready (flag dark) (pantry dark) terms cupFee 2
  voices (i) : i < 2 → ∀ z ∈ (flag false).S, ‖(Radio.isle.jar i).reed.v z‖ ≤ exp (p.B 806)

end

/-!
## KH input

The KH construction supplies further scripts (slots 2 through 16). Ordinary
single-angle data, in their own lanes. Also the ingredients for
admitting the extra probe angle at the final slot, including an
augmented solver pivot. This one must let us:

* keep the launch potential interpretation, even its elementary
  probe structure, despite extra tuning;
* recover the ordinary pivot when used in the dark;
* run the solver in families (analyticity and prism).

The pivot tests allow a change of leading deformation off the KH
lanes; this is so we can actually splice with Q.
-/

section

variable [Room]

/-- KH data (remaining slots). -/
class Writer where
  cup : Slot 16 → SingleAngleGeometry Room.world
  vowel : Slot 16 → XA → 𝓡
  lead : Node 16 → DifferentialLayer.Defo Room.world.Sym
  back : DifferentialLayer.State Room.world.Sym → LayerSplice.Knob Room.world.Sym
  /-- Knob mode per unit seed (the nominal seed amount is τ of these). -/
  shape : LayerSplice.Knob Room.world.Sym

variable [Writer]

/-- Launch amplitude as vertical data. -/
def Writer.m (i) := Room.world.vertical (Writer.vowel i)

/-- Velocity seed for the echo. -/
def seed := tau • Writer.shape.2.1

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]
  [Material.Farm] [Stage] [Gates] [InsertionBounds]

namespace Writer

/-- Solo-slotting. -/
structure Script (i : Slot 16) : Prop where
  voice : (flag true).Voice i (vowel i)
  size : ∀ z ∈ (flag true).S, ‖vowel i z‖ ≤ exp (p.B 806)
  shore {x} : x.1 ∈ Room.world.W → (score false).Active i x → x.1 ∈ sell
  good : (cup i).Good (score true) i
  flat : (cup i).small = 0
  ref : (cup i).F = lead i.castSucc
  link : lead i.succ = lead i.castSucc + (cup i).offset (m i)
  prices (d) : ∃ a : ℝ, tax a ≤ p.B 812.55 ∧
    (cup i).Priced (stock d) a a ∧ (cup i).Cheap (stock d) a (m i)

/-- Final-slot seat, independent of seed amount. -/
def throne (F : DifferentialLayer.Defo Room.world.Sym) : Seat Room.world.Sym :=
  { (cup 16).seat (m 16) F with back }

/-- Preservation of admissible source type amidst tuning. -/
structure Ink (v : DifferentialLayer.Vec Room.world.Sym) : Prop where
  static : A.Static (v 2)
  vertical : v = Pi.single 2 (v 2)
  mean : ((score false).cell 16).avg (v 2) = 0
  modes : ∀ t ∈ Room.world.U, ∀ z ∈ (flag false).S,
    BasicModes (vary (fun y => (v 2) (Room.world.here (t, y))) z)

/-- Admissibility test at final slot. Allows prepending the Q
deformation (it changes no active KH aperture). -/
structure Margin (F : DifferentialLayer.Defo Room.world.Sym) : Prop where
  pref : DifferentialLayer.DPred ((score false).stack.pref 16) F
  agree {x} : x.1 ∈ Room.world.W → x.1 ∈ sell →
    ∀ t ∈ Room.world.U, Room.world.pathF x F t = Room.world.pathF x (lead 16) t

/-- Mark preservation for the augmented pivot. -/
def Keeps (M : Mark Room.world.Sym) : Prop :=
  M.Back (stock false) ((score false).cell 16) ((score false).stack.compactAt 17) (fun _ => back)

/-- Final-slot pivot. -/
structure Special : Prop where
  ink {z r} : DifferentialLayer.SPred ((score false).stack.compactAt 17) z →
    ((stock false).res ((score false).cell 16)).B z r → Ink (back z).1
  agree {z} : DifferentialLayer.SPred ((score true).stack.compactAt 17) z →
    back z = (0, (cup 16).undo (m 16) z)
  pivot {F} : Margin F → (throne F).Pivot (stock false)
    ((score false).cell 16) ((score false).stack.compactAt 17) (p.B 812.62)
  prism : Keeps (Room.world.prism 18)
  analytic : Keeps (Mark.analytic _)

/-- Final-slot seed. -/
structure Letter : Prop where
  loc : KPred ((score false).stack.compactAt 17) shape
  fee : (stock false).knob.B shape (p.B 812.62)
  ink : Ink shape.1
  kernel {F} : Margin F → (throne F).pivot ((score false).cell 16) shape = 0
  prism : (Room.world.prism 18).knob.ok (fun z => z • shape)

end Writer

class Supplies : Prop where
  script (i) : 2 ≤ i → Writer.Script i
  start : Writer.lead 2 = root
  special : Writer.Special
  letter : Writer.Letter

end

/-!
## The fast solve
-/

section

abbrev Dial := Knurl (Fin 19)

def rack (x : Dial) : Rack (Fin 19) 16 := Pi.single 1 x

variable [Room] [Stage] [Gates] [Writer] [Radio]

def legal (x : Dial) := (flag true).Legal 1 x

open Radio

/-- Relative leading flight in the sector workspace. -/
def flight (x : Dial) : Flight Room.world 16 where
  F j := if j < 2 then isle.ref (rack x) j else Writer.lead j + isle.tide (rack x) 2
  cup i := if i < 2 then (isle.jar i).cup else Writer.cup i
  m i := if i < 2 then (isle.jar i).m (rack x i) else Writer.m i

/-- Same batch formula when solving unseeded. -/
def volley (x : Dial) (F : DifferentialLayer.Defo Room.world.Sym)
    (η : 𝓡) : Batch Room.world.Sym 16 where
  toFrame := (flight x).frame
  root := F
  back i :=
    if i = 16 then Writer.back
    else fun z => (0, ((flight x).cup i).undo ((flight x).m i) z)
  seed i := ((flight x).m i, (flight x).X i) + if i = 16 then η • Writer.shape else 0

/-- Complete run. -/
def play (x : Dial) (F : DifferentialLayer.Defo Room.world.Sym) (η : 𝓡) :=
  solve (score false).stack (volley x F η) 17

/-- Read solver's choir, including in the slot with seed and tuning. -/
def launch (z : DifferentialLayer.Run Room.world.Sym 16) : Banner.Choir (Fin 19) 16 :=
  fun i y => z.m i 2 (Room.world.here (Room.world.start, y))

variable [InsertionBounds] [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Material.Farm]

/-- A particular dial; ultimately the one in the seeded solution. -/
class Chosen where
  dial : Dial

abbrev Chosen.flight [Chosen] := FinalInsertion.flight Chosen.dial

/-- Geometry certificate for a given dial: splicing the flights worked,
leaving each original island alone away from the other's lanes. -/
class Agreement [Chosen] : Prop where
  dial : isle.Legal (flag true) 2 (rack Chosen.dial)
  path : (flight Chosen.dial).Path (score true)
  ticket : (flight Chosen.dial).Ticket
  zero : (flight Chosen.dial).F 0 = root
  radio {z} : z.1 ∈ Room.world.W → z.1 ∉ sell → ∀ j, ∀ t ∈ Room.world.U,
    Room.world.pathF z ((flight Chosen.dial).F j) t =
    Room.world.pathF z (isle.ref (rack Chosen.dial) (min j 2)) t
  writing {z} : z.1 ∈ Room.world.W → z.1 ∉ buy → ∀ j, ∀ t ∈ Room.world.U,
    Room.world.pathF z ((flight Chosen.dial).F j) t =
    Room.world.pathF z (Writer.lead (max j 2)) t

end

/-!
## Solver guarantees
-/

variable [Room] [Stage] [Gates]

section

variable [InsertionBounds]

/-- Solver inputs. In dark mode too, we run `play` exactly as written. -/
structure Token (dark : Bool) (x : Dial)
    (F : DifferentialLayer.Defo Room.world.Sym) (η : 𝓡) : Prop where
  dial : legal x
  loc : DifferentialLayer.DPred ((score dark).stack.pref 0) F
  near : (stock dark).F.B (F - root) (-(target 0))
  small : ‖η‖ ≤ ‖slack‖
  dark : dark = true → η = 0

theorem Token.zero [Tuned] (d : Bool) : Token d 0 root 0 :=
  ⟨Banner.Legal.zero, Tuned.root_loc _, by rw [sub_self]; exact Gauge.zero _,
    by simp, fun _ => rfl⟩

end

variable [Writer] [Radio] [InsertionBounds]

/-- Leader payment depending on just the dial. -/
def pay (x : Dial) :=
  (Master.ell 0) ^ 2 • Radio.isle.offer 0 0 +
  (Master.ell 1) ^ 2 • Radio.isle.offer 1 x

/-- Solver stress, full fees. -/
def net (x : Dial) (F : DifferentialLayer.Defo Room.world.Sym) (η : 𝓡) :=
  (score false).stack.stress (play x F η) 0

def budget := p.B 813 - 2 * Master.toll 0
def discount := -(2 * Master.toll 1) - p.B 815.1

/-- Conclusions for one request. -/
structure Recital (dark : Bool) (x : Dial) (F : DifferentialLayer.Defo Room.world.Sym) (η : 𝓡) :
    Prop extends Motor.Item (score dark) (pantry dark) (net x F η) (pay x) budget discount where
  yield : Yield (score dark).stack (stock dark) terms (volley x F η) 17 (play x F η)
  vertical (i) :
    (play x F η).m i = Room.world.vertical (launch (play x F η) i)
  loud : (flag false).Loud (launch (play x F η)) 17 (exp (p.B 806))
  first : launch (play x F η) 0 = launch (play 0 root 0) 0
  modes : ∀ y ∈ (flag false).S, BasicModes (vary (launch (play x F η) 16) y)

/-- Family conclusions (analytic). -/
structure Concertian (x : 𝓡 → Dial)
    (F : 𝓡 → DifferentialLayer.Defo Room.world.Sym) (η : 𝓡 → 𝓡) : Prop where
  runs : ((Mark.analytic _).runs 16).ok (fun z => play (x z) (F z) (η z))
  net : (Mark.analytic _).mat.ok (fun z => net (x z) (F z) (η z))
  pay : (Mark.analytic _).mat.ok (pay ∘ x)
  launch (i) : (flag false).DiscKnurl (fun z => launch (play (x z) (F z) (η z)) i)

/-- Family conclusions (seeding). -/
structure Bloom (x : Dial) (F : DifferentialLayer.Defo Room.world.Sym) : Prop where
  token : ∀ z, ‖z‖ < 1 → Token false x F (z * slack)
  runs : ((Room.world.prism 18).runs 16).ok (fun z => play x F (z * slack))
  net : (Room.world.prism 18).mat.ok (fun z => net x F (z * slack))
  launch (i) : ∀ y ∈ (flag false).S,
    Asymptotic.Prism (fun z => vary (launch (play x F (z * slack)) i) y)

/-- Sidebands with sharp leader in velocity; tiny launch probe modes. -/
structure Accent (x : Dial) (F : DifferentialLayer.Defo Room.world.Sym) : Prop where
  slip : ∃ r, DifferentialLayer.VPred (A.Indep 18) r ∧
    ‖((play x F tau).X 16).1 - r - seed‖ ≤ exp (logSeed - p.B 817.7)
  tiny : Probe (flag false).S (launch (play x F tau) 16) (exp (p.B 840 - p.B 900 / 2))

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Material.Farm]

class Rehearsed : Prop where
  recital {d x F η} : Token d x F η → Recital d x F η
  concert {d x F η} :
    (∀ z : 𝓡, ‖z‖ < 1 → Token d (x z) (F z) (η z)) →
    (flag false).DiscKnurl x → (Mark.analytic _).defo.ok F → Disc η →
    Concertian x F η
  bloom {x F η} : Token false x F η → FinalInsertion.Bloom x F
  accent {x F η} : Token false x F η → Accent x F
  sail [Chosen] : legal Chosen.dial → Agreement

alias Token.recital := Rehearsed.recital
alias Token.bloom := Rehearsed.bloom
alias Token.accent := Rehearsed.accent

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes

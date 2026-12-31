module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Projection
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Sales
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Drive
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Setup
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

section

/-!
## Warm booking

One cache for local launches, from the deep solver.

* Also pay the earlier coupons, right from cache.
* For prism launches, players are also prism-graded; **earnings**
  have even parity. This will be used to get a much sharper smallness
  than one would from looking at the wave amplitude costs alone.
-/

variable [Scale] [p : Params]

open LayerMatching

abbrev Songs := Cast (Fin 19) 16

class Closet where
  lend : Songs → ℕ → Player (Fin 19)

def load [Closet] (f : Songs) : Warm :=
  ⟨f, Closet.lend f⟩

open Cadence LaunchLabels
open BufferedCylinder (Day Hall Signal)
open scoped Matrix Matrix.Norms.Elementwise

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [Material.Farm] [ReferenceMotion.Plate] [BufferedCylinder.Signal]
variable [Room] [Stage] [Gates]
variable [Return.Baseline]

/-- Previous-leg payments, on the local workspace (disk). -/
def Warm.tips (w : Warm) : Repinning.Bill :=
  SupplementaryPaths.extras nodeV
    (SupplementaryPaths.coupon SupplementaryPaths.light₂ Address.disk (fun i => w.leg i 0))

abbrev tips [Closet] (f : Songs) := (load f).tips

/-- Launch disc. -/
structure Order (f : 𝓡 → Songs) : Prop where
  opens : ∀ z, ‖z‖ < 1 → Opens (f z)
  fixed : ∀ z, ‖z‖ < 1 → (f z).π = (f 0).π
  plot (i) : ∀ y ∈ (flag false).S, Disc (fun z => (f z).m i y)

/-- Vec prism test. -/
def Glitters (D : Set Pt) (f : 𝓡 → Pt → AsymptoticVector3) : Prop :=
  ∀ y ∈ D, ∀ k, Asymptotic.Prism (fun z ξ => f z (y.1, y.2.1, y.2.2 + Pi.single 18 ξ) k)

structure Rainbow (f : 𝓡 → Songs) : Prop extends Order f where
  prism (i) : ∀ y ∈ (flag false).S,
    Asymptotic.Prism (fun z => vary ((f z).m i) y)

class Staffed [Closet] : Prop where
  runs {f} : Opens f → (load f).Runs
  spread {f} : Opens f → ∀ {i}, i ≤ nodeV → ∀ y ∈ ((extra i).stage (flag false)).S, ∀ θ,
    ‖(Closet.lend f i).Y y - (Closet.lend f i).Y (y.1, y.2.1, θ)‖ ≤
      exp (-p.B 824) / R₂ i
  recital {f} : Order f → ∀ {i}, i ≤ nodeV →
    LayerMatching.Recital (extra i) (flag false) (fun z => Closet.lend (f z) i)
  plot {f} : Order f → Repinning.Bill.Plot (tips ∘ f)
  even {f} : FinalInsertion.Rainbow f → ∀ z, ‖z‖ < 1 → tips (f (-z)) = tips (f z)
  rainbow {f} : FinalInsertion.Rainbow f → ∀ {i}, i ≤ nodeV →
    Tinted (extra i) 18 (fun z => Closet.lend (f z) i)

/-!
## Carrying the bill through Picard

The first-slot footprint has to be paid before the full pose and
launch are known. There is a charge of order the reserve that,
up to a very small error, covers the **whole** warm extras bill change
from adding the K waves. It works for nearby slow launch amendments
and with all later slots.
-/

variable [Closet] [WindingPlacement.Interlude] [VorticityClearance.Cleared]

def change := exp (p.B 813) * reserve

/-- Advance bill given the first voice (`m 0`). -/
class Credit : Prop where
  slowly {π} : VorticityClearance.Seal π → Slow π
  advance {m} : (flag false).Loud m 1 (exp (p.B 807)) →
    ∃ b, Repinning.Cash RP.D b reserve ∧
      ∀ f, Opens f → f.m 0 = m 0 →
      VorticityClearance.Seal (f.π - VorticityClearance.Cleared.launch 0) change →
      ∀ r : VorticityClearance.Pass, r.Valid → r.π = f.π →
      Repinning.Cash RP.D (tips f - r.prev - b) (radius / 4)

end


namespace Gap

variable [Scale] [p : Params]

open Cadence VorticityClearance StressInverse MovingDomain
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [LaunchLabels.Address] [Material.Farm] [ReferenceMotion.Plate]
variable [Return.Baseline] [Repinning.Base] [Cleared] [VorticityClearance.Rough]
variable [InsertionBounds]

abbrev d := desk false

/-- The small correction to be extended. -/
abbrev Steering (x : Pose) (g : Stress) := Steers d x g span arena pen

def root (x : Pose) := ferry d Rough.y x

variable [Room] [VorticityPreparation.LaunchDepth.Cabinet]

structure Arrives (x : Pose) (g : Stress) : Prop where
  active : Glue.Active span arena d.launch (span ×ˢ pen)
    (Function.uncurry ((Cleared.x + x.b).shorter t2 nodeV))
    (root x) g (vertical (Cleared.launch 0 + x.p)) 0
  start : EqOn (MovingDomain.freeze (root x) d.launch)
    (WindingPlacement.gate₂ nodeV ∘ VV.shift Rough.bias) arena
  era : EqOn (root x) (Motor.root d x.v) d.eraLedger.dom
  glow : ∀ t ∈ span, ∀ y,
    SupplementaryPaths.aura arena (root x) t y =
      SupplementaryPaths.aura front Cleared.vanguard t y + MovingDomain.glow d.D d.Y x.v (t, y)
  safe : ∀ q ∈ span ×ˢ arena, Repinning.Safe q.1 (root x q)
  nice : floor.Nice (aside (root x))
  near : ∀ q ∈ span ×ˢ arena,
    ‖root x q - Rough.y q‖ ≤ exp (-p.B 824) ∧
    ‖MovingDomain.dot (root x) q - MovingDomain.dot Rough.y q‖ ≤ exp (-p.B 824)

class Pass : Prop where
  arrives {x g} : Steering x g → Arrives x g
  pulse {x} : (∀ z : 𝓡, ‖z‖ < 1 → ∃ g, Steering (x z) g) →
    d.PosePlot x → Motor.Pulse (span ×ˢ arena) (root ∘ x)

end Gap

section

variable [Scale] [p : Params]

open Cadence VorticityClearance Repinning StressInverse
open BufferedCylinder (Day Hall Signal)
open scoped Matrix Matrix.Norms.Elementwise

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [BufferedCylinder.Signal]
variable [LaunchLabels.Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [Material.Farm] [ReferenceMotion.Plate]
variable [Room] [Stage] [Gates]
variable [InsertionBounds] [Radio] [Writer] [Closet]
variable [Return.Baseline] [Repinning.Base] [Cleared]

open Motor

/-!
## Broad payment, brought forward

* Use advance credit to price the first slot even before knowing
  the slower part of the launch.
* Ask affine carrier for a pose. It covers bias plus advance cash,
  adjusting also for its own launch change.
* Together these buy the whole reference problem except:
  * the stress beyond bias;
  * a tiny discrepancy on earlier paths (**after** filling the
    remaining slots);
  * the nonlinear Euler correction.

This is one possible starting point for the solve; take **one and the
same** for both modes.
-/

/-- Earlier-leg extras, at reference launch. -/
abbrev posted := (Cleared.pass 0).prev

/-- Slow launch after amendment. -/
def tag (x : Pose) := Cleared.launch 0 + x.p

/-- Full pack at a pose. -/
def sumPack (x : Pose) := Cleared.x + x.b

/-- Repin target: the requested pin increment so that the *sum* is pinned. -/
def ping (x : Pose) : Ports.Line :=
  Base.repin (sumPack x).clip - Cleared.x.r

/-- Common clock voice in all solves. -/
def ticker := launch (play 0 root 0) 0

/-- Shared affine solution. -/
class Deposit where
  base : Pose

variable [Deposit]
open Deposit

/-- Pose with broad savings. Carried to the desk before solving
(so, in particular, redeemable with its dial). -/
class Backing : Prop where
  valid : table.Valid base
  alpha : base.α = 0
  launch : Seal (tag base)
  tiny : Seal base.p change
  velocity : MovingDomain.LineExtensionBound table.L base.v change
  lights : table.Starry base.v
  fee : Fee table.dial base.b change change change
  cheap : Cheap table.dial (sumPack base)
  bill : ∃ w, table.ρ base = table.read 0 0 (ping base, w) + table.stress (payout 0) ∧
    ∀ f, Opens f → f.m 0 = ticker → f.π = tag base →
      Cash table.dial (tips f - posted - w) (radius / 2)

/-!
## Ball for the final stage

The solve ball and candidate operations.

* In dark mode: solve unseeded, also requiring slower early time
  dependence.
* Normal mode: seeded solve. At a fixed candidate the layer solve
  accepts even a much larger seed (of order slack).
* It's important that candidate operations are the **same**
  (except for choice of seed). In dark mode the same operations are
  simply used with tighter candidate and price restrictions.
-/

/-- A candidate in the solve (pose and dial value). -/
abbrev Offer := Candidate Dial

/-- Dial budget: in normal mode too, we can impose the dark-mode schedule here,
for the dial controls slot 1. -/
def purse : AnalyticGauge Dial where
  B x r := (flag true).Ratchet 1 x ∧ ∀ z ∈ (flag true).S, ‖x z‖ ≤ fee * r
  Plot := (flag true).DiscKnurl

/-- The motor account: at its desk, budget centered at the common affine deposit. -/
def fund (dark : Bool) : Account (desk dark) Dial where
  dial := purse
  center := (Deposit.base, 0)
  radius := radius

abbrev ball := fund false

/-- Root frame pair for the rehearsal solver, from corrected root. -/
def fuel (c : Offer) := motor table Room.world c.1.v

/-- Rehearsal solution with seed amount η. -/
def run (c : Offer) (η : 𝓡) := play c.2 (fuel c) η

/-- Request for the warm pieces. Its choir uses the launch read from that solution. -/
def song (c : Offer) (η : 𝓡) : Songs where
  π := tag c.1
  m := launch (run c η)

/-- Rehearsal stress returned to root. -/
def slab (c : Offer) (η : 𝓡) := net c.2 (fuel c) η

/-- Pad stress by zero. This is stress in root labels. -/
def grease (c : Offer) (η : 𝓡) :=
  mute (Room.world.padM (slab c η))

/-- Slide stress to reference labels, on which we bill. -/
def pan (c : Offer) (η : 𝓡) :=
  slide table c.1.v (grease c η)

/-- Warm billing target: increment in earlier-leg extras at this launch. -/
def boxOffice (c : Offer) (η : 𝓡) : Bill :=
  tips (song c η) - posted

/-- Particular seed for the solve itself. -/
def seedAmt (dark : Bool) := if dark then 0 else tau

/-- Seed amounts for which we'll run and price the layers (not necessarily solve for root). -/
structure Allows (dark : Bool) (η : 𝓡) : Prop where
  size : ‖η‖ ≤ ‖slack‖
  dark : dark = true → η = 0

/-- Invoice with specified pin request. -/
def ask (η : 𝓡) (r : Ports.Line) (c : Offer) : Receipt :=
  invoice table c.1.v 0 (pan c η) 0 (r, boxOffice c η)

/-- Target invoice including repinning. -/
def seek (dark : Bool) (c : Offer) :=
  ask (seedAmt dark) (ping c.1) c

/-- Settlement, leaving pin free and possibly requesting extra billing. -/
def Wins (c : Offer) (η : 𝓡) (w : Bill) : Prop :=
  table.ρ c.1 = invoice table c.1.v 0 (pan c η) 0
    (c.1.b.r, boxOffice c η + w)

/-- Quotes and estimates in the ball. Before calling the root solver. -/
class Fair : Prop where
  road (d) : (fund d).Road change
  cheap {c} : ball.Here c → Cheap table.dial (sumPack c.1)
  same {c} : ball.Here c → c.1.p = Deposit.base.p
  alpha {c} : ball.Here c → c.1.α = 0
  fee {c} : ball.Here c → Fee table.dial c.1.b change change change
  token {d c η} : (fund d).Here c → Allows d η → Token d c.2 (fuel c) η
  opens {c η} : ball.Here c → Allows false η → Opens (song c η)
  family {d C η} : (fund d).Plot C → (∀ z, ‖z‖ < 1 → Allows d (η z)) → Disc η →
    Concertian (fun z => (C z).2) (fuel ∘ C) η ∧
    Order (fun z => song (C z) (η z))
  rainbow {c} : ball.Here c → FinalInsertion.Rainbow (fun z => song c (z * slack))

/-!
## K clearing

Solve once in dark mode. Then solve in normal mode, with the nominal
seed, starting from the unseeded solution. Last, produce response
families through this solution.
-/

/-- Fine receipt tolerance between seeds. -/
def dues := exp (-0.99 * p.B 900)

section

/-- Pair of solutions. -/
class Scrip where
  pale : Offer
  gold : Offer

open Scrip

variable [Scrip]

/-- Reception of a linear disturbance with a linear pin override.
Analyticity doesn't require commitment to the repinning rule. -/
structure Purchase (k : Pack) (f : 𝓡 → Offer) : Prop where
  plot : ball.Plot f
  zero : f 0 = gold
  wins : ∀ z, ‖z‖ < 1 → Wins (f z) tau (z • k.bill)
  r : ∀ z, ‖z‖ < 1 → (f z).1.b.r = gold.1.b.r + z • k.r

/-- The market clears: `pale` and `gold` pay, and through `gold` we can
buy response to small linear demands. (It's only `gold` that we'll restore to
a nominal picture; we'll use just the early estimates from `pale`.) -/
class Success [Chosen] : Prop where
  early : (fund true).Here pale
  here : ball.Here gold
  opened : Wins pale 0 0
  closed : Wins gold tau 0
  pinned : (sumPack gold.1).Pinned
  small : ball.budget.B (gold - pale) dues
  choice : gold.2 = Chosen.dial
  bid {k} : Fee table.dial k (table.tier.repin * radius) radius radius →
    ∃ f, Purchase k f

end

/-!
## Station motion with true layers

On closed offers we can read positions, and in fact get the inviscid
picture. We do this at the actual seed (including for families of
closed offers). We also define station positions with an independent
seed — useful for decay estimates, even though the root dynamics needn't
match up with the layers' stress then.
-/

variable [VorticityClearance.Rough] [Handoff]

/-- Station motion, with possibly independent seed. -/
def house (c : Offer) (η : 𝓡) : Pt → AsymptoticVector3 :=
  (score false).lay (run c η) (Gap.root c.1) 17

/-- The K picture. -/
def snap (c : Offer) : Picture :=
  ⟨load (song c tau), house c tau, sumPack c.1⟩

/-- Closed; possibly with extra demands. -/
def Closed (c : Offer) : Prop :=
  ball.Here c ∧ ∃ w, Wins c tau w

/-- A picture, all pieces and angles. Even after
all layers, the exterior field comes from a desk calculation alone. -/
structure Staged (c : Offer) : Prop where
  shows : (snap c).Shows
  exterior (β) : ∀ t ∈ span, ∀ y, ¬ Repinning.Safe t y →
    SupplementaryPaths.aura arena ((snap c).station β) t y =
      SupplementaryPaths.aura VorticityClearance.front Cleared.vanguard t y +
        MovingDomain.glow table.D table.Y c.1.v (t, y)
  «seal» : Seal (snap c).launch.π

/-- After exact payment, realization and exterior; also for plots. -/
class Showtime : Prop where
  pass {c} : Closed c → Staged c
  roll {f} : ball.Plot f → (∀ z, ‖z‖ < 1 → Closed (f z)) →
    Picture.Roll (snap ∘ f)

/-- Nominal picture at the closed gold solution. -/
class Gold [Nominal] [Scrip] : Prop where
  snap_eq : Nominal.picture = snap Scrip.gold

end

section

/-! ## Seed disc bounds -/

variable [Scale] [p : Params]

lemma Allows.lighten {d η} (h : Allows d η) : Allows false η := ⟨h.size, by simp⟩

lemma allows_disc {z : 𝓡} (hz : ‖z‖ < 1) : Allows false (z * slack) :=
  ⟨by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz.le, by simp⟩

lemma allows [HarmonicTransfer.FarApart] (d) : Allows d (seedAmt d) := by
  cases d
  · change Allows false tau
    exact seed_slack ▸ allows_disc seed_disc
  · change Allows true 0
    exact ⟨by simp, fun _ => rfl⟩

end

/-!
## Handoff from the first tour
-/

section
variable [Scale] [p : Params]

/-- Uses the horizontal relabeling from the first tour. -/
class Relayed [BufferedCylinder.Day] [Cadence.Act] [VorticityClearance.Rough] [Handoff] : Prop where
  bias : Handoff.bias = VorticityClearance.Rough.bias

end

theorem handoff : WStep (BufferedCylinder.Day Cadence.Act VorticityClearance.Rough)
    (Handoff : Relayed) := by
  filter_upwards with p
  intros
  let : Handoff := ⟨VorticityClearance.Rough.bias⟩
  exact ⟨inferInstance, ⟨rfl⟩⟩

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes

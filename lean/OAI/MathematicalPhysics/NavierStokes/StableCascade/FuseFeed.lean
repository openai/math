module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Bill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.SlotSessions
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ribbon.Basic
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-!
# Two-take playback contract for minus chamber

* `Charged`: display, exterior, probe fees for one tank.
* `Server` and `Online`: replies for a tuple of literal inputs.
  This interface is realized in Engine + Burn.
* Shows and fees at playback sessions. `Sessions` derives these
  consequences of calling the server on **all** sessions.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Set Analysis.AsymptoticField Packet MemoryGeometry PhysicalCascade
open scoped FastVector

namespace Fuse

/-!
## One charge

Prices in slot units (unit intrinsic clock). The tail/law alternative
has a **fixed** footprint in chamber coordinates, independent of mesh.
Velocity-agreement goes beyond this footprint, for probes and aperture
use. Closed interval fees on each take (e.g., regularity) are thus
paid *both* before and after the edit. Other receipts (including
through-velocity) use half-open intervals.
-/

structure Tank where
  /-- Whole-space vorticity contribution. -/
  q : ℝ → Ribbon.Wind
  /-- Time derivative. -/
  q' : ℝ → Ribbon.Wind
  /-- Velocity used internally by the chamber. -/
  v : ℝ → Ribbon.Wind

def Tank.piece (g : Tank) : Ribbon.Piece where
  pose _ := .refl
  L := 1
  g := g.q
  g' := g.q'

variable [Scale] [Params]

abbrev tiny (i : ℕ) := chilly 0.0101 i
abbrev region (i : ℕ) := 5 * (Root.system i).ρ
abbrev reach (i : ℕ) := 6 * rc i
abbrev price (i : ℕ) := high 947.8 i

structure Charged [Overture] (i : ℕ) (a b : ℝ) (bell proxy : ℝ → Ribbon.Wind)
    (guards : Ribbon.Wind → Ribbon.Wind → Prop) (g : Tank) : Prop where
  billed : ∀ t ∈ Icc a b, Billed i (g.q t)
  good : g.piece.Good a b (price i)
  tail : ∀ t ∈ Ico a b, ∀ z, region i ≤ ‖z‖ → g.piece.Tail (tiny i) t z
  law : ∀ t ∈ Ico a b, ∀ z, ‖z‖ < region i → g.piece.Law (viscosity i) t z (g.v t)
  velocity : ∀ t ∈ Ico a b, ∀ z, ‖z‖ ≤ reach i →
    JetBoundAt 1 1 1 (g.v t - ((Overture.minus i).H t + bell t + biotSavart 0 (g.q t))) z (tiny i)
  well : Well.Filled i a b (fun _ => viscosity i) g.v guards
  peep : ∀ t ∈ Ico a b, ∀ x, ‖x‖ ∈ Icc (acr 1169 i) (2 * rc i) →
    ‖biotSavart 0 (g.q t) x - proxy t x‖ ≤ chilly 0.01 i
  fresh : ∀ t ∈ Ico a b, JetBoundOn 1 1 1 (biotSavart 0 (g.q t)) univ (big 298 i)⁻¹
  lip : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, ∀ x,
    ‖proxy s x - proxy t x‖ ≤ price i * |s - t|

/-!
## Raw request server

Separate model comparison from actual execution guarantees: the
latter make no mention of the activation witness. Past-determination
even between two requests not activated (and in particular across
different anchors).
-/

section

open RegularStages CapsuleExposure CascadeTransport Helm.Cargo

variable [Width]

/-- Raw request plus all potential edits. -/
structure Request (i : ℕ) where
  b : Bell.raw i
  x : (SideQ .accept).raw i
  add : Mark → Flow

/-- Physical response (two chamber bills plus through wires). -/
structure Reply (i : ℕ) where
  tank : Take → Tank
  proxy : Fax.raw i
  y : Outbox i

class Server where
  reply : ∀ {i}, Request i → Reply i

export Server (reply)

variable {i : ℕ}

abbrev Reply.A (p : Reply i) := p.tank .pre
abbrev Reply.B (p : Reply i) := p.tank .post

def Reply.data (p : Reply i) : ControllerOperation.Minus.Out.raw i :=
  (p.proxy, depart i p.y)

/-- Extra accuracy for anchors. -/
abbrev salt (i : ℕ) :=
  Real.exp (-((Root.system i).M ^ (0.45 : ℝ)))

variable [Markers] [Roster] [Rental] [MemoryGeometry.Fleet] [Halves]

structure Anchor (i : ℕ) where
  y : Outbox i
  J : ℝ → LocalizedVorticity.VF
  K : ℝ → LocalizedVorticity.VF

def Anchor.data (a : Anchor i) : ControllerOperation.Minus.Out.raw i :=
  result (Halves.pair i) a.y a.J a.K

/-- Activation: request and anchor eligible. The anchor seats
the comparison packets, not a choice of chamber display. -/
structure Request.Lit (r : Request i) (a : Anchor i) : Prop where
  admit : ∀ b, AdmitsEdit i b (r.add b)
  active : Active (Studio.current i) (Halves.pair i) (weather r.b)
    (showWire ((arrive i).symm r.x)) (showWire a.y) a.J a.K

/-- Causality of charges (through both endpoints on each take)
and departing packets (right endpoint). -/
def Prefix (r s : Request i) (p q : Reply i) : Prop :=
  ∀ {k : Take} {t}, t ∈ k.minus → r.x = s.x → EqOn r.b s.b (Iio t) →
    (k = .post → r.add = s.add) →
    (p.tank k).q t = (q.tank k).q t ∧ (k = .post → t = 0.055 → p.y = q.y)

variable [Overture]

/-- Unconditional fees whenever lit. Open-slot identity and
through-charge seams on the vorticity side; higher exit regularity
in sufficiently mild input weather. -/
structure Bill (r : Request i) (p : Reply i) : Prop where
  pre : Charged i 0.02 0.027 (fun t => r.b t)
    (fun t => p.proxy t) (Well.beforeDonation i) p.A
  post : Charged i 0.027 0.055 (fun t => r.b t)
    (fun t => p.proxy t) (Well.afterDonation i) p.B
  clipped : ∀ t ∉ Ico (0.02 : ℝ) 0.055, p.proxy t = 0
  jump : ∀ z, ‖p.B.q 0.027 z - p.A.q 0.027 z - ∑ m ∈ donors i, r.add m z‖ ≤ receiptErr i
  marker {b} : b ∈ donors i → HolderJetOn m 0.5 1 (p.A.q 0.027) b.band (high 948 i)
  begin : p.A.q 0.02 = accepted i r.x
  exit : ∀ z, ‖sent i (depart i p.y).1 (depart i p.y).2 z - p.B.q 0.055 z‖ ≤ receiptErr i

  hot : ‖r.b.order 1000011‖ ≤ 1 → ∀ j, bcNorm (m + 11) (p.y j) ≤ high 930 i

variable [Server]

set_option synthInstance.maxSize 1000 in
open scoped Arrow.RawVS in
structure Ready (i : ℕ) : Prop where
  lit {r : Request i} {a} : r.Lit a →
    Bill r (reply r) ∧ ‖(reply r).data - a.data‖ ≤ salt i
  past {r s : Request i} : Prefix r s (reply r) (reply s)

class Online : Prop where
  good : Ev i, Ready i

end

end Fuse

/-! ## Session outputs -/

namespace Mesh.Departure

variable [Scale] [Params] [Width] [SlotSession] [Command] [Departure]

open CascadeTransport

/-- Outgoing side cargo has higher-order through-fee on blanks. -/
class Stoked : Prop where
  high : Ev i, ∀ s : Session i, Blank s →
    ∀ j, bcNorm (m + 11) ((Boarding.ship .late .send i).symm (side s) j) ≤ high 930 i

end Mesh.Departure

namespace Fuse

open Mesh

section

variable [SlotSession]

class Tanks where
  matchTake : ∀ {i}, Session i → Take → Tank

export Tanks (matchTake)

variable [Tanks]

/-- Tank display is the actual playback film. -/
class Shown [MinusFeed] : Prop where
  apply {i} (s : Session i) (k : Take) : minusQ s k = (matchTake s k).q

variable [Scale] [Params] [Calendar] [Width] [ClimateLine] [Departure] [Overture] [Markers]

abbrev Licensed (i : ℕ) (s : Session i) (k : Take) :=
  Charged i k.minusStart k.minusStop (fun t => (ClimateLine.fog s).1 t)
    (fun t => Departure.proxy s t) ((Ink.minus k).guards i) (matchTake s k)

/-- Tanks licensed on all sessions eventually. Consequently after
sweep data are made available we get the trial playback receipts. -/
class ShowFee [MinusFeed] [Arrival] [Command] [Roster] : Prop where
  fee : Ev i, ∀ s k, Licensed i s k
  clear [Swept] : MinusFeed.Clear

end

theorem clearStep : WStep (ShowFee Swept) (: MinusFeed.Clear) := by
  filter_upwards with p
  intros
  exact ShowFee.clear

end Fuse
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes

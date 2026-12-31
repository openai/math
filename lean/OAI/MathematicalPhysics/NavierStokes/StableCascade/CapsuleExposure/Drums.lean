module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Grimoire
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Recipe

/-! # Recipe receipts at actual arrivals (Paper IV §GM)

`Authority`: bridge the firmware recipes to the SDK, using `Grimoire` and
defining here the raw rhythm in terms of the operations in `Slate`.

Actualization clients: you get calls on the pinned solvers, with charges,
on the actual representatives, as well as the representative law
for outputs. You don't have to follow the arrow sequence in `Bake`
or do any erasure.

* Minus: start as in `ControllerOperation.Minus.Bake`, get candidates (anchor wires and
  total report) and the feed amplitudes making their formulas literal,
  along with `Drums.Explosion` (call credentials).
* Main: use `Fired` and representatives, get `Drums.Spark` and the
  inputs to invoke the writer (use its own receipt for that last cut).
* Pencils: complex perturbations, in both weather and cargo.
  Also used in deployment, for the variation via wind pencil.
  Both chambers, for slot secants (Paper V).

Steps don't have to know the actual writing Arrow or palette: they
can apply to `Fired` for *any* palette (we don't need to use
the last call).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField
open ResponseSwitch (Phase)
open scoped FastCol

/-! ## The actual rhythm

On actual arrivals $x$, there is no supplied proxy or pilot rate.
This defines the raw performance up through ignition. On Main
this also produces the signals for writing at the handoff.

Use `Drums.Commence` and its specializations to ask that the
calls for this performance are all authorized at literal inputs.
These are credentials to invoke the solvers including their SDK
shadow guarantees; they don't do e.g. the tear estimates to join
those guarantees. -/

namespace Drums

open MemoryGeometry Packet
open scoped FastVector

section Raw
open Slate Cabin LocalizedVorticity.SDK Concert

variable {d : Dim} (T : Studio d) (D : Cabinet d) (p : Phase) (e : LocalizedVorticity.Env)

abbrev Load (d : Dim) (p : Phase) := d.Port p → LocalizedVorticity.VF

section
variable (x : Load d p)

/-- First emission (before clipping as a proxy). -/
def first : Tape :=
  greet T D p e T.x.τ (fun j => x (.inl j))

def ping : Tape :=
  Feedback.emit (T.caps p) (Slate.score D p) (first T D p e x)

/-- All incoming measurements. -/
def hear (i : d.Cargo p) :=
  survey T D p e (ping T D p e x) i (x (.inr i))

/-- Restoration inputs. -/
abbrev command (i : d.Command p) :=
  hear T D p e x (Dim.key i)

/-- Play ignition. -/
def strike :=
  report T D p e none (command T D p e x)

abbrev second : Tape :=
  (strike T D p e x).J

abbrev feeds : (d.Exit p → ℂ) → Prop :=
  Forge.Feeds (T.forgeBudget p) (strike T D p e x).data (hear T D p e x)

abbrev FirstFax :=
  Feedback.send (T.caps p) (Slate.score D p) (first T D p e x)

abbrev SecondFax :=
  Feedback.send (T.caps p) (D.forge p).score (second T D p e x)

/-- Common charges for entry-ignition recovery. -/
structure Commence : Prop where
  suit : Suit T p e
  jets i : LocalizedVorticity.Jets Hangar.order T.x.V (x i)
  ping : (T.caps p).Proxy univ (ping T D p e x)
  ready : Forge.Ready (command T D p e x)
  note i : ‖hear T D p e x (Dim.wire i)‖ ≤ (T.caps p).high

end

section Minus
variable (x : Load d .late) (η : Sign d → ℂ) (v : d.Corn → ℂ)

local notation "c" => T.caps Phase.late

/-- Minus: send pigment amplitudes η. -/
abbrev glow :=
  unveil T D e T.x.τ η

def shine :=
  Feedback.emit c D.cape.score (glow T D e η).J

/-- Departing packets. -/
abbrev covered :=
  Cape.cover (glow T D e η) (pilot T D e (shine T D e η)) v

/-- Total emission, proxy format. -/
abbrev total :=
  FirstFax T D .late e x + SecondFax T D .late e x +
    Feedback.send c D.cape.score (glow T D e η).J

/-- In Minus we ask also for the amplitudes, which complete
the performance through exposure. -/
structure Explosion : Prop extends Commence T D .late e x where
  stocked : T.slip.Stocked c (fun j => x (.inl j))
  packet i : LocalizedVorticity.IsPacket (LocalizedVorticity.Bridge.entry (c).N) (x i)
  sup i : LocalizedVorticity.SupLe (x i) ((c).u 100)
  feeds : feeds T D .late e x (Sum.elim η v)
  window i : ‖η i‖ ≤ Cape.window T
  cap i : ‖v i‖ ≤ capacity c
  bound i : ‖v i‖ ≤ T.x.V
  shine : (c).Proxy univ (shine T D e η)

end Minus

section Main
variable (x : Load d .early)

/-- Restored inscription signal, to send to writing. -/
def wand (i : d.Wand) : ℂ :=
  (strike T D .early e x).data.copy i

/-- Analog cue signal, to send to writing. -/
def cue (i : d.Z) : ℂ :=
  let g := (strike T D .early e x).data
  let a j := Forge.hearing g (hear T D .early e x) ⟨.analog, j⟩
  (T.forgeBudget .early).launch * (∑ j, g.bill.lit (.matrix i j) * a j) + 2 * g.bill.lit (.bias i)

/-- The feed equations hold identically. -/
lemma feeds_writing :
    feeds T D .early e x (Sum.elim (wand T D e x) (cue T D e x)) :=
  ⟨fun j => Forge.hearing (strike T D .early e x).data (hear T D .early e x) ⟨.analog, j⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

structure Spark : Prop extends Commence T D .early e x where
  has : (Arch.inlet T).Has x
  sup i : LocalizedVorticity.SupLe (x i) (capacity (T.caps .early))
  busy : ‖busylevel T D e (fun j => x (.inl j))‖ ≤ 3

structure Clean : Prop where
  wand i : (wand T D e x i).im = 0
  cue i : (cue T D e x i).im = 0

/-- Eligibility extends through ignition on perturbation pencils,
with inscription and cue held close enough for writing; test the writing
inputs. -/
structure Pencil (g : ℂ → LocalizedVorticity.Env) (y : ℂ → Load d .early) : Prop where
  spark : ∀ z ∈ disk, Spark T D (g z) (y z)
  wand i : ∀ z ∈ disk,
    ‖wand T D (g z) (y z) i - wand T D e x i‖ ≤ T.x.V⁻¹
  cue i : ∀ z ∈ disk,
    ‖cue T D (g z) (y z) i - cue T D e x i‖ ≤ T.x.V⁻¹
  inscription i : Test .hol (fun z => Drums.wand T D (g z) (y z) i)
  cues i : Test .hol (fun z => Drums.cue T D (g z) (y z) i)

end Main

end Raw

/-! ## Representative law and perturbation license -/
open RegularStages VorticityPreparation.LocalizedVorticity.SDK
open scoped Arrow.RawVS

variable [Scale] [Params] [Width] [Rental] [Roster] [Fleet] [Grimoire] {i : ℕ}

open Studio (current)
open Grimoire (desk)

section
variable [Fuse.Halves] (i)

local notation "c" => Rental.caps ResponseSwitch.Phase.late i
local notation "T" => current i
local notation "D" => Grimoire.desk i
local notation "S" => Fuse.Halves.pair i

/-- Perform the two halves with full recovery license,
including on complex arrivals and weather. Used also for
perturbative calls in Paper V. -/
structure Setlist : Prop where
  play {e x η v} : Explosion T D e x η v →
    ∃ J K, Fuse.Active T S e x (covered T D e η v) J K ∧
      Feedback.send c (S).pre J + Feedback.send c (S).post K = total T D e x η

class Repertory : Prop where
  good : Ev i, Setlist i

end

/-- Pencil radii for both chambers. -/
abbrev wick (i : ℕ) := ((Root.system i).high 941)⁻¹
abbrev nib (i : ℕ) := ((Root.system i).high 929.5)⁻¹

/-- Perturbation license, Minus. -/
def Sparks (b : Bell.raw i) (x : Fuse.Inbox i) : Prop :=
  ∀ u (v : Fuse.Inbox i), ‖u‖ ≤ wick i → ‖v‖ ≤ wick i → ∀ z ∈ disk,
  ∃ η v', Explosion (current i) (Grimoire.desk i)
    (Hangar.minusLine (Rental.caps .late i) b u z)
    (Fuse.showWire x + z • Fuse.showWire v) η v'

structure Lit (b : Bell.raw i) (x : Fuse.Inbox i)
    (f : Fax.raw i) (y : Fuse.Outbox i) : Prop where
  license : Sparks b x
  actual :
    let e := Fuse.weather b
    ∃ η v,
      Explosion (current i) (desk i) e (Fuse.showWire x) η v ∧
      f = total (current i) (desk i) e (Fuse.showWire x) η ∧
      Fuse.showWire y = covered (current i) (desk i) e η v

section Main

local notation "c" => Rental.caps Phase.early i
local notation "T" => current i
local notation "D" => desk i

abbrev Pack (i : ℕ) := (CascadeTransport.Direct .pass).raw i

def route (g : Pack i) :=
  Fuse.showWire ((CascadeTransport.Boarding.ship .early .pass i).symm g)

abbrev air (a : Sky.raw i) := Hangar.main c a

variable (a : Sky.raw i) (g : Pack i)

abbrev inscribe := fun j => (wand T D (air a) (route g) j).re
abbrev setCue := fun j => (cue T D (air a) (route g) j).re

/-- Main: through ignition at actual arrivals. -/
structure Heard : Prop extends Spark T D (air a) (route g), Clean T D (air a) (route g) where
  fee : Hangar.MainFee c Slate.fuse (T).x.Eo 1 a
  pencil : ∀ u v, ‖u‖ ≤ nib i → ‖v‖ ≤ nib i →
    Pencil T D (air a) (route g) (Hangar.mainLine c a u)
      (fun z => route g + z • route v)

end Main

/-- Main: the actual-ignition calls yield representatives of
what the firmware hands off. -/
structure Rhythm [Activation.Screens] (a : ∀ i, Sky.raw i) (g : ∀ i, Pack i)
    (w : ControllerOperation.Main.Course) : Prop where
  heard : Ev i, Heard (a i) (g i)
  first : Represents (fun i => FirstFax (current i) (desk i) .early (air (a i)) (route (g i))) w.first
  second : Represents (fun i => SecondFax (current i)
    (desk i) .early (air (a i)) (route (g i))) w.cast
  wand : Represents (fun i => inscribe (a i) (g i)) w.wand
  cue : Represents (fun i => setCue (a i) (g i)) w.z

class Authority [Gates] : Prop where
  minus {s a o} {b : ∀ i, Bell.raw i} {x : ∀ i, Fuse.Inbox i} :
    ControllerOperation.Minus.Bake s a o → Represents (fun i => Fuse.inlet (b i) (x i)) a →
    ∃ (f : ∀ i, Fax.raw i) (y : ∀ i, Fuse.Outbox i),
      Represents (fun i => (f i, Fuse.depart i (y i))) o ∧
      Ev i, Lit (b i) (x i) (f i) (y i)
  main [Activation.Screens] [WakeConstruction.Palette]
    {s j w} {a : ∀ i, Sky.raw i} {g : ∀ i, Pack i} :
    ControllerOperation.Main.Fired s j w → Represents a j.1 → Represents g j.2 → Rhythm a g w

end Drums
end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes

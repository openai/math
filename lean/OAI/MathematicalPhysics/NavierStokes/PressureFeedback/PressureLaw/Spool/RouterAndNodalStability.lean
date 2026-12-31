module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ContractForSmoothChannelStability
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Recipes


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Spool

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale] [Params]

/-! ## Fixed design setup -/

/-- Fix all design data for a smooth game. -/
class Loom where
  v : Venue
  g : Vie
  day : Day v g
  n : ℕ
  [pos : NeZero n]
  r : Room
  a : Game n
  game : a.OK v g r

attribute [instance] Loom.pos

/-- One vector field at each decision. -/
abbrev Memory := Node → AsymptoticVector3 → AsymptoticVector3

/-! ## Decision times -/

theorem time_varies : Varies time :=
  Varies.encode.comp (g := PressureLaw.center) (s := univ)
    (by unfold center; fun_prop) (fun _ => trivial)

private theorem le_top {z} (hz : z ∈ cInt) : z ≤ count.last ↔ hand 20 ≤ center z := by
  change z ≤ cfloor nodeDepth + 1 - 1 ↔ _
  rw [add_sub_cancel_right, le_cfloor hz, le_center]

theorem hand_le_time (i : Node) : hand 20 ≤ time i :=
  (le_top (Index.mem i).1).mp (Index.mem i).2.2

theorem time_decision (i) : Decision (time i) :=
  ⟨hand_le_time i, _, (Index.mem i).1, (Index.mem i).2.1, rfl⟩

theorem decision_iff (t) : Decision t ↔ t ∈ range time := by
  constructor
  · rintro ⟨h, z, hz, h0, rfl⟩
    exact ⟨⟨z, hz, h0, (le_top hz).mpr h⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact time_decision i

theorem time_span (i) : time i ∈ span :=
  ⟨(hand_mono (by norm_num)).trans (hand_le_time i),
    sub_le_self _ (mul_nonneg mesh_pos.le (add_nonneg (Index.mem i).2.1 phase_pos.le))⟩

theorem time_wide (i) : time i ∈ wide := span_wide (time_span i)

theorem norm_size_node [HarmonicTransfer.FarApart] : ‖Index.size Node‖ ≤ cost 611 := by
  have h := (le_center _).mp ((le_top count.last_mem.1).mp le_rfl)
  have ht := norm_mono count.last_mem.2.1 h
  have hw : ‖hand 20‖ ≤ 1 :=
    wide_small (hand_wide (by norm_num) (by rw [norm_ofNat_col]))
  unfold nodeDepth at ht
  change ‖count.n‖ ≤ _
  rw [← sub_add_cancel count.n 1]
  change ‖count.last + 1‖ ≤ _
  trop [ht, hw, HarmonicTransfer.Slot.norm_last]

/-! ## Basic API in a fixed Loom -/

namespace Loom
variable [Loom]

abbrev b := v.b
abbrev Ω := b.Ω

abbrev pic (i : Node) := g.shot (time i)

theorem venue : v.OK := day.venue
theorem board : b.OK := venue.board
theorem vie : g.OK b := day.vie
theorem room : r.OK v g := game.room
theorem openΩ : OpenRep Ω := board.openΩ

theorem op : IsOpen Ω := openΩ.isOpen

theorem start_mem : start ∈ b.U := venue.wide start_wide
theorem finish_mem : finish ∈ b.U := venue.wide finish_wide
theorem time_mem (i) : time i ∈ b.U := venue.wide (time_wide i)
theorem sub : b.slab span ⊆ b.dom := prod_mono (span_wide.trans venue.wide) Subset.rfl

/-! ### Support nesting -/

theorem QΩ : v.Q ⊆ Ω := venue.cover.trans venue.workspace
theorem RΩ : v.R ⊆ Ω := venue.core.trans QΩ
theorem inkR : r.ink ⊆ v.R := room.ink.trans room.work.subset
theorem penR : r.pen ⊆ v.R := room.pen.subset.trans inkR
theorem baseR : r.base ⊆ v.R := room.base.subset.trans penR
theorem baseInk : r.base ⊆ r.ink := room.base.subset.trans room.pen.subset

theorem shelfQ : r.shelf ⊆ v.Q :=
  room.shelf.subset.trans room.stash.subset
theorem deskQ : r.desk ⊆ v.Q := room.desk.trans shelfQ

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

theorem source {f : AsymptoticVector3 → E} (hf : RegularOn f Ω) (hs : Inside Ω v.R f) : Source Ω f :=
  ⟨hf, v.R, venue.inner, RΩ, hs⟩

theorem payload {f : FieldOn E} (hf : RegularOn f b.dom) (hs : b.Holds v.R f) :
    b.Payload f :=
  ⟨hf, v.R, venue.inner, RΩ, hs⟩

end Loom

/-! ## The latch

Nodes numbered backwards from the end. Memory at a node is a compact
vector field. Use the very simple translation projection
  π(t) := lift(t) ∘ impulse.
Force memory minus its π component after each decision; after
the next decision, force also the negative of carried memory, again
removing its (then-current) π component.

Set memory itself from the desired cloak, a projected displacement
term, and the **retained** π component of carried memory (held over the
sampling window by a time profile). Compute displacement and hold
by temporal sampling. As a result, when considering the net kick at a
node we can ignore the π removal in both terms, up to errors in setting
memory. The retained component is spatially a moment, which matters
for spatial realization later.
-/

open Loom

/-- Design of sampling, kick and hold profiles, and of memory transports. -/
structure Latch where
  next : Node → Node
  listen : Node → 𝓡 → 𝓡
  kick : Node → 𝓡 → 𝓡
  hold : Node → 𝓡 → 𝓡
  carry : Node → AsymptoticVector3 → AsymptoticMatrix3

namespace Latch
variable [Loom]

structure OK (l : Latch) : Prop where
  next : Change l.next

  ear : Bill (clock v) l.listen (cost 641)
  boot : Bill (clock v) l.kick (cost 641)
  pause : Bill (clock v) l.hold (cost 641)
  movement : Bill (spaceOld v) l.carry (cost 548)
  early : ∀ i, ∀ t ∈ wide, l.listen i t ≠ 0 → t < time i - gap 642
  late : ∀ i, ∀ t ∈ wide, l.kick i t ≠ 0 → time i + gap 642 < t
  late_hold : ∀ i, ∀ t ∈ wide, l.hold i t ≠ 0 → time i + gap 642 < t
  next_time : ∀ i, time i ≤ time (l.next i)

variable (l : Latch)

/-- Translation projection. -/
def project (t : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  a.P (t, x) *ᵥ (g.shot t).vol Ω f

def transport (i : Node) (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  l.carry i x *ᵥ f x

/-- Kick with the translation projection removed. -/
def now (i : Node) (f : AsymptoticVector3 → AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  l.kick i p.1 • (f p.2 - project (time i) f p.2)

/-- Delivery force atom. -/
def toss (i : Node) (f : AsymptoticVector3 → AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  l.now i f p - l.now (l.next i) (l.transport i f) p

/-- The translation to be retained for the next node. Not delivered as force! -/
def retain (i : Node) (f : AsymptoticVector3 → AsymptoticVector3) (p : Event) : AsymptoticVector3 :=
  l.hold i p.1 • project (time (l.next i)) (l.transport i f) p.2

def kicks (m : Memory) (p : Event) : AsymptoticVector3 :=
  total fun i => l.toss i (m i) p

def held (m : Memory) (p : Event) : AsymptoticVector3 :=
  total fun i => l.retain i (m i) p

def sample (i : Node) (f : FieldOn AsymptoticVector3) : AsymptoticVector3 → AsymptoticVector3 :=
  interval start finish fun p => l.listen i p.1 • f p

/-- Observation used to subtract the displacement term. -/
def see (i : Node) (y : FieldOn AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  g.B (time i, x) *ᵥ l.sample i y x

variable (c : Contest (Pin n)) (s : Team)

/-- Recording target, given response and aggregate hold. -/
def record (y h : FieldOn AsymptoticVector3) (i : Node) : AsymptoticVector3 → AsymptoticVector3 :=
  let f := l.see i y
  aim v g a c s i - (f - project (time i) f) + l.sample i h

/-- The unreduced state z and displacement y, with memory m. -/
structure Run (m : Memory) (z y : FieldOn AsymptoticVector3) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  store : Store Ω m
  inside : ∀ i, Inside Ω v.R (m i)
  state : RegularOn z b.dom
  support : b.Holds v.R z
  displacement : RegularOn y b.dom
  initial : ∀ x ∈ Ω, z (start, x) = 0 ∧ y (start, x) = 0

  kinematics : ∀ p ∈ b.slab span,
    dot y p = g.Av p *ᵥ y p + g.vo Ω s.Q z p
  momentum : ∃ err, Tab ((plain 4).box b) err e ∧ b.Holds v.R err ∧
    ∀ p ∈ b.slab span,
      dot z p + g.Av p *ᵥ z p =
      g.B p *ᵥ g.vo Ω s.Q z p + l.kicks m p + err p
  memory : ∀ i, Tab ((plain 4).spatial Ω)
    (m i - l.record c s y (l.held m) i) e

/-- Bulk conclusion and accurate score. -/
structure Bounds (m : Memory) (z y : FieldOn AsymptoticVector3) (e : ℝ) : Prop where
  memory : ∀ i, Tab ((plain 4).spatial Ω) (m i) (cost 666 * (c.size ⊔ e))
  state : Tab ((plain 4).box b) z (cost 666 * (c.size ⊔ e))
  displacement : Tab ((plain 4).box b) y (cost 666 * (c.size ⊔ e))
  score : c.Win v s z (cost 666 * e)

end Latch

/-- The stable latch exists. -/
class Latches : Prop where
  stability : ∀ [Loom],
    ∃ l : Latch, l.OK ∧
      ∀ c s d, Trial v g a c s d →
      ∀ m z y e, l.Run c s m z y e → Latch.Bounds c s m z y e

/-! ## Varying scalar wires and paths -/

open Scatter

section

/-- Inactive padding. -/
def dummy : Wire where
  src := hub
  dst := hub
  degree := 2
  axis := 0
  pre := 0
  post := 0

abbrev Pathway := Way (AsymptoticVector3 → Duo)

def wire (w : Pathway) (k : ℕ) : Wire := w[k]?.getD dummy

variable {ι : Type} [Index ι]

/-- A varying wire. -/
structure Thread (b : Box AsymptoticVector3)
    (Q : Set AsymptoticVector3) (B : ℝ) (f : ι → Wire) : Prop where
  src : Select (fun i => (f i).src)
  dst : Select (fun i => (f i).dst)
  axis : Varies (fun i => (f i).axis)
  degree : Select (fun i => (f i).degree)
  pre : Cheap b Q B (fun i => (f i).pre)
  post : Cheap b Q B (fun i => (f i).post)

/-- A varying way from p to q. Length in [1,4]. -/
structure Strand (b : Box AsymptoticVector3) (Q : Set AsymptoticVector3) (B : ℝ)
    (p q : ι → Terminal) (w : ι → Pathway) : Prop where
  ok : ∀ i, (w i).OK (fun _ => True) (p i) (q i)
  length : ∀ i, (w i).length ∈ Icc 1 4
  varies : Select (fun i => (w i).length)
  fees : ∀ k, Thread b Q B (fun i => wire (w i) k)

end

/-! ## Fabric

A rack runs a bank of paths at each node, operating on one input
field from the hub. A path can finish at

* any station and level 5, contributing to a reduced stress program
  on that station; or
* the hub, contributing to a "spool" thread: a triple of vector
  fields over time.

The positive rack operates on the memory value. Its stress delivers
actuation; its spool contribution can help update later memories.
The negative rack operates on memory *tests*. Its stress pairs with
the response gradient, its thread (plus a direct coupling) with
the positive spool; the sum gives the desired pairing with memory
(up to external signal).
-/

section

abbrev Spindle := Fin 3 → AsymptoticVector3
abbrev Reed := Fin 3 → AsymptoticMatrix3

namespace Loom.QuickWeave

fast_space 𝓡 Spindle
fast_space 𝓡 Reed

end Loom.QuickWeave

open scoped Loom.QuickWeave

def plait (z z' : Spindle) : 𝓡 := ∑ k, z k ⬝ᵥ z' k
def weave (r : Reed) (x : AsymptoticVector3) : Spindle := fun k => r k *ᵥ x

/-- One path with its input mask and output profiles. -/
structure Shuttle where
  source : AsymptoticVector3 → AsymptoticVector3
  path : Pathway
  tip : Terminal
  profile : FieldOn Duo
  thread : FieldOn Spindle

abbrev fabricPrice := cost 670
abbrev fabSpec := design fabricPrice graphPace

variable [Loom]

abbrev fabBox := Box.jet Ω (ball fabricPrice)

def Early (i : Node) (t : 𝓡) : Prop := t < time i - gap 686
def Late (i : Node) (t : 𝓡) : Prop := time i + gap 686 < t

variable {ι κ : Type} [Index ι] [Index κ]

abbrev Rack (ι : Type) := Node × ι → Shuttle

/-- Requirements on a rack, including regular variation of all data over
the product of nodes and paths; sources supported in K; profiles timed by When. -/
structure Rack.OK (r : Rack ι) (K : Set AsymptoticVector3)
    (When : Node → 𝓡 → Prop) : Prop where
  size : ‖Index.size ι‖ ≤ fabricPrice
  tip : Select (fun i => (r i).tip)
  path : Strand fabBox v.Q fabricPrice (fun _ => hub) (fun i => (r i).tip) (fun i => (r i).path)

  source : Bill fabBox (fun i => (r i).source) fabricPrice
  profile : Bill (fabSpec.box b) (fun i => (r i).profile) fabricPrice
  thread : Bill (fabSpec.box b) (fun i => (r i).thread) fabricPrice
  start : ∀ i, Inside Ω K (r i).source
  support : ∀ i, b.Holds v.R (r i).profile
  belt : ∀ i, b.Holds v.Q (r i).thread

  mode : ∀ i, ((r i).tip = hub ∧ (r i).profile = 0) ∨
    ((r i).tip.level = 5 ∧ (r i).thread = 0)
  guard : ∀ i, ∀ p ∈ b.slab wide, (r i).profile p ≠ 0 → When i.1 p.1
  clock : ∀ i, ∀ p ∈ b.slab wide, (r i).thread p ≠ 0 → When i.1 p.1

/-- A positive and a negative rack plus a node-wise spool coupling profile. -/
structure Fabric (ι κ : Type) where
  play : Rack ι
  hear : Rack κ
  localRead : Node → FieldOn Reed

structure Fabric.OK (F : Fabric ι κ) : Prop where
  play : F.play.OK v.R Late
  hear : F.hear.OK r.pen Early
  read : Bill (fabSpec.box b) F.localRead fabricPrice
  support : ∀ i, b.Holds r.pen (F.localRead i)
  clock : ∀ i, ∀ p ∈ b.slab wide, F.localRead i p ≠ 0 → Early i p.1

/-! ## Operation -/

/-- Ideal path execution (no gate errors). -/
def Shuttle.emit (s : Shuttle) (i : Node)
    (f : AsymptoticVector3 → AsymptoticVector3) : AsymptoticVector3 → 𝓡 :=
  s.path.run (g.shot (time i)) Ω (fun x => s.source x ⬝ᵥ f x)

def Shuttle.command (s : Shuttle) (t : 𝓡) : FieldOn AsymptoticMatrix3 :=
  g.L.cmd t (fun _ => fixed s.tip.station) s.profile

namespace Rack
variable (r : Rack ι)

def stress (t : 𝓡) (i : Node) (f : AsymptoticVector3 → AsymptoticVector3)
    (p : Event) : AsymptoticMatrix3 :=
  total fun j => (r (i, j)).emit i f p.2 • (r (i, j)).command t p

def thread (i : Node) (f : AsymptoticVector3 → AsymptoticVector3) (p : Event) : Spindle :=
  total fun j => (r (i, j)).emit i f p.2 • (r (i, j)).thread p

end Rack

/-- Contribution to memory from external signal. -/
def beta (c : Contest (Pin n)) (i : Node) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ∑ j : Fin n, c.signal (i, j) • a.cloak (i, j) x

namespace Fabric
variable (F : Fabric ι κ)

/-- Emitted positive stress. -/
def stress (m : Memory) (p : Event) : AsymptoticMatrix3 :=
  total fun i => F.play.stress start i (m i) p

/-- Emitted positive spool. -/
def spool (m : Memory) (p : Event) : Spindle :=
  total fun i => F.play.thread i (m i) p

/-- Negative rack on a memory test. -/
def spindle (i : Node) (f : AsymptoticVector3 → AsymptoticVector3) (p : Event) : Spindle :=
  F.hear.thread i f p + weave (F.localRead i p) (f p.2)

/-- Pair negative rack with response gradient and positive spool. -/
def charge (i : Node) (f : AsymptoticVector3 → AsymptoticVector3)
    (y : FieldOn AsymptoticVector3) (z : FieldOn Spindle) : 𝓡 :=
  (g.shot (time i)).vol Ω <| interval start finish fun p =>
    g.watch (F.hear.stress finish i f) y p + plait (F.spindle i f p) (z p)

variable (c : Contest (Pin n)) (s : Team)

/-- Behavior of a fabric with faults at base price e, in terms of memory
and reduced state only.

* Momentum equation using ideal play stress.
* Recall pairing: even replacing ideal play spool by any nearby field,
  there is a small error in memory such that the charge gives the
  pairing with memory (less signal and error) for all tests.
* Conditional bound on ideal spool. -/
structure Candidate (m : Memory) (z₀ : FieldOn AsymptoticVector3) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  store : Store Ω m
  inside : ∀ i, Inside Ω r.pen (m i)
  state : RegularOn z₀ b.dom
  support : b.Holds v.R z₀
  initial : ∀ x ∈ Ω, z₀ (start, x) = 0

  momentum : ∃ err, Tab ((plain 4).box b) err (cost 674.3 * e) ∧ b.Holds v.R err ∧
    ∀ p ∈ b.slab span,
      dot z₀ p + g.Av p *ᵥ z₀ p = g.force (g.vo Ω s.Q z₀) (F.stress m) p + err p
  recall : ∀ z, Tab ((plain 4).box b) (z - F.spool m) (cost 674.4 * e) →
    ∀ i, ∃ d, Tab ((plain 4).spatial Ω) d (cost 674.5 * e) ∧ Inside Ω r.pen d ∧
      ∀ f, RegularOn f Ω →
        (g.shot (time i)).pairs Ω f (m i - beta c i - d) =
          F.charge i f (g.response Ω start s.Q z₀) z
  spool : (∀ i, Tab ((plain 4).spatial Ω) (m i) (cost 674.6 * (c.size ⊔ e))) →
    Tab ((plain 4).box b) (F.spool m) (cost 674.7 * (c.size ⊔ e))

/-- Stability goal: bound the fields and win despite errors. -/
def Stable : Prop :=
  ∀ m z₀ e, F.Candidate c s m z₀ e →
    (∀ i, Tab ((plain 4).spatial Ω) (m i) (cost 674.8 * (c.size ⊔ e))) ∧
    Tab ((plain 4).box b) z₀ (cost 674.8 * (c.size ⊔ e)) ∧
    Tab ((plain 4).box b) (g.response Ω start s.Q z₀) (cost 674.8 * (c.size ⊔ e)) ∧
    c.Win v s z₀ (cost 674.8 * e)

end Fabric

end

/-- Routing lemma. -/
class Router : Prop where
  route : ∀ [Loom] {μ ν : Type} [Index μ] [Index ν],
    ∀ (F : Fabric μ ν), F.OK →
    (∀ c s d, Trial v g a c s d → F.Stable c s) → Result v g a

end PressureFeedback.PressureLaw.Spool

end

end OAI.MathematicalPhysics.NavierStokes

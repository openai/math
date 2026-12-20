module

public import OAI.NumberTheory.EllipticRank.IPC.Expedition
public import OAI.NumberTheory.EllipticRank.Inv.Bank
public import OAI.NumberTheory.EllipticRank.LEX.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

/-- Typed label for one actual occurrence of a wallet slot. -/
structure Tag (D : Expedition E P) (s : P.W.Slot) where
  sig : E.Ω → P.W.Sym s
  /-- Raw seat location, if fresh. -/
  loc : E.Root
  /-- Extra serial number to distinguish occurrences even at identical signal. -/
  num : ℕ

/-- Label, slot bundled. -/
structure Ticket (D : Expedition E P) where
  slot : P.W.Slot
  tag : D.Tag slot

def Tag.ticket {s} (x : D.Tag s) : D.Ticket := ⟨s,x⟩

abbrev Ticket.sig (x : D.Ticket) := x.tag.sig
abbrev Ticket.loc (x : D.Ticket) := x.tag.loc

/-- Box of physical tickets. -/
abbrev Box (D : Expedition E P) := Finset D.Ticket

def tray (a : D.Box) (d : ℝ := 0) : Exact E.Ω :=
  ∑ x ∈ a, tap x.sig d

def sites (a : D.Box) : Finset E.Root := a.image Ticket.loc

def owned : P.W.Slot → Prop
  | .key t => ¬ t.Native
  | .aux _ => False

def typed : {s : P.W.Slot} → D.Tag s → Prop
  | .key k, x => D.machine.Typed k.shape x.sig
  | .aux _, _ => True

def buy (D : Expedition E P) (s : P.C.Slot) (x : E.Seat (D.raw s)) :
    D.Tag (P.supply.slot s) where
  sig w := P.supply.alphabet s (D.issue s x w)
  loc := x.root
  num := 0

def Ticket.Fresh (x : D.Ticket) : Prop :=
  ∃ s z, x = (D.buy s z).ticket

structure Supply (r : Finset E.Root) (a : D.Box) : Prop where
  fresh : ∀ x ∈ a, x.Fresh
  inj : Set.InjOn Ticket.loc (a : Set D.Ticket)
  dis : Disjoint r (sites a)

/-- A wallet state, or such state expanded with fresh supplies. -/
structure Stage (D : Expedition E P) where
  τ : E.Trace
  box : D.Box
  ink : ℝ

namespace Stage

variable (S : D.Stage)

def base (a : D.Box) : Exact E.Ω := tap D.y.sym + tray (S.box \ a)

def foot : Exact E.Ω := tap D.y.sym + tray S.box

def plus (a : D.Box) : D.Stage :=
  ⟨S.τ.enlarge (sites a), S.box ∪ a, S.ink + a.card⟩

/-- Expansion with any supply. -/
def Opens (T : D.Stage) : Prop :=
  ∃ a, Supply S.τ.roots a ∧ T = S.plus a

def shelf (t : P.Port) : ℕ := (S.box.filter fun x => x.slot = .key t).card

/-- Basic validity. -/
structure Safe : Prop where
  good : S.τ.Good S.foot
  y : D.y ∈ S.τ.roots
  typed : ∀ x ∈ S.box, typed x.tag
  sites : sites S.box ⊆ S.τ.roots

/-- Symmetry in equal-slot tickets. -/
def Symmetric : Prop :=
  ∀ s (x y : D.Tag s), x.ticket ∈ S.box → y.ticket ∈ S.box →
    ∃ π : E.Perm, π.root D.y = D.y ∧ S.τ.perm π = S.τ ∧
      x.sig ∘ π.act = y.sig ∧ y.sig ∘ π.act = x.sig ∧
      ∀ z ∈ S.box, z ≠ x.ticket → z ≠ y.ticket → z.sig ∘ π.act = z.sig

def slide (x : D.Ticket) (t : ℝ) : Exact E.Ω := S.base {x} + tap x.sig t

def Linear (x : D.Ticket) : Prop :=
  ∀ t, |t| ≤ 1 → S.τ.p (S.slide x t) ≤ t * wrate x.slot + werr x.slot

def Fueled (f : E.Seat D.machine.fuel) := S.τ.enlarge {f.root}

def Absorbs {t : P.Port} (x y : D.Tag (.key t)) : Prop :=
  ∀ (f : E.Seat D.machine.fuel), f.root ∉ S.τ.roots →
    (S.Fueled f).H (S.foot + tap f.sym)
      (x.sig - D.machine.T f t.shape y.sig) ≤ t.stamp.rate + t.stamp.err

/-- Guarantees on a state, or its expansion. -/
structure Sound : Prop extends S.Safe where
  symm : S.Symmetric
  linear : ∀ x ∈ S.box, S.Linear x
  absorb {t : P.Port} (h : t.stamp.hero = false) {x y : D.Tag (.key t)}
    (hx : x.ticket ∈ S.box) (hy : y.ticket ∈ S.box) (ne : x.ticket ≠ y.ticket) :
    S.Absorbs x y
  ink : 0 ≤ S.ink
  earned (v) : 0 ≤ S.τ.earned v
  leak : S.τ.p (tap D.y.sym (-1) + tray S.box) ≤ -D.y.e + S.ink * D.leak

def Stored : Prop := ∀ x ∈ S.box, owned x.slot

structure State : Prop extends S.Sound where
  stored : S.Stored

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Socket

/-!
# The programmable machine

Spec slice between worker hardware (one tag) and the compiler.

* Worker sockets for rails + tape + literals are **jacks**, Q-bundles.
  With cables and instruction strips, these account for every actual socket.
  Literal bits are encoded via instructions.
* Jacks and cables carry the same packet format as pin words in slots:
  each Q-bundle is w packets, in a fixed bit arrangement.
* Workers also have task slots at scales between h^.12 and h². Their descriptors
  have payload capacity limits; see Slot.
* Worker-local rule given colors on packet positions: packet contents agree
  by color, and color 0 means packet zero.
* Program: literals, descriptors, colors, LUT.
* Programmability: there is wired encoding to instructions such that
  aggregation contracts worker-local rules against slot factors.

The predicate `Programmable` states the resulting contraction identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex

open Plate
open scoped Classical

variable (p : Params)

/-- Base payload packet reservation per slot. -/
def reserve := hpow p.n (12/100)

/-- Capacity levels. -/
abbrev Level := Fin (2*p.n+1)

def capacity (l : Level p) := max (reserve p) (2 ^ l.val)

/-- Per-level budget (apart from rounding) in payload packets. -/
def allowance := powS p.n 1 0 (-1) (1 + 1/4 - p.a + p.a/8)

/-- Task slots per worker. -/
abbrev Slot := Σ l : Level p, Fin (allowance p / capacity p l)

def cap (i : Slot p) := capacity p i.1

/-- Worker jack bundles. -/
abbrev RailLocal := p.RailBase × p.Hi
abbrev TapeLocal := p.TapeBase × p.Hi
abbrev LitLocal := p.LitBase × p.Hi

abbrev Spool := TapeLocal p ⊕ LitLocal p
abbrev Jack := (p.EndPt × RailLocal p) ⊕ Spool p
abbrev WordPage := Fin p.w

/-- Spots: jacks and slots, packet positions. -/
abbrev Spot := (Jack p × WordPage p) ⊕ (Σ i, Page p (cap p i))

/-- Cable packet positions per ordered worker pair. -/
abbrev CableLocal := p.CableBase × p.Hi
abbrev Panel := CableLocal p × WordPage p

/-- Both outgoing and incoming cables. -/
abbrev Twin := Bool × p.Worker × Panel p

/-- Full list of packet positions on one worker. -/
abbrev Site := Spot p ⊕ Twin p

abbrev Place := p.Worker × Slot p
abbrev Here := p.Worker × Spot p
abbrev Line := p.Worker × p.Worker × Panel p

abbrev Color := Fin (2^(2*p.h))

/-- Program fields: descriptor layout, colors for spots, colors for lines. -/
abbrev Layout := Place p → Desc p
abbrev Paint := Here p → Color p
abbrev Patch := Line p → Color p

/-- Execution choices. -/
abbrev Truck := Line p → p.Packet

variable {p}

abbrev Choices (d : Layout p) := ∀ i, (d i).Rows

def Feasible (d : Layout p) := ∀ i, (d i).Valid (cap p i.2)

def weight (lut : LUT p) (d : Layout p) (r : Choices d) :=
  ∏ i, (d i).factor lut (r i).val

def line (u : p.Worker) : Twin p → Line p
  | (false,v,i) => (u,v,i)
  | (true,v,i) => (v,u,i)

def projectHere {α : Type} (c : Here p → α) (e : Line p → α) (u : p.Worker) :
    Site p → α
  | .inl s => c (u,s)
  | .inr j => e (line u j)


def blank (p : Params) : p.Packet := fun _ ↦ false

structure Mural {I : Type} (c : I → Color p) (z : I → p.Packet) : Prop where
  zero (i) : c i = 0 → z i = blank p
  mono (i j) : c i = c j → z i = z j

lemma mural_of {I : Type} {c : I → Color p} {z : I → p.Packet}
    (f : Color p → p.Packet) (b : f 0 = blank p)
    (h : ∀ i, z i = f (c i)) : Mural c z where
  zero i e := by rw [h,e,b]
  mono i j e := by rw [h,h,e]

lemma Mural.decoder {I : Type} {c : I → Color p} {z : I → p.Packet} (h : Mural c z) :
    ∃ f : Color p → p.Packet, f 0 = blank p ∧ ∀ i, z i = f (c i) := by
  refine ⟨fun k ↦ if t : ∃ i, c i = k then z t.choose else blank p, ?_, fun i ↦ ?_⟩ <;> beta_reduce
  · split
    next t => exact h.zero _ t.choose_spec
    · rfl
  · rw [_root_.dite_eq_left (show ∃ j, c j = c i from ⟨i,rfl⟩)]
    exact h.mono _ _ (Exists.choose_spec (show ∃ j, c j = c i from ⟨i,rfl⟩)).symm

def Legal (c : Paint p) (e : Patch p) (z : Here p → p.Packet) (g : Truck p) :=
  ∀ u, Mural (projectHere c e u) (projectHere z g u)

def content (d : Layout p) (r : Choices d) (B : p.Worker → Jack p → p.Bundle) :
    Here p → p.Packet
  | (u,.inl (j,w)) => Strip.pinBlock (B u j) w
  | (u,.inr ⟨i,P⟩) => (d (u,i)).pack (r (u,i)).val P


def jackPin (u : p.Worker) : Jack p → p.StaticQ
  | .inl (e,s,h) => (.inl (e,u,s),h)
  | .inr (.inl (s,h)) => (.inr (.inl (u,s)),h)
  | .inr (.inr (s,h)) => (.inr (.inr (u,s)),h)

def jackEqv (p : Params) : p.Worker × Jack p ≃ p.StaticQ where
  toFun x := jackPin x.1 x.2
  invFun
    | (.inl (e,u,s),h) => (u,.inl (e,s,h))
    | (.inr (.inl (u,s)),h) => (u,.inr (.inl (s,h)))
    | (.inr (.inr (u,s)),h) => (u,.inr (.inr (s,h)))
  left_inv := by rintro ⟨_,_|_|_⟩ <;> rfl
  right_inv := by rintro ⟨_|_|_,_⟩ <;> rfl

def jacks (y : p.Assign) (l : p.Lits) (t : p.Tape) (x : p.Rails)
    (u : p.Worker) (j : Jack p) : p.Bundle :=
  p.pins (p.staticVal y l t x) (jackPin u j)

set_option synthInstance.maxSize 512 in
def Programmable (w : p.Kernel) :=
  ∀ lut : LUT p, ∃ ins : p.Lits × Layout p × Paint p × Patch p → p.Instr, Wired ins ∧
    ∀ l d c e y t x, Feasible d →
      p.agg w y (ins (l,d,c,e)) t x =
        ∑ r, ∑ g, if Legal c e (content d r (jacks y l t x)) g then weight lut d r else 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex

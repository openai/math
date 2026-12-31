module
public import OAI.Geometry.PlaneColoring.Pipes.Case
public import OAI.Geometry.PlaneColoring.Pipes.Pivot
public import OAI.Geometry.PlaneColoring.Pipes.Mux.Rules
public import OAI.Geometry.PlaneColoring.Pipes.Tree.Traversal

/-! The Case SAT encoding supports observations matching a ticket. -/

open OAI.Tactic

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Case
open FiniteModel Book Pipes.Tree

@[expose] public section
variable (k : Ticket)

def frame (r t : Bool) : Frame :=
  let g := (base k.sp r).frame
  if t then g * (k.leg r).g.frame else g

def enabled (r t : Bool) : Prop :=
  if t then (k.leg r).on = true else True

def probe (r t : Bool) : Q :=
  if t then k.top r else k.leg r

structure Setup (read : Bool → Bool → Bool → Pipe) : Prop where
  mode : Quiet k ∨ Active k
  valid {r t} : enabled k r t → (probe k r t).valid
  leg_ty (r) : (k.leg r).ty = legTy k.sp r
  top_ty (r) : (k.leg r).on → (k.top r).ty = (k.leg r).back.ty
  reach (r) : (k.leg r).on → (k.top r).on → (k.leg (!r)).on
  twins (r t) : Wire.Twins (read r t)
  eq {r t} : enabled k r t → (read r t false).turn (frame k r t)⁻¹ = (probe k r t).decode

def low (r : Bool) : Prop := (k.leg r).on ∧ (k.leg r).sp < k.sp

def sig {s : Stage} (read : Bool → Bool → Bool → Pipe) (x : Wire.WireSig s) :
    CaseSig s where
  toMuxSig := Mux.sig x (frame k) read
  anchor _ a := a = k.sp
  earlier _ a := a < k.sp
  low _ := low k
  pick _ r t n := enabled k r t ∧ Pick (probe k r t) n
  hop _ r := Mux.Maps (k.leg r).g.frame

end

public lemma quiet_off {k} (h : Quiet k) (r : Bool) : ¬ (k.leg r).on := by
  cases r
  · exact h.a
  · exact h.b

public lemma sign_of_eq {u x : Bool} (e : x = u) : Mux.sign u (x = true) := by
  subst x; cases u
  · exact Bool.false_ne_true
  · exact rfl

public lemma pin_sign [Sound] {q : Q} {n} {u f : Bool} {p}
    {v : Bool → Pipe} (h : Wire.Twins v) (e : v false = q.decode)
    (a : Pick q n) (b : pin n f p u) :
    Mux.sign u ((Layer.see (v f)).bit p) := by
  apply sign_of_eq
  cases f
  · rw [e, ← Layer.here_eq]
    exact pin_here a b
  · obtain ⟨on, val⟩ := pin_there a b
    rw [← h (by rwa [e, Q.decode_on]), e, ← Layer.there_eq on]
    exact val

variable {k : Ticket} {read : Bool → Bool → Bool → Pipe}
variable {s : Stage} {x : Wire.WireSig s} {i : s.Slot}

lemma frame_rev [Sound] (k : Ticket) (r t) : (frame k r t).rev = false := by
  have hb : (base k.sp r).rev = false := by
    unfold base
    split
    · exact Sound.rev_g _
    · rfl
  cases t
  · exact hb
  · simp [frame, hb]

namespace Setup

lemma low_spec (h : Setup k read) (r) (l : low k r) :
    (k.leg (!r)).on ∧ ¬ (k.top r).on := by
  rcases h.mode with a | a
  · exact (quiet_off a _ l.1).elim
  · exact a.lower r l.1 l.2

lemma lit (h : Setup k read) {r t} (e : enabled k r t) :
    (sig k read x).litOn i r t ↔ (probe k r t).on := by
  change (Layer.see _).bit Layer.on ↔ _
  rw [h.eq e, Layer.see_on, Q.decode_on]

lemma leg (h : Setup k read) (r) :
    (sig k read x).litOn i r false ↔ (k.leg r).on :=
  h.lit trivial

lemma top (h : Setup k read) (r) (a : (k.leg r).on) :
    (sig k read x).litOn i r true ↔ (k.top r).on :=
  h.lit a

lemma pick (h : Setup k read) {r t} (e : enabled k r t) :
    (sig k read x).pick i r t (root (probe k r t).ty) :=
  ⟨e, pick_root (h.valid e)⟩

end Setup

public theorem rules [Sound] (h : Setup k read) (hx : Wire.Rules x) :
    Rules (sig k read x) where
  mux := Mux.rules x (frame k) read hx (frame_rev k)

  leg_root sp r := by
    intro i he
    rw [show sp = k.sp from he, ← h.leg_ty]
    exact h.pick trivial
  top_root q r a := by
    intro i b
    obtain rfl : q = k.leg r := leaf_eq b.2
    rw [← h.top_ty r a]
    exact h.pick a
  root_unique _ _ _ _ ne := fun _ a b =>
    ne ((root_eq a.2).trans (root_eq b.2).symm)
  top_enable r := by
    intro i; rw [h.leg]
    exact ⟨fun a => ⟨_, h.pick a⟩, fun ⟨_, b⟩ => b.1⟩
  fork n _ _ ok splits := by
    intro i
    dsimp only [sig]
    rw [Tree.fork ok splits, and_or_left]
  fix _ _ _ _ r t b := by
    intro i a
    have this := pin_sign ((h.twins r t).turn (frame k r t)⁻¹) (h.eq a.1) a.2 b
    exact this

  leg_color sp r _ ha := by
    intro i he
    rw [show sp = k.sp from he]
    exact Mux.maps_pc (base k.sp r) ha
  top_hop q _ r ha := by
    intro i b
    obtain rfl : q = k.leg r := leaf_eq b.2
    exact Mux.maps_pc _ ha
  top_color _ _ _ _ := fun _ a b => Mux.Maps.comp b a

  reach r := by
    intro i a b
    have e := (h.leg r).mp a
    exact (h.leg (!r)).mpr (h.reach r e ((h.top r e).mp b))
  quiet sp r invalid := by
    intro i he
    rw [h.leg]
    rw [show sp = k.sp from he] at invalid
    rcases h.mode with a | a
    · exact quiet_off a r
    · exact (invalid a.valid).elim
  earlier_def sp _ lt := by
    intro i he
    rw [show sp = k.sp from he] at lt
    exact lt
  lower q r a := by
    intro i b lt
    obtain rfl : q = k.leg r := leaf_eq b.2
    exact ⟨a, lt⟩
  other_leg r := by
    intro i l; rw [h.leg]; exact (h.low_spec r l).1
  top_off r := by
    intro i l; rw [h.top r l.1]; exact (h.low_spec r l).2

end OAI.Geometry.PlaneColoring.Pipes.Case

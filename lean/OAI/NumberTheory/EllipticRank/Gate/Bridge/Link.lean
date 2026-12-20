module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Share
public import OAI.NumberTheory.EllipticRank.Gate.Move.Virgin
public import OAI.NumberTheory.EllipticRank.Gate.Song.Track
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Pile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

variable {A : Type}

/-- Seat playing a particular packet. -/
abbrev Player (r : Shard) (p : t.Packet A) :=
  (t.lab r).Seat (Kit.st p.desk.2)

lemma packet_rate (r : Shard) (p : t.Packet A) :
    (t.lab r).rate (Kit.st p.desk.2) = t.Pe r p := by
  rw [Env.rate,← Kit.e_eq,t.DZ]
  exact (div_eq_mul_inv ..).symm

lemma packet_ht (r : Shard) (p : t.Packet A) :
    (t.lab r).ht (Kit.st p.desk.2) = t.Ph r p := by
  rw [Env.ht,← Kit.ht_eq]

lemma Display.price {s} {f : t.Ω r → A} {x : Flow.Deck t.P.flow A}
    (h : Display s f x) : H₀ s f = x.ent / t.E r := by
  rw [h.H,t.DZ,div_eq_mul_inv]

namespace Player
variable {p : t.Packet A} (w : Player r p)

/-- Root symbol in packet encoding. -/
abbrev note := p.signal ∘ w.sym

lemma display : Display {w.root} w.note p.deck :=
  Display.packet ..

lemma L : L₀ {w.root} w.note := w.display.live

lemma H : H₀ {w.root} w.note = t.Pe r p := by
  rw [w.display.price,Flow.Packet.ent_deck]

lemma height : w.root.ht = t.Ph r p := w.ht.trans (packet_ht ..)

lemma from_sym (d) : tap w.note d ≤ tap w.sym d :=
  Test.exact_le.mpr fun _ _ e => congrArg p.signal (e.eq le_rfl)

lemma to_sym (d) : tap w.sym d ≤ tap w.note d :=
  Test.exact_le.mpr fun _ _ e => p.inj (e.eq le_rfl)

lemma tune {p : t.Reg r a} (w : Player r p)
    (h : t.Tone r a p) : t.Tune a w.note :=
  fun x => Hue.seat (E := t.space r) w (h x.1 x.2)

end Player

abbrev Theater.clean (t : Theater) (r : Shard) (s : Finset (t.lab r).Root) : t.Frame r :=
  ⟨_,_,good_roots s 0⟩

abbrev Pile.Seat (x : Pile t r a) := Player r x.packet

namespace Pile.Seat
variable {x : Pile t r a} (w : x.Seat)

lemma tuned : t.Tune a w.note := w.tune x.tone

lemma on {s} (m : w.root ∈ s) : L₀ s w.note :=
  L₀_sub (Finset.singleton_subset_iff.mpr m) w.L

/-- Seat signal as track at clean start. -/
abbrev sing {s} (m : w.root ∈ s) : (t.clean r s).Track a :=
  ⟨w.note,w.tuned,w.on m⟩

/-- Entropy equals pile rate at clean start. Not the `Steady` property. -/
lemma steady {s} (m : w.root ∈ s) : (w.sing m).H = x.e :=
  (H₀_subset (Finset.singleton_subset_iff.mpr m) w.L).trans w.H

lemma fresh (x : Pile t r a) (s : Finset (t.lab r).Root) :
    ∃ w : x.Seat, w.root ∉ s := LEX.Env.Seat.exists_fresh _ _

end Pile.Seat

lemma Pile.cap (x : Pile t r a) : x.e ≤ a.vol := by
  let w : x.Seat := ⟨0⟩
  rw [← w.steady (Finset.mem_singleton_self _)]
  exact Track.cap _

namespace Theater
variable (t : Theater) {r : Shard} (a : Shape (t.g r))

/-- Full-rate ordinary pile. -/
def fountain : Pile t r a where
  packet := ⟨(t.lab r).bundle (t.spring a),id,fun _ _ => id⟩
  tone i z := t.spring_hue a (i,z)

lemma fountain_e : (t.fountain a).e = a.vol :=
  (packet_rate r _).symm.trans (t.spring_open a).rate

lemma fountain_ht : (t.fountain a).ht = 0 := by
  apply (packet_ht r _).symm.trans
  change (t.lab r).ht (t.spring a) = _
  rw [Env.ht,(t.spring_open a).height,zero_div]

module
public import OAI.NumberTheory.EllipticRank.Gate.Tone
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Solo
public import OAI.NumberTheory.EllipticRank.Gate.Bound

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {a : Shape (t.g r)}

open ANG Wind

/-- Ordinary packet with shape and sector typing. -/
structure Pile (t : Theater) (r : Shard) (a : Shape (t.g r)) where
  packet : t.Reg r a
  tone : t.Tone r a packet

namespace Pile
variable (x : Pile t r a)

abbrev pile := x.packet.deck
/-- Rate (Gate entropy units). -/
def e := t.Pe r x.packet
/-- Height (Gate price units). -/
def ht := t.Ph r x.packet

lemma e_nn : 0 ≤ x.e :=
  div_nonneg (x.packet.desk.2.e_nonneg) (t.E_pos r).le

lemma ht_nn : 0 ≤ x.ht :=
  div_nonneg (x.packet.desk.2.ht_nonneg) (t.Z_pos r).le

lemma e_eq : x.e = x.pile.ent / t.E r := by rw [Flow.Packet.ent_deck]; rfl

variable (t r a)

/-- Null packet. -/
def nil : Pile t r a where
  packet := {
    desk := (t.kit.fresh_desk (α := Unit)).choose.bundle
    signal := fun _ => 0
    inj := fun _ _ _ => rfl}
  tone := by
    intro i z p _
    rw [solo, tap, ← zero_add (Config.record ..)]
    apply (Reel.Roll.record_free (Kit.st _).ready.roll _ Config.good_zero _).trans
      (Kit.st _).ready.roll.cold_zero
    exact Filter.Eventually.of_forall fun _ => RD.holds (fun _ _ _ => rfl)

instance : Nonempty (Pile t r a) := ⟨nil ..⟩

lemma nil_pile : (nil t r a).pile = 0 :=
  Deck.mk_const ..

lemma nil_e : (nil t r a).e = 0 := by rw [e_eq,nil_pile,Deck.ent_zero,zero_div]

lemma nil_ht : (nil t r a).ht = 0 := by
  change (t.kit.fresh_desk (α := Unit)).choose.ht / _ = _
  rw [t.kit.fresh_desk.choose_spec.2,zero_div]

variable {t r a}
variable (u : Shard.Lift r s)

abbrev cluster := together (fun _ : u.I => x.packet)

/-- Repeat a pile. -/
abbrev copy : Pile t s (t.adjust s a) where
  packet := (x.cluster u).map (u.glue a) (u.glue a).injective
  tone := by
    intro i z p h
    let j := u.rep t.toStage i
    exact (together_solo (fun _ : u.I => x.packet) t.frame j.1
      (t.pitch r (a := a) j.2 z ∘ x.packet.signal) p).trans (x.tone _ _ _ h)

lemma copy_pile :
    (x.copy u).pile ≤ u.copy a x.pile ∧ u.copy a x.pile ≤ (x.copy u).pile := by
  have h := together_deck (fun _ : u.I => x.packet)
  rw [show (x.copy u).pile = (x.cluster u).deck.map (u.glue a).toAddMonoidHom from rfl, Shard.Lift.copy]
  exact ⟨Deck.map_mono (u.glue a).toAddMonoidHom h.1,
    Deck.map_mono (u.glue a).toAddMonoidHom h.2⟩

lemma copy_rank (q) :
    (x.copy u).pile.rank none q = (u.copy a x.pile).rank none q := by
  change (((x.cluster u).deck).map (u.glue a).toAddMonoidHom).rank _ _ = _
  rw [Deck.rank_map,Shard.Lift.copy,Deck.rank_map]
  exact together_rank (fun _ : u.I => x.packet) _

lemma copy_e : (x.copy u).e = x.e := by
  have h := x.copy_pile u
  rw [e_eq,e_eq,(Deck.ent_mono h.1).antisymm (Deck.ent_mono h.2),u.copy_ent,u.E,
    mul_div_mul_left _ _ u.size_pos.ne']

lemma copy_ht : (x.copy u).ht ≤ x.ht := by
  have h := together_ht (fun _ : u.I => x.packet)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h (t.Z_pos s).le).trans
  rw [u.Z,mul_div_mul_left _ _ u.size_pos.ne']
  exact le_rfl

end Pile

/-- Ordinary capabilities. -/
structure Theater.Rolling (t : Theater) : Prop where
  traffic : t.kit.Traffic
  cap {r : Shard} {a : Shape (t.g r)} (x : Pile t r a) : x.e ≤ a.vol

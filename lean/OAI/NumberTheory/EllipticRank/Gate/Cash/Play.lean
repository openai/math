module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Batch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems _root_.OAI.NumberTheory.EllipticRank.Inv

namespace Script
variable {t : Script} {r s : Shard}

/-- Mask supplies. -/
structure Mist (t : Script) (r : Shard) where
  all : Pile t.toTheater r (t.Pair r)
  rate : all.e = (t.Pair r).vol
  cost : all.ht = 0
  set (u) : (t.item u).Entry r
  home (u) : (t.item u).Initial
  best (u) : (set u).Top

namespace Mist
variable (m : Mist t r)

abbrev supply : Option t.U → Pile t.toTheater r (t.Pair r)
  | none => m.all
  | some u => (m.set u).x

lemma origin (u) : (m.supply u).Origin := by
  cases u with
  | none => exact .full _ m.rate
  | some u => exact .tag (m.set u) (m.home u) (m.best u)

/-- Bill for a request. Uses the coupon's exact noise wiring. -/
abbrev bill (j : t.J) : Bill t.toTheater r t.roll where
  src := t.source r j
  dst i := t.adjust r ((t.demand j).dst i)
  I := (t.demand j).noise.I
  fog _ := t.Pair r
  pile i := m.supply ((t.demand j).noise.slot i)
  test := (t.request r j 0).test

lemma scope (j) : (m.bill j).Scope t.I.M where
  src := (t.demand j).src_le
  dst := (t.demand j).dst_le
  len := Nat.cast_le.mpr (t.demand j).noise_le
  fog _ := (t.vol_pair r).trans (by gpay t)
  origin _ := m.origin _

variable [WAPI]

abbrev copy (C : t.Rolling) (v : Shard.Lift r s) : Mist t s where
  all := m.all.copy v
  rate := (Pile.copy_e ..).trans m.rate
  cost := le_antisymm ((Pile.copy_ht ..).trans m.cost.le) (Pile.ht_nn _)
  set u := (m.set u).copy C v
  home := m.home
  best u := (m.set u).copy_top (m.best u) C v

lemma copy_supply (C : t.Rolling) (v : Shard.Lift r s) (u) :
    (m.copy C v).supply u = (m.supply u).copy v := by cases u <;> rfl

lemma copy_bill (C : t.Rolling) (v : Shard.Lift r s) (j) :
    (m.copy C v).bill j = (m.bill j).lift v := by
  unfold bill Bill.lift
  dsimp
  congr 1
  exact funext fun i => m.copy_supply C v _

/-- Assemble masks on common shards by repetition. -/
lemma fill (C : t.Rolling) (init : ∀ u, (t.item u).Initial)
    (all : ∀ r, ∃ x : Pile t.toTheater r (t.Pair r), x.e = (t.Pair r).vol ∧ x.ht = 0) :
    ∃ r, Nonempty (Mist t r) := by
  choose r p h using fun u => (t.item u).winner (init u)
  obtain ⟨s,v⟩ := Shard.common r
  obtain ⟨x,e,z⟩ := all s
  exact ⟨s,⟨x,e,z,
    fun u => (p u).copy C (v u).some,
    init, fun u => (p u).copy_top (h u) C (v u).some⟩⟩

end Mist

/-- Mask supplies and demand winners. -/
structure Play (t : Script) (r : Shard) where
  m : Mist t r
  win (j) : (m.bill j).receipt.Entry
  near (j) : (m.bill j).receipt.Near (win j)

/-- Lift supplies to common multiple and play. -/
lemma Mist.play [WAPI] (m : Mist t r) (C : t.Rolling) :
    ∃ s, Nonempty (Play t s) := by
  obtain ⟨s,v,h⟩ := Receipt.play_all (fun j => (m.bill j).receipt) (t.I.dust^64) (by gpay t)
  have k (j) : ∃ x, ((m.copy C v).bill j).receipt.Near x := by
    rw [m.copy_bill]
    obtain ⟨x,n⟩ := h j
    exact ⟨x,(m.bill j).near_lift v C x
      (((m.bill j).receipt.award_lift C v).trans n)⟩
  choose x n using k
  exact ⟨s,⟨m.copy C v,x,n⟩⟩

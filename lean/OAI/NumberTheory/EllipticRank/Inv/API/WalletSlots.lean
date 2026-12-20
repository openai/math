module

public import OAI.NumberTheory.EllipticRank.Inv.Bank
public import OAI.NumberTheory.EllipticRank.Inv.API.Spine
public import OAI.NumberTheory.EllipticRank.Inv.Spacing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {α : Shape P.g}

theorem Port.Native.hero {t : P.Port} (h : t.Native) : t.stamp.hero = false := by
  obtain ⟨_,rfl⟩ := h; rfl

theorem Port.not_native_of_source {t : P.Port} (h : t.stamp.source = none) :
    ¬ t.Native := by rintro ⟨_,rfl⟩; cases h

@[slot_simp] theorem Stamp.l_one (s : P.Stamp) :
    (s.one α).l = .single ⟨α,s⟩ := rfl

@[slot_simp] theorem Mask.l_portfolio (m : P.Mask) (x : Bundle P.C.tokens α) :
    (m.portfolio x).l = x.l.map m.port := rfl

theorem Mask.slots_portfolio (m : P.Mask) (x : Bundle P.C.tokens α) :
    (m.portfolio x).slots = x.slots.map m.play.slot := rfl

@[slot_simp] theorem Mask.slot_key (m : P.Mask) (t : P.C.Tok) :
    m.play.slot (.key t) = .key (m.port t) := rfl

@[slot_simp] theorem Mask.slot_aux (m : P.Mask) (a : P.C.Aux) :
    m.play.slot (.aux a) = .aux a := rfl

@[slot_simp] theorem supply_key (k : P.C.Key) :
    P.supply.slot (.key k) = .key (P.supplier k) := rfl

@[slot_simp] theorem supply_aux (a : P.C.Aux) :
    P.supply.slot (.aux a) = .aux a := rfl

@[slot_simp] theorem Mask.port_seed (m : P.Mask) (k : P.C.Key) :
    m.port (.seed k) = P.supplier k := by unfold port; rw [m.seed]

theorem Mask.seed_native (m : P.Mask) (k : P.C.Key) : (m.port (.seed k)).Native :=
  ⟨k,m.port_seed k⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette

namespace OAI.NumberTheory.EllipticRank.Gems

@[slot_simp] theorem Bundle.l_fuse {g : Grid} {C : Catalog g} {ι : Type}
    [Fintype ι] {K I : ι → Shape g}
    (b : ∀ j, Bundle C ((K j).prod (I j))) :
    (fuse b).l = .pi (fun j => (b j).l) := rfl

@[slot_simp] theorem Block.slots_copies {W : Type*} {α : W → Type} {P : OAI.NumberTheory.RankCircuits.Flow.Ports}
    (A : Block α P) (n : ℕ) :
    (A.copies n).slots = .pi (fun _ : Fin n => A.slots) := rfl

end OAI.NumberTheory.EllipticRank.Gems

namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open Gems
variable {P : Palette} {l l' : P.Lot} {w : P.Wallet}

open scoped Classical

@[slot_simp] theorem needs_prod (l l' : P.Lot) (k : P.Port) :
    needs (l.prod l') k = needs l k + needs l' k := SlotList.total_prod ..

@[slot_simp] theorem needs_pi {ι : Type} [Fintype ι] (x : ι → P.Lot) (k : P.Port) :
    needs (.pi x) k = ∑ i, needs (x i) k := SlotList.total_pi ..

@[slot_simp] theorem needs_nil (k : P.Port) : needs (.nil _) k = 0 :=
  SlotList.total_nil _

@[slot_simp] theorem needs_single (s : P.W.Slot) (k : P.Port) :
    needs (.single s) k = (if s = .key k then 1 else 0) :=
  SlotList.total_single ..

theorem needs_count (l : P.Lot) (k : P.Port) :
    needs l k = l.bag.count (.key k) := by
  unfold needs
  rw [SlotList.total_bag]
  generalize l.bag = b
  induction b using Multiset.induction_on with
  | empty => simp
  | @cons s b ih =>
    by_cases h : s = .key k
    · simp [h,ih,Nat.add_comm]
    · simp [h,Ne.symm h,ih]

theorem needs_pos {k : P.Port} : 0 < needs l k ↔ (Catalog.Slot.key k) ∈ l.bag := by
  rw [needs_count, Multiset.count_pos]

theorem needs_mono (h : l.bag ≤ l'.bag) (k : P.Port) :
    needs l k ≤ needs l' k := by
  rw [needs_count,needs_count]
  exact Multiset.count_le_of_le _ h

theorem needs_le_size (l : P.Lot) (k : P.Port) : needs l k ≤ l.size := by
  rw [needs_count,← SlotList.card_bag]
  exact Multiset.count_le_card ..

theorem needs_all {p : P.Port → Prop}
    (hall : l.All (Catalog.Slot.All p)) {k : P.Port} (h : 0 < needs l k) : p k :=
  (l.all_bag _).mp hall _ (needs_pos.mp h)

theorem Has.sub (h : w.Has l) (le : l'.bag ≤ l.bag) : w.Has l' :=
  fun k nk => (needs_mono le k).trans (h k nk)

theorem Has.of_bag (h : w.Has l) (e : l'.bag = l.bag) : w.Has l' := h.sub e.le

theorem has_nil (w : P.Wallet) : w.Has (.nil _) :=
  fun k _ => by simp [slot_simp]

theorem Has.left (h : w.Has (l.prod l')) : w.Has l :=
  h.sub (by rw [SlotList.bag_prod]; exact le_self_add)

theorem Has.right (h : w.Has (l.prod l')) : w.Has l' :=
  h.sub (by rw [SlotList.bag_prod]; exact le_add_self)

theorem Has.swap (h : w.Has (l.prod l')) : w.Has (l'.prod l) :=
  h.of_bag (by rw [SlotList.bag_prod,SlotList.bag_prod,add_comm])

/-- Combine availabilities disjoint on non-native ports. -/
theorem Has.combine (h : w.Has l) (h' : w.Has l')
    (sep : ∀ k : P.Port, ¬ k.Native → 0 < needs l k → 0 < needs l' k → False) :
    w.Has (l.prod l') := by
  intro k nk
  rw [needs_prod]
  specialize h k nk; specialize h' k nk; specialize sep k nk
  by_contra! hf
  exact sep (by omega) (by omega)

theorem has_native (w : P.Wallet) (n : l.All (Catalog.Slot.All Port.Native)) :
    w.Has l :=
  fun _ nk => le_of_not_gt fun hn => nk (needs_all n (Nat.zero_le _ |>.trans_lt hn))

theorem Has.native (h : w.Has l) (n : l'.All (Catalog.Slot.All Port.Native)) :
    w.Has (l.prod l') :=
  h.combine (w.has_native n) (fun _ nk _ hn => nk (needs_all n hn))

theorem supply_native (x : SlotList P.C.Slot) :
    (x.map P.supply.slot).All (Catalog.Slot.All Port.Native) := by
  intro i
  change Catalog.Slot.All Port.Native (P.supply.slot (x.slot i))
  cases x.slot i
  · exact ⟨_,rfl⟩
  · trivial

theorem Has.fresh (h : w.Has l) (x : SlotList P.C.Slot) :
    w.Has (l.prod (x.map P.supply.slot)) :=
  h.native (supply_native x)

theorem Has.slot (h : w.Has l) (i : l.I) :
    w.Has (.single (l.slot i)) :=
  h.sub (by rw [SlotList.bag_single]; exact Multiset.singleton_le.mpr (l.slot_mem i))

/-- Lots available in addition to move inputs remain available. -/
theorem Move.survive {w' : P.Wallet} (h : w.Move l w') (use : w.Has (l.prod l')) :
    w'.Has l' := by
  intro k nk
  have u := use k nk
  rw [needs_prod] at u
  have := h.shelf k
  omega

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

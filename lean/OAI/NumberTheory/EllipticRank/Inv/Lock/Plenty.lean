module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Rate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

/-- Plenty of one port: ordinary and abundant or fresh. -/
structure Plenty (w : P.Wallet) (s : ℝ) (k : P.Port) : Prop where
  hero : k.stamp.hero = false
  le (non : ¬ k.Native) : s ≤ w.shelf k

/-- Every port plentiful (auxiliaries allowed). Availability when size within threshold. -/
def Rich (w : P.Wallet) (s : ℝ) (l : P.Lot) : Prop :=
  l.All (Catalog.Slot.All (w.Plenty s))

variable {s t : ℝ} {k : P.Port} {l m : P.Lot}

theorem plenty_native (w : P.Wallet) (s) (h : k.Native) : w.Plenty s k :=
  ⟨h.hero, fun n => (n h).elim⟩

theorem Plenty.mono (h : w.Plenty s k) (e : t ≤ s) : w.Plenty t k :=
  ⟨h.hero, fun n => e.trans (h.le n)⟩

theorem Rich.map {w' : P.Wallet} (h : w.Rich s l)
    (e : ∀ k, w.Plenty s k → w'.Plenty t k) : w'.Rich t l := by
  refine SlotList.All.imp h ?_
  rintro (k | _)
  · exact e _
  · exact id

theorem Rich.mono (h : w.Rich s l) (e : t ≤ s) : w.Rich t l :=
  h.map fun _ p => p.mono e

theorem Rich.sub (h : w.Rich s l) (e : m.bag ≤ l.bag) : w.Rich s m :=
  SlotList.All.sub h e

theorem Rich.key (h : w.Rich s l) (g : 0 < needs l k) : w.Plenty s k :=
  needs_all h g

theorem Rich.hero (h : w.Rich s l) :
    l.All (Catalog.Slot.All (fun k => k.stamp.hero = false)) := by
  refine SlotList.All.imp h ?_
  rintro (_ | _)
  · exact Plenty.hero
  · exact id

theorem Rich.has (h : w.Rich s l) (e : (l.size : ℝ) ≤ s) : w.Has l := by
  intro k nk
  by_cases g : 0 < needs l k
  · exact (needs_le_size ..).trans (Nat.cast_le.mp (e.trans ((h.key g).le nk)))
  · omega

theorem Plenty.rich (h : w.Plenty s k) : w.Rich s (.single (.key k)) :=
  fun _ => h

theorem Plenty.has (h : w.Plenty s k) (e : 1 ≤ s) : w.Has (.single (.key k)) :=
  h.rich.has (by rwa [SlotList.size_single,Nat.cast_one])

theorem rich_nil (w : P.Wallet) (s) : w.Rich s (.nil _) := SlotList.all_nil

theorem Rich.prod (h : w.Rich s l) (g : w.Rich s m) : w.Rich s (l.prod m) :=
  (SlotList.all_prod ..).mpr ⟨h,g⟩

theorem rich_pi {ι : Type} [Fintype ι] {x : ι → P.Lot} (h : ∀ i, w.Rich s (x i)) :
    w.Rich s (.pi x) :=
  (SlotList.all_pi ..).mpr h

theorem rich_supply (w : P.Wallet) (s) (l : SlotList P.C.Slot) :
    w.Rich s (l.map P.supply.slot) := by
  refine SlotList.All.imp (supply_native l) ?_
  rintro (_ | _)
  · exact plenty_native w s
  · exact id

/-- Uses only heroes, native ports and auxiliaries. Compatible with lots without heroes. -/
def Special (l : P.Lot) : Prop :=
  l.All (Catalog.Slot.All (fun k => k.Native ∨ k.stamp.hero = true))

theorem Special.prod (h : Special l) (g : Special m) : Special (l.prod m) :=
  (SlotList.all_prod ..).mpr ⟨h,g⟩

theorem Special.unused (h : Special l) (nk : ¬ k.Native) (r : k.stamp.hero = false) :
    needs l k = 0 := by
  by_contra e
  rcases needs_all h (Nat.pos_of_ne_zero e) with hd|hd
  · exact nk hd
  · cases r.symm.trans hd

theorem Has.combine_special (h : w.Has l) (sp : Special l)
    (r : m.All (Catalog.Slot.All (fun k => k.stamp.hero = false)))
    (g : w.Has m) : w.Has (l.prod m) :=
  h.combine g (fun _ nk a b => a.ne' (sp.unused nk (needs_all r b)))

theorem Rich.combine (h : w.Rich s l) (g : w.Has m) (sp : Special m) (e : (l.size : ℝ) ≤ s) :
    w.Has (m.prod l) :=
  g.combine_special sp h.hero (h.has e)

end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet

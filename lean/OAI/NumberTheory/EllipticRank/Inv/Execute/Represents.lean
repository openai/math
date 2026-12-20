module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Seal
public import OAI.NumberTheory.EllipticRank.Inv.Route.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Mask

/-- Mask a cargo. -/
def load (μ : P.Mask) : P.Cargo →+ Multiset P.Port where
  toFun m := m.map μ.port
  map_zero' := rfl
  map_add' := Multiset.map_add _

theorem load_singleton (μ : P.Mask) (t) : μ.load {t} = {μ.port t} :=
  Multiset.map_singleton _ _

variable {α : Shape P.g}

/-- Reference bundle b presents cargo m through the mask. -/
def Represents (μ : P.Mask) (b : Bundle P.W α) (m : P.Cargo) : Prop :=
  b.l.bag = μ.load m

theorem represents (μ : P.Mask) (a : Bundle P.C.tokens α) :
    μ.Represents (μ.portfolio a) a.l.bag :=
  SlotList.bag_map ..

variable {μ : P.Mask} {b : Bundle P.W α} {m : P.Cargo}

namespace Represents
variable (e : μ.Represents b m)
include e

theorem bag : b.l.bag = μ.load m := e

theorem unique {β} {b' : Bundle P.W β} (e' : μ.Represents b' m) :
    b.l.bag = b'.l.bag := e.bag.trans e'.bag.symm

theorem vol : α.vol = volume m := by
  have h : α.vol = dot (fun t : P.Port => t.shape.vol) b.l.bag :=
    b.vol.trans (dot_bag (fun t : P.Port => t.shape.vol) b.l).symm
  rw [h,e.bag]
  exact dot_map ..

theorem size : b.slots.size = m.card := by
  change b.l.size = _
  rw [← SlotList.card_bag,e.bag]
  exact Multiset.card_map ..

theorem all {p : P.Port → Prop} (h : ∀ t ∈ m, p (μ.port t)) :
    b.l.All p := by
  rw [SlotList.all_bag,e.bag]
  rintro _ ht
  obtain ⟨_,g,rfl⟩ := Multiset.mem_map.mp ht
  exact h _ g

end Represents
end Mask

namespace Seal
variable {s : Seal W B} {x : State W} {α : Shape P.g}

/-- Reference portfolio in working range. -/
structure Frame (s : Seal W B) (b : Bundle P.W α) : Prop where
  size : b.slots.size ≤ P.s.T^40
  all : b.l.All fun a => ∃ t, B.Visible t ∧ s.mask.port t = a

variable {b : Bundle P.W α} {m : P.Cargo}

/-- Thus any presentation in frame if cargo small and in cabinet. -/
theorem frame (s : Seal W B) (e : s.mask.Represents b m) (on : B.On m)
    (size : m.card ≤ P.s.T^40) : s.Frame b :=
  ⟨e.size.trans_le size,e.all fun t h => ⟨t,.inl (on _ h),rfl⟩⟩

namespace Frame
variable (f : s.Frame b)
include f

theorem rich (n : s.Near x) : x.w.Rich ((P.s.T : ℝ)^300) b.slots :=
  show b.l.All _ from f.all.imp (by rintro _ ⟨_,h,rfl⟩; exact n.ready.plenty h)

theorem has (n : s.Near x) : x.w.Has b.slots :=
  (f.rich n).has (by pay [f.size])

theorem we_low : we b ≤ 1 / (P.s.T : ℝ)^400 :=
  (SlotList.total_bound (l := b.slots) (f := werr) (r := 1 / (P.s.T : ℝ)^500) (f.all.imp
    (q := fun a : P.Port => a.stamp.err ≤ 1 / (P.s.T : ℝ)^500) (by
    rintro _ ⟨_,h,rfl⟩; exact s.near_base.ready.err h))).trans (by pay [f.size])

end Frame
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

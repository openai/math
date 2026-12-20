module

public import OAI.NumberTheory.EllipticRank.Inv.Book

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

/-- Cold block on tokens. -/
abbrev QueryBlock (P : Palette) := Block P.C.tokens.Sym Clock.dry

namespace Cabinet

/-- Small list of visible slots. Domain for marginals when quoting. -/
structure Small (C : P.Cabinet) (l : SlotList P.C.tokens.Slot) : Prop where
  size : l.size ≤ P.s.M^5
  fits : C.Fits l

/-- Small block, depth-clamped so price will be bounded. -/
structure Probe (C : P.Cabinet) {Q : Ports} (A : Block P.C.tokens.Sym Q) : Prop
    extends Small C A.slots where
  clamp : A.Clamp P.s.M

variable {C : P.Cabinet}

theorem Small.sub {l m} (h : C.Small l) (le : m.bag ≤ l.bag) : C.Small m :=
  ⟨(SlotList.size_mono le).trans h.size, SlotList.All.sub h.fits le⟩

theorem small_of_menu {m : P.Menu} (inc : m.keys ⊆ C.tokens) {l} (h : m.fits l) :
    C.Small l := by
  refine ⟨h.1, SlotList.All.imp h.2 ?_⟩
  rintro (t|_)
  · exact Or.imp (fun ht => inc ht) id
  · exact id

theorem small_single {s} (h : Catalog.Slot.All C.Visible s) : C.Small (.single s) :=
  ⟨by rw [SlotList.size_single]; pay, fun _ => h⟩

theorem small_key {t} (h : C.Visible t) : C.Small (.single (.key t)) :=
  small_single h

theorem Knows.small {f : P.C.Fork} (h : C.Knows f) : C.Small f.input.slots :=
  ⟨show f.src.size ≤ _ by pay [h.good.size], fits_of_lot h.src⟩

theorem visible_offer (C : P.Cabinet) (s : P.C.Slot) :
    (P.C.offer.slot s).All C.Visible := by
  cases s with
  | key k => exact show C.Visible (.seed k) from .inr ⟨k,rfl⟩
  | aux _ => trivial

theorem fits_fresh (C : P.Cabinet) (l : SlotList P.C.Slot) :
    C.Fits (l.map P.C.offer.slot) :=
  fun _ => visible_offer ..

theorem fits_nil (C : P.Cabinet) : C.Fits (.nil _) := SlotList.all_nil

theorem fits_pi {ι : Type} [Fintype ι] {l : ι → SlotList P.C.tokens.Slot}
    (h : ∀ i, C.Fits (l i)) : C.Fits (.pi l) :=
  (SlotList.all_pi ..).mpr h

end Cabinet

theorem Book.probe (B : P.Book) {j} (h : j ∈ B.joints) (i) :
    B.Probe (j.list.slot i) :=
  ⟨⟨j.size_slot i,B.fits h i⟩,j.clamp i⟩

theorem Book.small (B : P.Book) {j} (h : j ∈ B.joints) :
    B.Small (Block.pi j.list.slot).slots :=
  ⟨j.total, Cabinet.fits_pi (B.fits h)⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette

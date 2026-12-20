module

public import OAI.NumberTheory.EllipticRank.Inv.API.Slots

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable [Fintype ι]

namespace SlotList

variable (f : W → W')

theorem ofFamily_congr {x y : ι → W} (h : ∀ i, x i = y i) :
    ofFamily x = ofFamily y :=
  congrArg ofFamily (funext h)

@[slot_simp] theorem map_nil : (nil W).map f = nil _ :=
  ofFamily_congr fun i => Empty.elim i

@[slot_simp] theorem map_single (w : W) : (single w).map f = single (f w) := rfl

@[slot_simp] theorem map_prod (l m : SlotList W) :
    (l.prod m).map f = (l.map f).prod (m.map f) :=
  ofFamily_congr (by rintro (_|_) <;> rfl)

@[slot_simp] theorem map_pi (l : ι → SlotList W) :
    (pi l).map f = pi (fun i => (l i).map f) := rfl

@[slot_simp] theorem map_map {V : Type*} (g : W' → V) (l : SlotList W) :
    (l.map f).map g = l.map (fun w => g (f w)) := rfl

theorem map_congr {f g : W → W'} {l : SlotList W} (h : l.All fun w => f w = g w) :
    l.map f = l.map g := ofFamily_congr h

@[slot_simp] theorem slots_ctx (l : SlotList W) : (l.ctx α).toSlotList = l := rfl

end SlotList

namespace Ctx

@[slot_simp] theorem slots_single (w : W) : (single α w).toSlotList = .single w := rfl

@[slot_simp] theorem slots_ofFamily (t : ι → W) :
    (ofFamily α t).toSlotList = .ofFamily t := rfl

@[slot_simp] theorem slots_prod (c d : Ctx α) :
    (c.prod d).toSlotList = c.toSlotList.prod d.toSlotList := rfl

@[slot_simp] theorem slots_pi (t : ι → Ctx α) :
    (pi t).toSlotList = .pi (fun i => (t i).toSlotList) := rfl

end Ctx

@[slot_simp] theorem Rename.slots_ctx (ρ : Rename α β) (c : Ctx α) :
    (ρ.ctx c).toSlotList = c.toSlotList.map ρ.slot := rfl

variable {P : Ports}

namespace Block

@[slot_simp] theorem slots_nil : (nil : Block α P).slots = .nil _ := rfl

@[slot_simp] theorem slots_noop (c : Ctx α) :
    (noop (P := P) c).slots = c.toSlotList := rfl

@[slot_simp] theorem slots_mk (c : Ctx α) (s) (t : Test P c.Ω) :
    (mk c s t).slots = c.toSlotList := rfl

@[slot_simp] theorem slots_prod (A B : Block α P) :
    (A.prod B).slots = A.slots.prod B.slots := rfl

@[slot_simp] theorem slots_pi (A : ι → Block α P) :
    (pi A).slots = .pi (fun i => (A i).slots) := rfl

@[slot_simp] theorem slots_map (ρ : Rename α β) (A : Block α P) :
    (A.map ρ).slots = A.slots.map ρ.slot := rfl

@[slot_simp] theorem slots_c (A : Block α P) : A.c.toSlotList = A.slots := rfl

end Block

variable {g : Grid} {X Y : Shape g} {C : Catalog g}

namespace Bundle

variable (x : Bundle C X)

@[slot_simp] theorem slots_eq : x.slots = x.l.map .key := rfl

@[slot_simp] theorem l_prod (y : Bundle C Y) : (x.prod y).l = x.l.prod y.l := rfl

@[slot_simp] theorem l_pi {Z : ι → Shape g} (z : ∀ i, Bundle C (Z i)) :
    (pi z).l = .pi (fun i => (z i).l) := rfl

@[slot_simp] theorem l_single (k : C.Key) : (single C k).l = .single k := rfl

@[slot_simp] theorem l_nil : (nil C).l = .nil _ := rfl

@[slot_simp] theorem l_turn (e : X.Iso Y) : (x.turn e).l = x.l := rfl

@[slot_simp] theorem slots_ctx : x.ctx.toSlotList = x.slots := rfl

@[slot_simp] theorem slots_proj (b : Bundle C (X.prod Y)) (s d : ℝ) :
    (b.proj (P := P) s d).slots = b.slots := rfl

@[slot_simp] theorem slots_read {Λ : Type} (d : ℝ) (f : X.Label → Λ) :
    (x.read (P := P) d f).slots = x.slots := rfl

theorem slots_prod (y : Bundle C Y) :
    (x.prod y).slots = x.slots.prod y.slots := SlotList.map_prod ..

theorem slots_pi {Z : ι → Shape g} (z : ∀ i, Bundle C (Z i)) :
    (pi z).slots = .pi (fun i => (z i).slots) := rfl

end Bundle

@[slot_simp] theorem SlotList.l_wrap (l : SlotList C.Key) : (l.wrap C).l = l := rfl

@[slot_simp] theorem Catalog.Fork.l_input {C : Catalog.{0,0} g} (f : C.Fork) :
    f.input.l = f.src := rfl

@[slot_simp] theorem Catalog.Slot.all_key (k : C.Key) (p : C.Key → Prop) :
    Catalog.Slot.All p (.key k) ↔ p k := .rfl

@[slot_simp] theorem Catalog.Slot.all_aux (a : C.Aux) (p : C.Key → Prop) :
    Catalog.Slot.All p (.aux a) := trivial

-- Check normalization
example (x : Bundle C X) (k : C.Key) :
    ((x.prod (.single C k)).proj (P := P) 0 1).slots.size = x.l.size + 1 := by
  simp only [slot_simp]

example (x : Bundle C X) (y : Bundle C Y) (f : C.Slot → ℝ) :
    (x.prod y).ctx.toSlotList.total f = x.slots.total f + y.slots.total f := by
  simp only [slot_simp]

end OAI.NumberTheory.EllipticRank.Gems

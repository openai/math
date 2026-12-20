module

public import OAI.NumberTheory.EllipticRank.Inv.API.Slots

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

namespace SlotList
variable {A B : Type*}

/-- Repeat l and append r. -/
@[implicit_reducible] def deck (k : ℕ) (l : SlotList A) (r : SlotList B) : SlotList (A ⊕ B) :=
  (pi fun _ : Fin k => l.map Sum.inl).prod (r.map Sum.inr)

variable {V : Type*} [AddCommMonoid V] (k : ℕ) (l : SlotList A) (r : SlotList B)

theorem size_deck : (deck k l r).size = k * l.size + r.size := by
  simp [deck,slot_simp]

theorem total_deck (f : A ⊕ B → V) :
    (deck k l r).total f = k • l.total (fun a => f (.inl a)) + r.total (fun b => f (.inr b)) := by
  simp [deck,slot_simp]

theorem all_deck (p : A ⊕ B → Prop)
    (a : l.All fun a => p (.inl a)) (b : r.All fun b => p (.inr b)) :
    (deck k l r).All p := by
  simp only [deck,slot_simp]; exact ⟨fun _ => a,b⟩

end SlotList
end OAI.NumberTheory.EllipticRank.Gems

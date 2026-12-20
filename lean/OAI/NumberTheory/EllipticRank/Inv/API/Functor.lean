module

public import OAI.NumberTheory.EllipticRank.Inv.API.Pile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

namespace Pile

/-- Forget starts/tests. -/
def bag : Pile α P →+ Multiset W where
  toFun := Quotient.lift (fun A => A.slots.bag) (fun _ _ h => Block.Same.bag h)
  map_zero' := SlotList.bag_nil
  map_add' x y := induction x fun A => induction y fun B => SlotList.bag_prod A.slots B.slots

@[simp] theorem bag_pile (A : Block α P) : bag A.pile = A.slots.bag := rfl

@[simp] theorem bag_out (x : Pile α P) : x.out.slots.bag = bag x := by
  rw [← bag_pile,pile_out]

end Pile

namespace Block

variable (ρ : Rename α β)

theorem map_prod (A B : Block α P) :
    Same ((A.prod B).map ρ) ((A.map ρ).prod (B.map ρ)) :=
  Same.of_eq
    ⟨Equiv.refl (A.c.I ⊕ B.c.I), Equiv.refl (A.c.Ω × B.c.Ω),
     by rintro (_|_) <;> rfl, by rintro (_|_) x <;> rfl⟩
    (fun _ => rfl) (Test.pull_id _).symm

theorem map_nil : Same ((nil : Block α P).map ρ) nil :=
  Same.of_eq
    ⟨Equiv.refl Empty,
      ⟨fun _ i => Empty.elim i, fun _ i => Empty.elim i,
       fun _ => funext fun i => Empty.elim i, fun _ => funext fun i => Empty.elim i⟩,
      fun i => Empty.elim i, fun i => Empty.elim i⟩
    (fun i => Empty.elim i) rfl

end Block

namespace Pile

/-- Renaming acts additively on piles. -/
def map (ρ : Rename α β) : Pile α P →+ Pile β P where
  toFun := Quotient.lift (fun A => (A.map ρ).pile)
    (fun _ _ h => Block.pile_eq.mpr (Block.Same.map h ρ))
  map_zero' := Block.pile_eq.mpr (Block.map_nil ρ)
  map_add' x y := induction x fun A => induction y fun B =>
    Block.pile_eq.mpr (Block.map_prod ρ A B)

@[simp] theorem bag_map (ρ : Rename α β) (x : Pile α P) :
    bag (map ρ x) = (bag x).map ρ.slot :=
  induction x fun A => A.slots.bag_map _

end Pile

namespace Block

@[simp] theorem map_pile (ρ : Rename α β) (A : Block α P) :
    (A.map ρ).pile = Pile.map ρ A.pile := rfl

theorem map_pi (ρ : Rename α β) [Fintype ι] (A : ι → Block α P) :
    Same ((pi A).map ρ) (pi (fun i => (A i).map ρ)) := by
  rw [← pile_eq]
  simp

end Block

end OAI.NumberTheory.EllipticRank.Gems

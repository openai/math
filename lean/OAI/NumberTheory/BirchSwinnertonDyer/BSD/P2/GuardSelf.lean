module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable {ps qs : List (Cut T)} {d : T} {b : ℤ} {R S : ChDiagram T C}
variable {g : Cut T}

/-- Every cut guards its own singleton slot. -/
theorem IsGuard.self (R : ChDiagram T C) (g : Cut T) : IsGuard R [g] g := by
  intro d n; exact ((Slot.oneNull g R (homOfLE (le_add_of_nonneg_right (a := d) g.property)) (by simp)).homologyMap_eq n).trans (HomologicalComplex.homologyMap_zero ..)

theorem IsGuard.cons_self (R : ChDiagram T C) (g : Cut T) (ps : List (Cut T)) :
    IsGuard R (g::ps) g :=
  (IsGuard.self (KSlot R ps) g).of_slot_rel (.iso (KSlot.append R [g] ps).symm)

theorem IsGuard.of_mem (hp : g ∈ ps) :
    IsGuard R ps g := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
  exact (IsGuard.cons_self R g _).perm List.perm_middle.symm

theorem SlotAcyclic.of_refine (h : SlotAcyclic R ps)
    (f : ∀ p ∈ ps, ∃ q ∈ qs, q ≤ p) :
    SlotAcyclic R qs := by
  have s := h.subperm (List.sublist_append_left ps qs).subperm
  clear h
  induction ps with
  | nil => exact s
  | cons p ps ih =>
    obtain ⟨q,hq,l⟩ := f p List.mem_cons_self
    exact ih (fun x hx => f x (List.mem_cons_of_mem _ hx))
      (((IsGuard.of_mem (List.mem_append_right ps hq)).mono l).acyclic s)

theorem SlotAcyclic.subset (h : SlotAcyclic R ps) (f : ps ⊆ qs) :
    SlotAcyclic R qs :=
  h.of_refine (fun _ hp => ⟨_,f hp,le_rfl⟩)
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

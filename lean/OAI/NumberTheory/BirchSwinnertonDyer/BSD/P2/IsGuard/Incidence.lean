module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound

/-! Grow a guard incidence when growing a cut (at additive cost). -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P2.IsGuard
open SharedCat
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C] {R : ChDiagram T C}
variable {p q g : Cut T} {ps : List (Cut T)}

private abbrev I := (Finset (Fin 1))ᵒᵈ

private abbrev edges (p : Cut T) : T ⥤ (I ⥤ T) := (slotFormal [p]).shifts

private lemma compare {x y : T} (a : x ≤ y) (b : x-p.val ≤ y-q.val) :
    Nonempty ((edges p).obj x ⟶ (edges q).obj y) := by
  refine ⟨{ app := fun i => homOfLE ?_ }⟩
  change x + -(∑ j ∈ OrderDual.ofDual i, ([p].get j).val) ≤
    y + -(∑ j ∈ OrderDual.ofDual i, ([q].get j).val)
  have t : ∀ s : Finset (Fin 1), s = ∅ ∨ s = {0} := by decide
  rcases t (OrderDual.ofDual i) with e|e
  · simpa [e]
  · rw [e,Finset.sum_singleton,Finset.sum_singleton]
    rw [←sub_eq_add_neg, ←sub_eq_add_neg]
    exact b

theorem grow_single (h : IsGuard R [p] g) (s) : IsGuard R [p+s] (g+s) := by
  intro d n
  -- Factor [d−(p+s),d] → [d+g−p,d+g+s]
  -- through [d−p,d] → [d+g−p,d+g].
  let F : (I ⥤ T) ⥤ C := cohom ((Functor.whiskeringRight I T _).obj R ⋙
    (cubeLess (Fin 1)).dual.totalFunctor) n
  let a := homOfLE (show d ≤ d + g.val from le_add_of_nonneg_right g.property)
  let b := homOfLE (show d ≤ d + (g+s).val from le_add_of_nonneg_right (g+s).property)
  have hz : F.map ((edges p).map a) = 0 := h d n
  obtain ⟨i⟩ := compare (p := p+s) (q := p) (le_refl d)
    (sub_le_sub_left (le_add_of_nonneg_right s.property) _)
  have le : d + g.val ≤ d + (g+s).val :=
    add_le_add_right (le_add_of_nonneg_right s.property) d
  have le' : d + g.val - p.val ≤ d + (g.val+s.val) - (p.val+s.val) := by
    rw [←add_assoc,add_sub_add_right_eq_sub]
  obtain ⟨j⟩ := compare (p := p) (q := p+s) le le'
  change F.map ((edges (p+s)).map b) = 0
  rw [Subsingleton.elim ((edges (p+s)).map b) (i ≫ (edges p).map a ≫ j),
    F.map_comp, F.map_comp, hz, zero_comp, comp_zero]

theorem grow (h : IsGuard R (p::ps) g) (s) : IsGuard R ((p+s)::ps) (g+s) := by
  have h' : IsGuard (KSlot R ps) [p] g := h.of_slot_rel (.iso (KSlot.append R [p] ps))
  exact (h'.grow_single s).of_slot_rel (.iso (KSlot.append R [p+s] ps).symm)

theorem grow_pair (h : IsGuard R (p::q::ps) g) (s t) :
    IsGuard R ((p+s)::(q+t)::ps) (g+s+t) :=
  (((h.grow s).perm (.swap ..)).grow t).perm (.swap ..)

end BSD.P2.IsGuard

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# Large zones
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
open Cardinal
open scoped Pointwise

/-- A zone has more than a continuum of wires of each type. -/
def Zone (z : Set Wire) : Prop :=
  ∀ i : Tag, 𝔠 < #{w : Copy | (⟨i,w⟩ : Wire) ∈ z}

private def fiber (z : Set Wire) (i : Tag) : Set Copy :=
  {w : Copy | ⟨i,w⟩ ∈ z}

variable {z z' s t : Set Wire}

theorem Zone.mono (hz : Zone z) (h : z ⊆ z') : Zone z' :=
  fun i => (hz i).trans_le (mk_le_mk_of_subset (by exact fun _ hw => h hw))

private theorem fiber_local (hs : Local s) (i : Tag) : #(fiber s i) ≤ 𝔠 := by
  apply le_trans _ hs
  refine mk_le_of_injective (f := fun w => ⟨⟨i,w.1⟩, w.2⟩) ?_
  exact fun _ _ e => Subtype.ext (congrArg (fun t : s => t.val.copy) e)

theorem Zone.diff (hz : Zone z) (hs : Local s) : Zone (z \ s) := by
  intro i
  by_contra! h
  refine (hz i).not_ge ?_
  have sub : fiber z i ⊆ fiber (z \ s) i ∪ fiber s i := by
    intro w hw; by_cases h : w ∈ fiber s i
    · exact .inr h
    · exact .inl ⟨hw,h⟩
  apply le_trans ((mk_le_mk_of_subset sub).trans (mk_union_le ..))
  exact le_trans (add_le_add h (fiber_local hs i)) (add_eq_self aleph0_le_continuum).le

private theorem exists_bizone : ∃ z : Set Wire, Zone z ∧ Zone zᶜ := by
  have big : 𝔠 < #Copy := by unfold Copy; rw [mk_set, mk_real]; exact cantor _
  have h : #(Copy ⊕ Copy) ≤ #Copy := by
    rw [mk_sum, lift_id, add_eq_self (aleph0_le_continuum.trans big.le)]
  obtain ⟨e⟩ := (le_def ..).mp h
  refine ⟨{w | ∃ x, e (.inl x) = w.copy}, ?_, ?_⟩
  · intro i
    refine big.trans_le (mk_le_of_injective (f := fun w => ⟨e (.inl w), w, rfl⟩) ?_)
    exact fun _ _ h => Sum.inl.inj (e.injective (congrArg Subtype.val h))
  · intro i
    have d (w : Copy) : ¬ ∃ x, e (.inl x) = e (.inr w) := by
      rintro ⟨x,h⟩; cases e.injective h
    refine big.trans_le (mk_le_of_injective (f := fun w => ⟨e (.inr w), d w⟩) ?_)
    exact fun _ _ h => Sum.inr.inj (e.injective (congrArg Subtype.val h))

theorem exists_zone (hs : Local s) (ht : Local t) (h : Disjoint s t) :
    ∃ z, Zone z ∧ Zone zᶜ ∧ s ⊆ z ∧ t ⊆ zᶜ := by
  obtain ⟨z,hz,hc⟩ := exists_bizone
  refine ⟨z \ t ∪ s,(hz.diff ht).mono Set.subset_union_left, (hc.diff hs).mono ?_,
    Set.subset_union_right, ?_⟩
  · rintro w ⟨a,b⟩ (⟨c,-⟩|c)
    exacts [a c, b c]
  · rintro w hw (hz|hz)
    exacts [hz.2 hw, Set.disjoint_left.mp h hz hw]

private theorem fiber_move (A B F : Set Copy) (h : #A ≤ #B)
    (hab : Disjoint A B) (hfa : Disjoint F A) (hfb : Disjoint F B) :
    ∃ e : Equiv.Perm Copy, (∀ w ∈ F, e w = w) ∧ ∀ w ∈ A, e w ∈ B := by
  classical
  obtain ⟨i⟩ := (le_def ..).mp h
  let d : A ⊕ A → Copy := Sum.elim Subtype.val (fun w => (i w).val)
  have ne (x y : A) : x.val ≠ (i y).val := by
    intro h
    exact Set.disjoint_left.mp hab x.property (h.symm ▸ (i y).property)
  have inj : Function.Injective d := by
    rintro (x|x) (y|y) hx
    · exact congrArg _ (Subtype.ext hx)
    · exact (ne _ _ hx).elim
    · exact (ne _ _ hx.symm).elim
    · exact congrArg _ (i.injective (Subtype.ext hx))
  let k := Equiv.ofInjective d inj
  let sw : Equiv.Perm (A ⊕ A) := Equiv.sumComm A A
  refine ⟨sw.extendDomain k, ?_, ?_⟩
  · intro w hw
    apply Equiv.Perm.extendDomain_apply_not_subtype
    rintro ⟨x|x,rfl⟩
    exacts [Set.disjoint_left.mp hfa hw x.property, Set.disjoint_left.mp hfb hw (i x).property]
  · intro w hw
    change sw.extendDomain k (k (.inl ⟨w,hw⟩)) ∈ B
    rw [Equiv.Perm.extendDomain_apply_image]
    exact (i ⟨w,hw⟩).property

theorem Zone.can_move (hz : Zone z) (hs : Local s) (ht : Local t) (hsz : s ⊆ z) :
    ∃ g : Sym, (∀ w ∈ s, g • w = w) ∧ g • t ⊆ z := by
  have h (i : Tag) : ∃ e : Equiv.Perm Copy,
      (∀ w ∈ fiber s i, e w = w) ∧ ∀ w ∈ fiber t i, e w ∈ fiber z i := by
    obtain ⟨e,a,b⟩ := fiber_move (fiber t i \ fiber s i) (fiber ((z \ s) \ t) i) (fiber s i)
      (le_trans (mk_le_mk_of_subset Set.sdiff_subset)
        ((fiber_local ht i).trans (((hz.diff hs).diff ht) i).le))
      (Set.disjoint_left.mpr fun _ h k => k.2 h.1)
      (Set.disjoint_left.mpr fun _ h k => k.2 h)
      (Set.disjoint_left.mpr fun _ h k => k.1.2 h)
    refine ⟨e,a,?_⟩
    intro w hw
    by_cases hw' : w ∈ fiber s i
    · rw [a _ hw']; exact hsz hw'
    · exact (b w ⟨hw,hw'⟩).1.1
  choose g hg using h
  refine ⟨g,?_,?_⟩
  · rintro ⟨i,w⟩ hw
    exact congrArg (Wire.mk i) ((hg i).1 _ hw)
  · rintro _ ⟨⟨i,w⟩, hw, rfl⟩
    exact (hg i).2 _ hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Negative

/-!
# The ribbon shape of the insertion cube
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet
open SharedCat Stars P4 Common

variable {C : Context} (D : Sheet C) {J : Finset ℝ}
variable (e : Insertion (Valid C) J)

/-- The ribbon insertion cube. -/
@[instance_reducible] def flush (s : Subsets J) := D.ribbon (e.stars.obj s).val

lemma flush_valid (s) : (D.flush e s).Valid C :=
  D.valid (e.stars.obj s).property

lemma flush_leaf (s) (i) :
    i ∈ (D.flush e s).leaves ↔ e.base.Leaf i ∨ i ∈ s.val := by
  rw [Ribbon.mem_leaves]
  change (e.base.put _ _).Leaf i ↔ _
  rw [Aster.Leaf,Aster.mem_put,Aster.put_root,and_comm,and_or_left]
  exact or_congr and_comm (and_iff_right_of_imp fun hi eq =>
    Finset.disjoint_left.mp e.disjoint (eq ▸ e.base.root_mem) (s.property hi))

lemma flush_spoke (s) (i) :
    (D.flush e s).star.spoke i =
      if i ∈ s.val then e.w i else e.base.wind i :=
  e.base.put_wind ..
lemma flush_retains {s t : Subsets J} (l : s ≤ t) (i)
    (hi : i ∈ (D.flush e s).leaves) :
    (D.flush e t).star.spoke i = (D.flush e s).star.spoke i := by
  rw [D.flush_spoke,D.flush_spoke]
  rcases (D.flush_leaf e s i).mp hi with a | a
  · have n : i ∉ t.val := fun b =>
      Finset.disjoint_left.mp e.disjoint a.1 (t.property b)
    rw [ite_eq_right n,ite_eq_right (fun b => n (l b))]
  · rw [ite_eq_left (l a),ite_eq_left a]

lemma bloom : Ribbon.Bloom (D.flush e) id where
  inj := Set.injOn_id _
  trim s t l := by
    rw [Set.image_id]
    refine
      { root := rfl
        coeff := rfl
        base := rfl
        scale := rfl
        mem := ?_
        spoke_le := fun i hi => (D.flush_retains e l i hi).le
        spoke := fun i hi _ => D.flush_retains e l i hi }
    intro i
    rw [D.flush_leaf,D.flush_leaf,or_assoc]
    exact or_congr Iff.rfl ⟨fun a => or_iff_not_imp_left.mpr fun b => ⟨a,b⟩,
      fun h => h.elim (fun a => l a) And.left⟩
  fresh i hi := by
    rw [D.flush_leaf]
    exact not_or.mpr ⟨fun h => Finset.disjoint_left.mp e.disjoint h.1 hi,
      Finset.notMem_empty i⟩

lemma negative (h : Plump D.width e) : Ribbon.Negative (D.flush e) id where
  toBloom := D.bloom e
  gap i hi := by erw [D.flush_spoke,ite_eq_left hi]; exact h i hi


end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer

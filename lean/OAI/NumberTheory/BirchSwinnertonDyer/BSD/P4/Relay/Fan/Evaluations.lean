module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Layout

/-! # Evaluation of elementary fans -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan

open CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Preadditive C] (R : Packet C)
variable {I J : Face} {j : ℕ}

@[reassoc] lemma eval_root (f : Fan I J) (j : J) :
    f.eval R ≫ R.root J j = ∑ i : I, f.atRoot R i j := by
  rw [eval, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · exact atRoot_root ..
  · intro k _ ne
    rw [← atRoot_root R f i k, Category.assoc,
      R.root_root_zero (fun e => ne (Subtype.ext e)), comp_zero]
  · simp

lemma eval_eq (f : Fan I J) {g : R.X I ⟶ R.X J}
    (left : R.unit I ≫ g = g) (right : g ≫ R.unit J = g)
    (eq : ∀ i k, f.atRoot R i k = R.root I i ≫ g ≫ R.root J k) :
    f.eval R = g := by
  refine R.ext_src R.void (unit_eval ..) left fun i hi => ?_
  refine R.ext_dst R.void (by rw [Category.assoc,eval_unit])
    (by rw [Category.assoc,right]) fun k hk => ?_
  rw [Category.assoc,Category.assoc]
  exact (project R f ⟨i,hi⟩ ⟨k,hk⟩).trans (eq _ _)


lemma eval_unitFan (I : Face) : (unit I).eval R = R.unit I := by
  refine eval_eq R _ (R.unit_idem I) (R.unit_idem I) (fun i k => ?_)
  rw [R.unit_root,atRoot,entry,unit]
  split
  · subst k
    rw [R.root_idem]
    exact Expr.eval_one ..
  · next ne => rw [Expr.eval_zero, R.root_root_zero (fun e => ne (Subtype.ext e))]

lemma eval_leaf (e : Adds j I J) : (leaf e).eval R = R.leaf e := by
  refine eval_eq R _ (R.unit_leaf e) (R.leaf_unit e) (fun i k => ?_)
  rw [atRoot,entry,leaf]
  split
  · next eq =>
      rw [Expr.eval_single,R.leaf_root e (show k.val ∈ I by rw [← eq]; exact i.2)]
      rfl
  · next ne =>
      rw [Expr.eval_zero, R.root_leaf_assoc _ i.2, R.root_root_zero ne, comp_zero]

lemma eval_rm (e : Adds j I J) : (rm e).eval R = R.rm e := by
  refine eval_eq R _ (R.unit_rm e) (R.rm_unit e) (fun i k => ?_)
  rw [atRoot,entry,rm]
  split
  · exact Expr.eval_single ..
  · next ne =>
      rw [Expr.eval_zero, ← R.root_rm _ k.2, R.root_root_zero_assoc ne, zero_comp]


lemma eval_swap (e : Adds j I J) : (swap e).eval R = R.swap e := by
  refine eval_eq R _ (R.unit_swap e) (R.swap_unit e) (fun i k => ?_)
  rw [Ops.swap, Category.assoc, atRoot,entry,swap]
  split
  · subst j
    rw [Expr.eval_single, R.root_idem]
    rfl
  · next ne => rw [Expr.eval_zero, R.root_root_zero ne, comp_zero, comp_zero]

lemma eval_ins (e : Adds j I J) : (ins e).eval R = R.ins e := by
  rw [ins,eval_add,eval_leaf,eval_swap,← R.ins_eq]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan

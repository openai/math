module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ample

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable {W : WX C} {ps : List (Cut W.T)} {V : Primary} {x y : W.I} {c d : ℝ}

namespace Invoice
variable (j : W.Invoice ps V x y c d) (r : W.Rear)

theorem nonempty (hx : W.Tagged ps x c) (hy : W.Tagged ps y d) (n : x ≠ y) (V : Primary) :
    Nonempty (W.Invoice ps V x y c d) := by
  exact nonemptyImpl hx hy n V

theorem bound : j.Bound := by
  exact j.restricts.2

theorem invertible_fee {w} (hw : W.Valid w) :
    ((Sat.id (W.stage (.rat _) ps w)).relax j.nonneg).IsInvertible := by
  exact j.invertible_feeImpl hw

theorem invertible_total (h : j.Bound) : (j.total r h).IsInvertible := by
  exact j.invertible_totalImpl r h

/-- Horizontal movement. -/
def move :
    W.stage (.rat _) ps (r.voice V x c) ⟶
      W.stage (.rat _) ps (r.voice V y d) :=
  (((j.transfer r j.bound).comp (j.invertible_total r j.bound).inverse).relax
    (add_neg_cancel _).le).nat


private lemma cancel {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] {X Y Z : T ⥤ C} {d : T} (f : Sat X Z d) (g : Sat Y Z d) (h : g.IsInvertible) :
    g.prepend ((f.comp h.inverse).relax (add_neg_cancel _).le).nat = f := by
  refine Sat.ext fun a b e => ?_
  rw [Sat.prepend_app,Sat.nat_app,Sat.relax_app,
    f.comp_app _ le_rfl (by simp), Category.assoc,h.inverse_app]
  simp

theorem paid :
    (j.total r j.bound).prepend (j.move r) = j.transfer r j.bound :=
  cancel _ _ _

end Invoice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

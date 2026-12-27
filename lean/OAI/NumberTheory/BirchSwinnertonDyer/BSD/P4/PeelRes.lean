module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Peel.PeelResImpl

/-!
# Spectators for restriction
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory

namespace TCell

lemma Refines.attach {x y x' y' : TCell} (hx : x.Refines x') (hy : y.Refines y') (r : Pole) :
    (x.attach r y).Refines (x'.attach r y') := by
  have e (a b : TT ℝ) : a.boxplus r b = a + b - LegTwist.base r :=
    LegTwist.ext rfl (sub_zero _).symm
  refine ⟨hx.w,?_,fun p hp => ?_⟩
  · rw [attach_d,attach_d,e,e]
    exact sub_le_sub (add_le_add hx.d hy.d) le_rfl
  rcases Multiset.mem_add.mp hp with hp | hp
  · obtain ⟨q,hq,d⟩ := hx.ps p hp
    refine ⟨q,Multiset.mem_add.mpr (.inl hq),?_⟩
    rw [attach_d,attach_d,e,e,sub_right_comm,← sub_add_eq_add_sub]
    conv_rhs => rw [sub_right_comm,← sub_add_eq_add_sub]
    exact sub_le_sub (add_le_add d hy.d) le_rfl
  · obtain ⟨q,hq,d⟩ := hy.ps p hp
    refine ⟨q,Multiset.mem_add.mpr (.inr hq),?_⟩
    rw [attach_d,attach_d,e,e,sub_right_comm,add_sub_assoc]
    conv_rhs => rw [sub_right_comm,add_sub_assoc]
    exact sub_le_sub (add_le_add hx.d d) le_rfl

end TCell

namespace Dress.Peel

variable {C : Context} {X Y Z X' Y' Z' : Dress C}
variable (h : Peel X Y Z) (k : Peel X' Y' Z')

include h k in
lemma refines (hx : X.cell.Refines X'.cell) (hy : Y.cell.Refines Y'.cell) :
    Z.cell.Refines Z'.cell := by
  rw [h.cell,k.cell]; exact hx.attach hy _

include h k in
lemma res (hx : X.cell.Refines X'.cell) (hy : Y.cell.Refines Y'.cell)
    (d : Disjoint (X.support ∪ X'.support) (Y.support ∪ Y'.support)) :
    Z.res Z' = (peel X Y Z).map (peel X' Y' Z') (X.res X') (Y.res Y') := by
  exact h.res_impl k hx hy (h.refines k hx hy) d

include h

lemma res_left (k : Peel X' Y Z') (hx : X.cell.Refines X'.cell) :
    Z.res Z' = (peel X Y Z).map (peel X' Y Z') (X.res X') (𝟙 _) := by
  rw [← h.y.res_id]
  exact h.res k hx (.refl _) (by rw [Set.union_self]; exact h.disjoint.union_left k.disjoint)

lemma res_right (k : Peel X Y' Z') (hy : Y.cell.Refines Y'.cell) :
    Z.res Z' = (peel X Y Z).map (peel X Y' Z') (𝟙 _) (Y.res Y') := by
  rw [← h.x.res_id]
  exact h.res k (.refl _) hy (by rw [Set.union_self]; exact h.disjoint.union_right k.disjoint)

end Dress.Peel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

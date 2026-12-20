module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Printed
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Reflect
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps

/-!
# Strict tensor wall laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP Finset

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Press

local notation "D" => WallDom.rat

variable {C : Sheet} [C.Length] [C.Tensor] {b : Blocks}
  {M : Meter W} [Monoid M.S.Lane] {d : State W P E} {q : Braid M.S}
  {r : Rep M.Q C} {F : C.Map (W.R P)}
  (h : Press b d q r F) {s t : Finset ℕ} {A B : HMat ℕ} {p : Wall ℤ}

private theorem id_on {C : Sheet} (X : C.Ob) : X.id :ₒ X ⟶ X := ⟨rfl,rfl⟩

variable [F.Total] [F.PP] [F.LengthPreserving] [C.Ranked]
local notation "a₀" => W.ract P

theorem Y_d_right (hs : ↑s ⊆ b.pool) (ht : ↑t ⊆ b.pool) (disj : Disjoint s t)
    (hA : (D s).Valid A) (hB : (D t).Valid B) (hp : (D t).Step p) :
    (h.Y.X s A).id * h.Y.d t p B = h.Y.d (s ∪ t) p (A+B) := by
  have := F.reflects_of_length
  have v := valid_union hA hB
  have w : (D (s ∪ t)).Step p := hp.mono subset_union_right
  have sub := union_sub hs ht
  have l := (id_on (h.Y.X s A)).mul (h.Y_on ht hB hp)
  rw [h.Y_prod hs ht disj hA hB,h.Y_prod hs ht disj hA (hB.step hp), ← add_assoc] at l
  refine (F.arr_injT (l.par (h.Y_on sub v w))).mp ?_
  rw [h.eval_d sub v w,Y_X,h.eval_d_left ht hB hp]
  change d.arrow (.wall (p.ren (h.stencil s A).arity.up))
    ((h.stencil s A).stack (offset t B)) ⋆[a₀] (M.coeff.ob 1).id = _
  rw [h.coeff.one,Ob.id_one,(a₀).unit_arr,h.stencil_stack hs ht disj hA hB,
    h.stencil_arity hs hA,Wall.ren_congr hp.1.1 (Grid.floorArity_up (ht.trans h.base) disj),
    Wall.ren_id]

set_option maxHeartbeats 800000 in
theorem Y_swap (hs : ↑s ⊆ b.pool) (ht : ↑t ⊆ b.pool) (disj : Disjoint s t)
    (hA : (D s).Valid A) (hB : (D t).Valid B) :
    (h.Y.X s A).swap (h.Y.X t B) = (h.Y.X (s ∪ t) (A+B)).id := by
  have := F.reflects_of_length
  have v := valid_union hA hB
  have l := Ob.swap_on (h.Y.X s A) (h.Y.X t B)
  rw [h.Y_prod hs ht disj hA hB,h.Y_prod ht hs disj.symm hB hA, union_comm t,add_comm B] at l
  refine (F.arr_injT (l.par (id_on _))).mp ?_
  rw [F.arr_idT,h.eval_X (union_sub hs ht) v,Y_X,Y_X,← h.strict.swap,h.eval.arr]
  change d.perm ((h.stencil s A).arity.braid (h.stencil t B).arity)
    ((h.stencil s A).stack (h.stencil t B).dev) ⋆[a₀] M.coeff.arr (q.swap 1 1) = _
  rw [h.coeff.swap,h.coeff.one,Ob.swap_one_left,Ob.id_one,(a₀).unit_arr,
    h.stencil_dev ht hB,h.stencil_stack hs ht disj hA hB,
    h.stencil_arity hs hA,h.stencil_arity ht hB,
    Grid.floorArity_braid (hs.trans h.base) (ht.trans h.base) disj,
    h.valid.one (offset_width v)]

theorem Y_d_left (hs : ↑s ⊆ b.pool) (ht : ↑t ⊆ b.pool) (disj : Disjoint s t)
    (hA : (D s).Valid A) (hB : (D t).Valid B) (hp : (D s).Step p) :
    h.Y.d s p A * (h.Y.X t B).id = h.Y.d (s ∪ t) p (A+B) := by
  have v := h.Y_on hs hA hp
  have l := v.mul (id_on (h.Y.X t B))
  have k := h.Y_on (union_sub hs ht) (valid_union hA hB) (hp.mono subset_union_left)
  rw [h.Y_prod hs ht disj (hA.step hp) hB] at l
  have e := Ob.swap_nat_on v (id_on (h.Y.X t B))
  rw [h.Y_swap hs ht disj hA hB,h.Y_swap hs ht disj (hA.step hp) hB,
    h.Y_d_right ht hs disj.symm hB hA hp,union_comm t,add_comm B,
    Arr.id_comp l.tgt,Arr.comp_id k.src] at e
  exact e

theorem Y_coherent : h.Y.Coherent b.pool D where
  on hs ht disj hA hB := by rw [h.Y_prod hs ht disj hA hB,Y_mul]; exact id_on _
  iso _ _ _ _ _ := by rw [Y_mul]; exact Ob.iso_id _
  mul_unit _ _ := by rw [Y_mul,union_empty,add_zero]
  assoc hs ht hu ds dt du hA hB hC := by
    have d₁ := disjoint_union_left.mpr ⟨dt,du⟩
    have d₂ := disjoint_union_right.mpr ⟨ds,dt⟩
    rw [Y_mul,Y_mul,Y_mul,Y_mul,← Ob.id_mul,← Ob.id_mul,
      h.Y_prod (union_sub hs ht) hu d₁ (valid_union hA hB) hC,
      h.Y_prod hs (union_sub ht hu) d₂ hA (valid_union hB hC),
      union_assoc,add_assoc]
  d_left {s t A B p} hs ht disj hA hB hp := by
    have l := h.Y_on (union_sub hs ht) (valid_union hA hB) (hp.mono subset_union_left)
    rw [Y_mul,Y_mul,h.Y_d_left hs ht disj hA hB hp,add_right_comm A,
      Arr.id_comp l.tgt,Arr.comp_id l.src]
  d_right hs ht disj hA hB hp := by
    have l := h.Y_on (union_sub hs ht) (valid_union hA hB) (hp.mono subset_union_right)
    rw [Y_mul,Y_mul,h.Y_d_right hs ht disj hA hB hp,← add_assoc,
      Arr.id_comp l.tgt,Arr.comp_id l.src]
  unit := h.Y_unit
  comm hs ht disj hA hB := by
    rw [Y_mul,Y_mul,h.Y_swap hs ht disj hA hB,union_comm,add_comm]
    exact Arr.id_comp rfl

theorem wall (hs : ↑s ⊆ b.pool) :
    (h.Y.wall s).IsRat s 1 ∧ (h.Y.wall s).Triangle s := by
  have := F.reflects_of_length
  have t : (h.Y.wall s).Typed (D s) := ⟨h.Y_on hs⟩
  have e : (d.window s).toWallRep.Agree (D s) ((h.Y.wall s).map F) :=
    ⟨fun hA => (h.eval_X hs hA).symm,fun hA hp => (h.eval_d hs hA hp).symm⟩
  have std := (h.valid.basic s).wall
  exact ⟨WallRep.isStd_of_map F t (e.isStd std),
    WallRep.triangle_of_map F t
      ((e.iso std.laws.typed).triangle (t.map F) (h.valid.triangle s))⟩

theorem Y_std : h.Y.IsStd b.pool false :=
  ⟨h.Y_coherent,fun hs => (h.wall hs).1⟩

theorem Y_triangle : h.Y.Triangle b.pool := by
  intro i j hi hj ne
  have s : (↑({i,j} : Finset ℕ) : Set ℕ) ⊆ b.pool := by simp [Set.insert_subset_iff,hi,hj]
  exact (h.wall s).2 (by simp) (by simp) ne

end Press
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer

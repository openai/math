module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Press
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Offset
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Tensor wall representation in the strict synthetic category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Press

local notation "D" => WallDom.rat

variable {C : Sheet} [C.Length] [C.Tensor] {b : Blocks}
  {M : Meter W} [Monoid M.S.Lane] {d : State W P E} {q : Braid M.S}
  {r : Rep M.Q C} {F : C.Map (W.R P)}
  (h : Press b d q r F) {s t : Finset ℕ} {A B : HMat ℕ} {p : Wall ℤ}

open Classical in
/-- Lane for a window width. -/
def stencil (h : Press b d q r F) (s : Finset ℕ) (A : HMat ℕ) : Lane M.g :=
  if hs : (↑s : Set ℕ) ⊆ b.pool ∧ (D s).Valid A then
    ⟨M.g.floorArity s,offset s A,offset_width hs.2,by
      rw [Grid.floorArity_axes (hs.1.trans h.base)]
      exact offset_on hs.2⟩
  else 1

abbrev strand (s : Finset ℕ) (A : HMat ℕ) : M.Q.Lane :=
  (h.stencil s A,1)

theorem stencil_dev (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) :
    (h.stencil s A).dev = offset s A := by rw [stencil,dite_eq_left ⟨hs,hA⟩]

theorem stencil_arity (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) :
    (h.stencil s A).arity = M.g.floorArity s := by rw [stencil,dite_eq_left ⟨hs,hA⟩]

omit h in
theorem union_sub {s t : Finset ℕ} {P : Set ℕ} (hs : ↑s ⊆ P) (ht : ↑t ⊆ P) :
    (↑(s ∪ t) : Set ℕ) ⊆ P := by simpa using Set.union_subset hs ht

theorem stencil_stack (hs : ↑s ⊆ b.pool) (ht : ↑t ⊆ b.pool) (disj : Disjoint s t)
    (hA : (D s).Valid A) (hB : (D t).Valid B) :
    (h.stencil s A).stack (offset t B) = offset (s ∪ t) (A+B) := by
  have e := (offset_on hB).ren_congr (Grid.floorArity_up (ht.trans h.base) disj)
  rw [Lane.stack,h.stencil_dev hs hA,h.stencil_arity hs hA,e,HMat.ren_id,offset_union disj]

theorem strand_mul (hs : ↑s ⊆ b.pool) (ht : ↑t ⊆ b.pool) (disj : Disjoint s t)
    (hA : (D s).Valid A) (hB : (D t).Valid B) :
    h.strand s A * h.strand t B = h.strand (s ∪ t) (A+B) := by
  have sub := union_sub hs ht
  have v := valid_union hA hB
  refine Prod.ext (show h.stencil s A * h.stencil t B = _ from Lane.ext ?_ ?_) (mul_one _)
  · rw [Lane.arity_mul,h.stencil_arity hs hA,h.stencil_arity ht hB,
      h.stencil_arity sub v,Grid.floorArity_union disj]
  · rw [Lane.dev_mul,h.stencil_dev ht hB,h.stencil_dev sub v]
    exact h.stencil_stack hs ht disj hA hB

theorem strand_unit : h.strand ∅ 0 = 1 := by
  have sub : (↑(∅ : Finset ℕ) : Set ℕ) ⊆ b.pool := by simp
  have v := WallDom.valid_zero ∅ false
  refine Prod.ext (show h.stencil ∅ 0 = 1 from Lane.ext ?_ ?_) rfl
  · rw [h.stencil_arity sub v,Grid.floorArity_empty,Lane.arity_one]
  · rw [h.stencil_dev sub v,offset_empty,Lane.dev_one]

def edge (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) (hp : (D s).Step p) :
    M.Q.Edge (h.strand s A) (h.strand s (A+p.wt)) :=
  ((show Lane.Edge (h.stencil s A) (h.stencil s (A+p.wt)) from {
    atom := .wall p
    valid := allowed_of_step hp
    support := by
      rw [h.stencil_arity hs hA, Grid.floorArity_axes (hs.trans h.base)]
      exact hp.1.1
    arity := by rw [h.stencil_arity hs hA,h.stencil_arity hs (hA.step hp)]
    go := by rw [Atom.go_wall,h.stencil_dev hs hA,h.stencil_dev hs (hA.step hp),offset_add] }),
   (h.ids 1).choose)

open Classical in
def Y : TensorWalls C where
  wall s := {
    X A := r.ob (h.strand s A)
    d p A :=
      if hs : (↑s : Set ℕ) ⊆ b.pool ∧ (D s).Valid A ∧ (D s).Step p then
        r.arr (h.edge hs.1 hs.2.1 hs.2.2)
      else (r.ob (h.strand s A)).id }
  mul s t A B := (r.ob (h.strand (s ∪ t) (A+B))).id

theorem Y_mul (s t A B) :
    h.Y.mul s t A B = (h.Y.X (s ∪ t) (A+B)).id := rfl

theorem Y_X (s A) : h.Y.X s A = r.ob (h.strand s A) := rfl

theorem Y_d (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) (hp : (D s).Step p) :
    h.Y.d s p A = r.arr (h.edge hs hA hp) := dite_eq_left ⟨hs,hA,hp⟩

theorem Y_on (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) (hp : (D s).Step p) :
    h.Y.d s p A :ₒ h.Y.X s A ⟶ h.Y.X s (A+p.wt) := by
  rw [h.Y_d hs hA hp]
  exact h.free.valid _

theorem Y_prod (hs : ↑s ⊆ b.pool) (ht : ↑t ⊆ b.pool) (disj : Disjoint s t)
    (hA : (D s).Valid A) (hB : (D t).Valid B) :
    h.Y.X s A * h.Y.X t B = h.Y.X (s ∪ t) (A+B) := by
  rw [Y_X,Y_X,Y_X,← h.strict.mul,h.strand_mul hs ht disj hA hB]

theorem Y_unit : h.Y.X ∅ 0 = 1 := by rw [Y_X,strand_unit,h.strict.one]

local notation "a₀" => W.ract P

theorem eval_X (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) :
    F.ob (h.Y.X s A) = d.ob (offset s A) := by
  rw [Y_X,h.eval.ob]
  change d.ob (h.stencil s A).dev ⋆[a₀] M.coeff.ob 1 = _
  rw [h.coeff.one,(a₀).unit_ob,h.stencil_dev hs hA]

theorem edge_coeff (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) (hp : (D s).Step p) :
    M.coeff.arr (h.edge hs hA hp).2 = 1 := by
  refine (h.ids 1).choose_spec.trans ?_
  rw [h.coeff.one,Ob.id_one]

theorem eval_d (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) (hp : (D s).Step p) :
    F.arr (h.Y.d s p A) = d.arrow (.wall p) (offset s A) := by
  rw [h.Y_d hs hA hp,h.eval.arr]
  change d.arrow _ (h.stencil s A).dev ⋆[a₀] M.coeff.arr (h.edge hs hA hp).2 = _
  rw [edge_coeff,(a₀).unit_arr,h.stencil_dev hs hA]
  rfl

/-- Print a wall with left padding. -/
theorem eval_d_left (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) (hp : (D s).Step p)
    (l : M.Q.Lane) :
    F.arr ((r.ob l).id * h.Y.d s p A) =
      d.atStep M (.wall p) (offset s A) l := by
  rw [h.Y_d hs hA hp, ← h.strict.left,h.eval.arr, play_left h.coeff, edge_coeff,(a₀).unit_arr]
  exact congrArg (fun a => d.atStep M (.wall p) a l) (h.stencil_dev hs hA)

end Press
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer

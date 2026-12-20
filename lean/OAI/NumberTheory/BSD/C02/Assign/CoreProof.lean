module

public import OAI.NumberTheory.BSD.C02.Assign.Core
public import OAI.NumberTheory.BSD.C02.Win.Laws
import OAI.NumberTheory.BSD.C02.Assign.CoreWindow
import OAI.NumberTheory.BSD.C02.Assign.CoreSlotsVec
import OAI.NumberTheory.BSD.C02.PriceSpace.More

/-!
# Proof of the core interface

The remaining slot identities concerning tensor product and metric
follow from the binary laws in the core by stack tree induction.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02
namespace WOps

open HeckeWeil.AR

variable {I : Type 1} {K Site : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {C : Catalog Site}
variable {A B : Row I} {R S : Rack C}
variable (W : WOps a C) [WCore W]

private theorem via_stackTree (p : R.Iso S) (L : Slot) (T : L.Tree) (x : L → W R A) :
    W.via p (W.stackTree L T x) = W.stackTree L T (fun i => W.via p (x i)) := by
  induction T with
  | one => rw [stackTree, stackTree, W.via_perm]
  | add _ _ ih ih' => rw [stackTree, stackTree, W.via_perm, WAlgebra.via_sum, ih, ih']
  | via _ _ ih => rw [stackTree, stackTree, W.via_perm, ih]

private theorem stack_shift (L : Slot) (x : L → W R A) (s : ℝ) :
    W.stack L (fun i => shift (x i) s) = shift (W.stack L x) s := by
  rw [← WAlgebra.act_token, ← Change.refl_prod_token, W.act_stack]
  exact congrArg _ (funext (fun i => (WAlgebra.act_token (x i) s).symm))

private theorem stackTree_const (L : Slot) (T : L.Tree) (x : W R A) :
    W.stackTree L T (fun _ => x) =
      W.via (.leftUnit R) (W.ten (W.o 1 L.row) x) := by
  unfold o
  induction T with
  | one =>
    rw [stackTree]
    apply W.perm_inj (Row.unitProd A)
    rw [W.perm_symm, ← W.via_perm]
    exact (WAlgebra.unit_ten x).symm
  | @add L J T U ih ih' =>
    rw [stackTree, ih, ih']
    apply W.perm_inj (Row.sumProd L.row J.row A)
    have m := Row.Match.const (U := a.U) L J
    conv_rhs => rw [← W.sum_zero 1 m]
    rw [W.perm_symm, ← W.via_perm, W.sum_ten, WAlgebra.via_sum]
  | via _ _ ih =>
    rw [stackTree, ih, ← W.via_perm, W.perm_ten, W.perm_zero, W.perm_refl]

private theorem dist_stackTree (L : Slot) (T : L.Tree) (x y : L → W R A) :
    Row.wt a.U L.row * dist (W.stackTree L T x) (W.stackTree L T y) ^ 2 =
      ∑ i, dist (x i) (y i) ^ 2 := by
  induction T with
  | one =>
    rw [stackTree, stackTree, W.dist_perm]
    change _ = ∑ i : Unit, _
    simp
  | @add L J T U ih ih' =>
    rw [stackTree, stackTree, W.dist_perm]
    change _ = ∑ i : L ⊕ J, _
    rw [Fintype.sum_sum_type]
    rw [← ih (fun i => x (.inl i)) (fun i => y (.inl i)),
      ← ih' (fun i => x (.inr i)) (fun i => y (.inr i))]
    apply Row.prop_eq_iff.mp
    rw [WCore.dist_sq_sum, Row.prop_mul_right, Row.prop_mul_right]
  | @via L J p T ih =>
    let e : Row.Iso (L.row (I := I)) J.row := fun _ => p
    rw [stackTree, stackTree, W.dist_perm, ← e.wt_eq, ih]
    exact Fintype.sum_equiv p _ _ (fun _ => rfl)

private theorem split_assoc (L J A B : Row I) :
    ((Row.sumProd L J A).symm.prod (.refl B)).trans (Row.prodAssoc (L+J) A B) =
      (Row.sumProd (L*A) (J*A) B).trans (((Row.prodAssoc L A B).sum (Row.prodAssoc J A B)).trans
        (Row.sumProd L J (A*B)).symm) := by
  funext i
  apply Equiv.ext
  rintro ⟨(_|_), _⟩ <;> rfl

private theorem stackTree_ten (L : Slot) (T : L.Tree) (x : L → W R A) (y : W S B) :
    W.perm (Row.prodAssoc L.row A B) (W.ten (W.stackTree L T x) y) =
      W.stackTree L T (fun i => W.ten (x i) y) := by
  induction T with
  | one =>
    rw [stackTree, stackTree, W.ten_perm_fst, ← W.perm_trans]
    rfl
  | @add L J T U ih ih' =>
    have m := (Row.Match.const (U := a.U) L J).mul_right (A*B)
    rw [stackTree, stackTree, W.ten_perm_fst, ← W.perm_trans]
    erw [split_assoc L.row J.row A B]
    rw [W.perm_trans, W.sum_ten, W.perm_trans, W.perm_sum _ _ _ m, ih, ih']
  | via p T ih =>
    rw [stackTree, stackTree, W.ten_perm_fst, ← ih (fun i => x (p i)),
      ← W.perm_trans, ← W.perm_trans]
    rfl

private theorem via_stack (p : R.Iso S) (L : Slot) (x : L → W R A) :
    W.via p (W.stack L x) = W.stack L (fun i => W.via p (x i)) :=
  W.via_stackTree ..

private theorem mix_act_ten (L : Slot) (g : L.GLQ) (x : W R (L.row * A)) (y : W S B) :
    W.act (.mix a L _ g) (W.perm (Row.prodAssoc L.row A B) (W.ten x y)) =
      W.perm (Row.prodAssoc L.row A B) (W.ten (W.act (.mix a L _ g) x) y) := by
  unfold perm
  rw [← W.act_trans, Change.mix_assoc, W.act_trans, WAlgebra.act_ten, W.act_refl]

private theorem mix_act_stack (L J : Slot) (g : L.GLQ) (x : J → W R (L.row * A)) :
    W.act (.mix a L _ g) (W.perm (Row.prodExch J.row L.row A) (W.stack J x)) =
      W.perm (Row.prodExch J.row L.row A) (W.stack J (fun i => W.act (.mix a L _ g) (x i))) := by
  unfold perm
  rw [← W.act_trans, Change.mix_exch, W.act_trans, W.act_stack]

private theorem trays : W.toRowWeb.Trays where
  stack_inf L := W.stack_inf L
  stack_sup L := W.stack_sup L
  stack_shift L := W.stack_shift L
  dist_stack := by
    intro L R A x y
    have h := W.dist_stackTree L L.tree x y
    rw [Row.wt_const, mul_comm] at h
    exact (eq_div_iff (by positivity)).mpr h
  stack_const := by
    intro L R A x
    rw [W.toRowWeb_ltensor]
    exact W.stackTree_const L L.tree x
  stack_ten := by
    intro L R S A B x y
    rw [W.toRowWeb_reindex]
    exact W.stackTree_ten L L.tree x y
  move_stack := by
    intro L J R S A B e p u x
    exact (congrArg (W.via e) (W.perm_stack L J p u x)).trans (W.via_stack ..)
  fuse_stack := by
    intro L J R A x
    rw [W.toRowWeb_reindex]
    exact W.fuse_stack L J x
  mix_id := by
    intro L R A x
    change W.act (.mix a L A _) x = _
    rw [Change.mix_refl, W.act_refl]
  mix_trans := by
    intro L R A g h x
    change W.act (.mix a L A (g.trans h)) x = _
    rw [Change.mix_trans]
    exact W.act_trans ..
  mix_inf L := fun _ _ _ => W.act_inf ..
  mix_shift L := fun _ _ _ => W.act_shift ..
  dist_mix L := fun _ _ _ => WCore.dist_act ..
  mix_move := by
    intro L R S A B g e p x
    let c := Change.perm a (.prod (.refl L.row) p)
    change W.act (.mix a L B g) (W.via e (W.act c x)) =
      W.via e (W.act c (W.act (.mix a L A g) x))
    unfold c
    rw [← WAlgebra.via_act, ← W.act_trans, Change.mix_perm, W.act_trans]
  mix_ten := by
    intro L R S A B g x y
    rw [W.toRowWeb_reindex, W.toRowWeb_reindex]
    exact W.mix_act_ten L g x y
  mix_stack := by
    intro L J R A g x
    rw [W.toRowWeb_reindex, W.toRowWeb_reindex]
    exact W.mix_act_stack L J g x
  mix_const L := W.mix_stack_const L
  mix_only L := W.mix_stack_only L
  shear_elim x y u v _ h k _ := W.duo_shear_elim x y u v h k

end WOps

namespace Assign

public theorem coreAPI [Win.Box.HSP] : CoreAPI where
  trays := WOps.trays _
  windowed := WOps.windowed _

end Assign
end OAI.NumberTheory.BSD.C02

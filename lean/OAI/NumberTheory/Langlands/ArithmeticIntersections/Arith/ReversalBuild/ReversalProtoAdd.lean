module

public import OAI.NumberTheory.Langlands.OpSb
public import OAI.NumberTheory.Langlands.ProtoAdd.ProtoDefs
public import Mathlib.Data.EReal.Operations
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Opposite additive proto-degrees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild

open scoped Ac

variable {C : Ac} {X Y : C.op}

open bip

theorem swap_unop (X Y : C.op) :
    (swap X Y).hom.unop = (swap X.unop Y.unop).inv := by
  change (desc inr inl : Mor (bip Y.unop X.unop) (bip X.unop Y.unop)) = lift snd fst
  apply ext_out <;> apply ext_in <;> simp

theorem assoc_unop (X Y Z : C.op) :
    (assoc X Y Z).hom.unop = (assoc X.unop Y.unop Z.unop).inv := by
  change (desc (inl ≫ₐ inl) (desc (inr ≫ₐ inl) inr) :
      Mor (bip X.unop (bip Y.unop Z.unop)) (bip (bip X.unop Y.unop) Z.unop)) =
    lift (lift fst (snd ≫ₐ fst)) (snd ≫ₐ snd)
  apply ext_out
  case' h₂ => apply ext_out
  all_goals
    apply ext_in
    · apply ext_in <;> simp
    · simp

variable [Abel C] [Abel C.op]

theorem unop_prod (U : Sb X) (V : Sb Y) : (U.prod V).unop = U.unop.prod V.unop := by
  rw [Sb.prod, Sb.unop_inf, Sb.unop_pull, Sb.unop_pull]
  change inl.push U.unop ⊔ inr.push V.unop = U.unop.prod V.unop
  exact eq_of_forall_ge_iff fun _ => by simp [Sb.prod_le, Mor.push_le_iff]

theorem unop_graph (f : Mor X Y) :
    f.graph.unop = (swap Y.unop X.unop).hom.push (-f.unop).graph := by
  rw [← range_graph, Sb.unop_range]
  change (desc (aid X.unop) f.unop).ker = (swap Y.unop X.unop).hom.push _
  rw [IsoA.push_eq_pull]
  refine Sb.ext fun p => ?_
  simp [swap, neg_eq_iff_add_eq_zero, add_comm]

variable (P : ProtoAdd C)

/-- Negation stability of integrality. -/
def Signed : Prop :=
  ∀ {X Y} (x : P.Sym X) (y : P.Sym Y) (f : Mor X Y), P.Intg x y (-f) ↔ P.Intg x y f

def oppD (x : P.Sym X.unop) (U : Sb X) : EReal :=
  P.d x U.unop - P.d x ⊤

theorem oppD_top (x : P.Sym X.unop) : oppD P x (⊤ : Sb X) = -P.d x ⊤ := by
  simp [oppD]

omit [Abel C.op] in
theorem total_plus {X Y} (x : P.Sym X) (y : P.Sym Y) :
    P.d (P.plus x y) ⊤ = P.d x ⊤ + P.d y ⊤ := by rw [← Sb.prod_top_top, P.d_plus]

theorem oppD_graph (h : Signed P) (x : P.Sym X.unop) (y : P.Sym Y.unop) (f : Mor X Y) :
    oppD P x (⊤ : Sb X) ≤ oppD (X := bip X Y) P (P.plus x y) f.graph ↔ P.Intg y x f.unop := by
  erw [oppD_top, oppD, unop_graph, ← h y x f.unop]
  change -P.d x ⊤ ≤ P.d (P.plus x y) ((swap Y.unop X.unop).hom.push _) - P.d (P.plus x y) ⊤ ↔ _
  rw [P.d_swap, EReal.le_sub_iff_add_le (.inl ?_) (.inl ?_), total_plus, ← add_assoc,
    add_comm (-_), ← sub_eq_add_neg, EReal.sub_self (P.d_ne_top _ _) (P.d_top_ne_bot _), zero_add]
  · rfl
  all_goals simp [P.d_ne_top, P.d_top_ne_bot]

@[instance_reducible] def oppositeAdd (h : Signed P) : ProtoAdd C.op where
  Sym X := P.Sym X.unop
  nil := P.nil
  plus x y := P.plus x y
  d := oppD P
  d_ne_top x U := by
    rw [oppD, sub_eq_add_neg]
    exact EReal.add_ne_top (P.d_ne_top _ _) (by simp [P.d_top_ne_bot])
  d_bot x := by simp [oppD, EReal.sub_self (P.d_ne_top x ⊤) (P.d_top_ne_bot x)]
  d_top_ne_bot x := by simp [oppD_top, P.d_ne_top]
  d_super x U V := by
    have e {a b} : _ := EReal.add_sub_add_comm (a := a) (b := b) (c := P.d x ⊤) (d := P.d x ⊤)
    simp only [oppD, Sb.unop_sup, Sb.unop_inf]
    rw [← e (.inl (P.d_top_ne_bot _)) (.inl (P.d_ne_top _ _)),
      ← e (.inl (P.d_top_ne_bot _)) (.inl (P.d_ne_top _ _))]
    exact EReal.sub_le_sub ((P.d_super ..).trans_eq (add_comm ..)) le_rfl
  d_plus x y U V := by
    erw [oppD, unop_prod, oppD, oppD]
    change P.d (P.plus x y) (U.unop.prod V.unop) - P.d (P.plus x y) ⊤ = _
    rw [P.d_plus, total_plus, EReal.add_sub_add_comm (.inl (P.d_top_ne_bot _))
      (.inl (P.d_ne_top _ _))]
  d_swap {X Y} x y U := by
    erw [oppD, Sb.unop_push, swap_unop, oppD]
    let U' : Sb (bip X.unop Y.unop) := U.unop
    change P.d (P.plus y x) ((swap _ _).inv.pull U') - P.d (P.plus y x) ⊤ =
      P.d (P.plus x y) U' - P.d (P.plus x y) ⊤
    rw [← IsoA.push_eq_pull, P.d_swap, total_plus, total_plus, add_comm]
  d_assoc {X Y Z} x y z U := by
    erw [oppD, Sb.unop_push, assoc_unop, oppD]
    let U' : Sb (bip (bip X.unop Y.unop) Z.unop) := U.unop
    change P.d (P.plus x (P.plus y z)) ((assoc _ _ _).inv.pull U') -
        P.d (P.plus x (P.plus y z)) ⊤ =
      P.d (P.plus (P.plus x y) z) U' - P.d (P.plus (P.plus x y) z) ⊤
    rw [← IsoA.push_eq_pull, P.d_assoc]
    simp only [total_plus, add_assoc]
  d_diag x := (oppD_graph P h x x _).mpr (P.d_diag x)

theorem intg_opposite (h : Signed P) (x : P.Sym X.unop) (y : P.Sym Y.unop) (f : Mor X Y) :
    (oppositeAdd P h).Intg x y f ↔ P.Intg y x f.unop :=
  oppD_graph P h x y f

theorem respects_opposite (h : Signed P) (x : P.Sym X.unop) (y : P.Sym Y.unop)
    (f : IsoA X Y) :
    (oppositeAdd P h).Respects x y f ↔ P.Respects x y f.unop.symm := by
  rw [ProtoAdd.Respects, intg_opposite, intg_opposite, and_comm]
  rfl

theorem oppD_ne_bot (x : P.Sym X.unop) (U : Sb X) :
    oppD P x U ≠ ⊥ ↔ P.d x U.unop ≠ ⊥ := by
  rw [oppD, sub_eq_add_neg, EReal.add_ne_bot_iff]
  simp [P.d_ne_top]

omit [Abel C.op] in
/-- Supermodularity slack shrinks on enlarging one entry inside the join. -/
theorem enlarge {X : C} (x : P.Sym X) {U V U' : Sb X}
    (eq : P.d x (U ⊔ V) + P.d x (U ⊓ V) = P.d x U + P.d x V)
    (h : P.d x U ≠ ⊥) (hl : U ≤ U') (hr : U' ≤ U ⊔ V) :
    P.d x (U' ⊔ V) + P.d x (U' ⊓ V) = P.d x U' + P.d x V := by
  have g := P.d_super x U (U' ⊓ V)
  rw [← inf_assoc, inf_eq_left.mpr hl, inf_comm U', ← sup_inf_assoc_of_le V hl,
    inf_eq_right.mpr hr, inf_comm V] at g
  have e : U' ⊔ V = U ⊔ V :=
    le_antisymm (sup_le hr le_sup_right) (sup_le_sup_right hl V)
  have c : AddLECancellable (P.d x U) := by
    rw [← EReal.coe_toReal (P.d_ne_top _ _) h]
    exact EReal.addLECancellable_coe _
  refine le_antisymm (c ?_) (P.d_super ..)
  rw [e, add_left_comm]
  apply (add_le_add le_rfl g).trans
  rw [add_left_comm, eq, add_left_comm]

omit [Abel C.op] in
theorem enlarge₂ {X : C} (x : P.Sym X) {U V U' V' : Sb X}
    (eq : P.d x (U ⊔ V) + P.d x (U ⊓ V) = P.d x U + P.d x V)
    (h : P.d x U ≠ ⊥) (hl : U ≤ U') (hr : U' ≤ U ⊔ V)
    (k : P.d x V ≠ ⊥) (kl : V ≤ V') (kr : V' ≤ U ⊔ V) :
    P.d x (U' ⊔ V') + P.d x (U' ⊓ V') = P.d x U' + P.d x V' := by
  rw [sup_comm, inf_comm, add_comm (P.d x U')]
  apply enlarge P x _ k kl
  · rw [sup_comm]
    exact kr.trans (sup_le_sup_right hl V)
  · rw [sup_comm, inf_comm, add_comm (P.d x V)]
    exact enlarge P x eq h hl hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild

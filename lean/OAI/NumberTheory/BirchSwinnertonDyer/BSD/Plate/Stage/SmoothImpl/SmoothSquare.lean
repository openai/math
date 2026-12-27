module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl.SmoothIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV

/-!
# Cup compatibility of the supported smooth period

For open U,V in X use the square diagram

    X    ← U
    ↑      ↑
    V    ← U ∩ V

It maps both to the pair (X, U ∪ V) and diagonally to
the tensor of (X,U) with (X,V). This lets us apply naturality
and multiplicativity of diagram periods entirely formally,
recognizing cups as supported classes in the upper left slot.
We also verify directly that Betti classes supported away from
U ∪ V remain detectable on this square (excision).

This finishes the construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl

open CategoryTheory Dia ProdCat
open Function Set Topology TopologicalSpace Filter Sing

inductive Cell
| base | west | east | meet
deriving Fintype

open Cell

abbrev form : Index := .many Cell fun
  | base => 0
  | west | east => 1
  | meet => 2

variable {X : Type} [TopologicalSpace X]
  (A : Stage X) (U V : Opens X)

abbrev obj : Cell → StageCat
  | base => .of A
  | west => .of (A.cut U)
  | east => .of (A.cut V)
  | meet => .of (A.cut (U ⊓ V))

abbrev inc : StageCat.of (A.cut U) ⟶ StageCat.of A := ⟨_,A.smooth_cut U⟩

abbrev incl {U V : Opens X} (h : U ≤ V) :
    StageCat.of (A.cut U) ⟶ StageCat.of (A.cut V) := ⟨_,smooth_up A h⟩

abbrev edges : DMat (obj A U V) (obj A U V)
  | base => 0
  | west => Word.single ⟨base,inc A U⟩
  | east => Word.single ⟨base,inc A V⟩
  | meet => Word.single ⟨east,incl A inf_le_right⟩ - Word.single ⟨west,incl A inf_le_left⟩

abbrev grid : Dia StageCat where
  shape := form
  X := obj A U V
  δ := edges A U V
  δ_deg := by
    intro i; cases i <;> simp only [edges]
    · exact .zero
    · exact .single rfl
    · exact .single rfl
    · exact .sub (.single rfl) (.single rfl)
  δδ := by
    funext i
    cases i <;> simp [DMat.seq_apply,edges]
    exact sub_self _

abbrev side := pair (inc A U)

abbrev gatherMat : DMat (obj A U V) (side A (U ⊔ V)).X
  | base => Word.single ⟨.inr (),𝟙 _⟩
  | west => Word.single ⟨.inl (),incl A le_sup_left⟩
  | east => Word.single ⟨.inl (),incl A le_sup_right⟩
  | meet => 0

abbrev diagMat : DMat (obj A U V) ((side A U).tensor (side A V)).X
  | base => Word.single ⟨(.inr (),.inr ()), ProdCat.diag _⟩
  | west => Word.single ⟨(.inl (),.inr ()), fork (𝟙 _) (inc A U)⟩
  | east => Word.single ⟨(.inr (),.inl ()), fork (inc A V) (𝟙 _)⟩
  | meet => Word.single ⟨(.inl (),.inl ()), fork (incl A inf_le_left) (incl A inf_le_right)⟩

abbrev gather : grid A U V ⟶ᵈ side A (U ⊔ V) := .quick₀ (gatherMat A U V)
  (by
    intro i; cases i <;> simp only [gatherMat]
    · exact .single rfl
    · exact .single rfl
    · exact .single rfl
    · exact .zero)
  (by
    funext i
    cases i <;> simp [DMat.seq_apply,gatherMat,grid,edges,side,pair_δ_left,pair_δ_right]
    · rfl
    · rfl
    · exact sub_self _)

abbrev both : grid A U V ⟶ᵈ (side A U).tensor (side A V) := .quick₀ (diagMat A U V)
  (by intro i; cases i <;> simp only [diagMat] <;> exact .single rfl)
  (by
    funext i
    cases i <;> simp [DMat.seq_apply,diagMat,grid,edges,side,δ_tensor_apply,pair_δ_left,pair_δ_right]
    · rfl
    · rw [show (pair (inc A U)).deg (.inr ()) = 0 from rfl,sg_zero,one_smul]
      rfl
    · rw [show (pair (inc A U)).deg (.inl ()) = 1 from rfl,sg_one,neg_one_smul, ← sub_eq_add_neg]
      rfl)

lemma gather_mat : (gather A U V).mat = gatherMat A U V := rfl
lemma both_mat : (both A U V).mat = diagMat A U V := rfl

variable (T : Theory StageCat)

lemma side_zero (a) : (side A U).get T (a,0) (.inl ()) = 0 := rfl

lemma cup_chain (p : T.Pair T T) (a b) :
    (gather A U V).eval T (p.app (.of A) a b,0) =
      (both A U V).eval T (p.eval (side A U) (side A V) (a,0) (b,0)) := by
  apply eval_ext; intro i
  rw [Dia.Hom.get_eval,Dia.Hom.get_eval,gather_mat,both_mat]
  cases i <;> simp [gatherMat, diagMat, Theory.Pair.get_eval, side_zero]
  exact (T.pull_id (.of A) (p.app (.of A) a b)).trans (p.pull_diag_outer _ a b).symm

abbrev BTheory := (Sing ℂ).pre StageCat.space
abbrev bCupPair := (tCup ℂ).pre StageCat.space

private lemma descend_cup {A B C D E F G H : DG}
    {p : DG.Pair A B C} {q : DG.Pair D E F} {u : A.Hom D} {v : B.Hom E}
    {w : C.Hom G} {g : G.Hom H} {f : F.Hom H}
    (h : ∀ a b, g (w (p a b)) = f (q (u a) (v b))) (a b) :
    g.H (w.H (p.H a b)) = f.H (q.H (u.H a) (v.H b)) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp [h]

def ontoD : (A.dRK (away U)).Hom ((side A U).eval Glob) := waD A U

def ontoB : (KCo (away U) ℂ).Hom ((side A U).eval BTheory) := waB U

lemma ontoB_qi : (ontoB A U).QI := waB_qi U

lemma cup_grid_d (a b) :
    (gather A U V).ev Glob
      ((ontoD A _).H ((A.dRKCup (away_sup U V).le).H a b)) =
      (both A U V).ev Glob
        (Glob.cup.ev (side A U) (side A V) ((ontoD A U).H a) ((ontoD A V).H b)) := by
  apply descend_cup
  exact fun x y => cup_chain A U V Glob Glob.cup x.1 y.1

lemma cup_grid_b (a b) :
    (gather A U V).ev BTheory
      ((ontoB A _).H ((kCup (away_sup U V).le ℂ).H a b)) =
      (both A U V).ev BTheory
        (bCupPair.ev (side A U) (side A V) ((ontoB A U).H a) ((ontoB A V).H b)) := by
  apply descend_cup
  exact fun x y => cup_chain A U V BTheory bCupPair x.1 y.1

private lemma mv_boundary {A B C D : DG} {p : A.Hom B} {q : A.Hom C}
    {i : B.Hom D} {j : C.Hom D} (h : DG.Bicart p q i j)
    (x : A) (y : B) (z : C) (w : D) (dx : A.d x = 0)
    (dy : B.d y = p x) (dz : C.d z = q x) (dw : D.d w = i y - j z) :
    ∃ c, A.d c = x := by
  obtain ⟨b, _, hb, _⟩ := (liftTest _).mp h.qi (x,z) (y,w)
    (by rw [DG.Cycle]; ext <;> simp [dx,dz])
    (by ext <;> simp [dy,dw])
  exact ⟨b.1, congrArg Prod.fst hb⟩

abbrev UnionSquare : Prop :=
  DG.Bicart (T.pull (incl A (le_sup_left (a := U) (b := V))))
    (T.pull (incl A le_sup_right)) (T.pull (incl A inf_le_left))
    (T.pull (incl A inf_le_right))

lemma gather_injective (h : UnionSquare A U V T) :
    Injective ((gather A U V).ev T) := by
  rw [injective_iff_map_eq_zero]; intro x
  obtain ⟨a,ha,rfl⟩ := DG.exists_cl _ x
  rw [Dia.Hom.ev_cl, DG.cl_eq_zero,DG.cl_eq_zero]
  rintro ⟨b,hb⟩
  let t := (grid A U V).get T b
  let z := T.pull (inc A (U ⊔ V)) (t base) - a.2
  have eq (i : Cell) := ((grid A U V).get_d T b i).symm.trans (Eq.trans
    (congrArg (fun b => (grid A U V).get T b i) hb) ((gather A U V).get_eval T a i))
  have e := eq base
  have w := eq west
  have v := eq east
  have m := eq meet
  rw [gather_mat] at e w v m
  simp [grid, Dia.deg, Index.many, edges, gatherMat] at e w v m
  have e : (T.obj (.of A)).d (t base) = a.1 := e.trans (T.pull_id (.of A) a.1)
  have dz : (T.obj (.of (A.cut (U ⊔ V)))).d z = 0 := by
    rw [show z = _ - a.2 from rfl, map_sub,DG.Hom.d_apply₀,e]
    exact congrArg Prod.snd ha.eq
  obtain ⟨c,hc⟩ := mv_boundary h z (t west) (t east) (t meet) dz
    (by
      unfold z; rw [map_sub, ← Theory.pull_comp, eq_sub_iff_add_eq]
      exact (neg_add_eq_iff_eq_add.mp w).symm)
    (by
      unfold z; rw [map_sub, ← Theory.pull_comp, eq_sub_iff_add_eq]
      exact (neg_add_eq_iff_eq_add.mp v).symm)
    (by rw [← sub_eq_zero,sub_eq_add_neg, neg_sub]; exact m)
  refine ⟨(t base,c),Prod.ext e ?_⟩
  change T.pull (inc A (U ⊔ V)) (t base) - (T.obj _).d c = a.2
  rw [hc]; exact sub_sub_cancel _ _

lemma union_betti : UnionSquare A U V BTheory :=
  (MV.union U.2 V.2).co ℂ

lemma at_side (x) :
    (ontoB A U).H (loc A U x) = Glob.period.ev (side A U) ((ontoD A U).H x) :=
  waB_loc A U x

lemma loc_cup (a b) :
    loc A (U ⊔ V) ((A.dRKCup (away_sup U V).le).H a b) =
      (kCup (away_sup U V).le ℂ).H (loc A U a) (loc A V b) := by
  apply (ontoB_qi A _).injective
  apply gather_injective A U V _ (union_betti A U V)
  rw [at_side, ← Glob.period.natural, cup_grid_d, Glob.period.natural, Glob.period_cup,
    cup_grid_b, at_side, at_side]

lemma pass_cup {F G L : Filter X} (h : L ≤ F ⊔ G) (x y) :
    pass A L ((A.dRKCup h).H x y) =
      (kCup h ℂ).H (pass A F x) (pass A G y) := by
  obtain ⟨S,s,a,rfl⟩ := liftD A x
  obtain ⟨T,t,b,rfl⟩ := liftD A y
  have w : L ≤ away (S ⊔ T) := by rw [away_sup]; exact h.trans (sup_le_sup s t)
  have e : (A.dRKCup h).H ((A.dRKIncl s).H a) ((A.dRKIncl t).H b) =
      (A.dRKIncl w).H ((A.dRKCup (away_sup S T).le).H a b) := by
    induction a using DG.H_induction; induction b using DG.H_induction
    simp; rfl
  rw [e, pass_incl, pass_incl, pass_incl, loc_cup]
  generalize loc A S a = a', loc A T b = b'
  induction a' using DG.H_induction; induction b' using DG.H_induction
  simp; rfl

def smoothPeriod : SmoothPeriod where
  map := pass
  linear := pass_linear
  compact := pass_compact
  pull := pass_pull
  forget := pass_forget
  cup := pass_cup
  rel := pass_rel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothImpl

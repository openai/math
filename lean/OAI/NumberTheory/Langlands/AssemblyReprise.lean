module

public import OAI.NumberTheory.Langlands.AssemblyImage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.DecorMoves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.Separation.Meso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Trace.TraceMap
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.ArrayActions

/-! Neutral trace by restricting the target of an arithmetic trace. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Flow.Image

open LMS
attribute [local instance] Measured.rows

variable (R : Arith) [R.NeutralTensor]

@[instance_reducible] def clearFiber : RowFun R.N R.G where
  toTFun := R.nGenT
  grade := 1
  active A := A.active
  dim _ := rfl

variable {R} {Y : LMS R.G} {rd : Readout Y} {w : ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {Z : LMS R.N}

section
variable {S : Step → LMS C} {F : Flow S w} (I : F.Image rd)

@[instance_reducible] def inner : RowFun C R.N where
  toTFun := R.nSub.liftT I.T.toTFun I.neutral
  grade := 1
  active A := I.T.active A
  dim A := I.T.dim A

lemma innerTrace (e : Embedding Z (Y.pull (clearFiber R))) :
    Nonempty (Trace S (Z.pull I.inner)) :=
  ⟨I.tr.restrict ((e.pull I.inner).trans (Y.pullSeq ..))⟩

end

open Separation

variable [DecorKit] {S : LMS C}

/-- The small system rebased sits inside each step rebased. -/
def intoStep {X : LMS C} (e : Embedding S X) :
    Embedding (grounded S) (rebase e) where
  toFun {A} x := e (A := (decor S).drop A) x
  dist_map := e.dist_map
  map_zero _ := rfl
  map_act i := e.map_act ((decor S).dropIso i)
  map_sum h := e.map_sum ((decor S).same h)
  map_shift := e.map_shift
  map_mul := e.map_mul

variable [QLinear C] {X : Step → LMS C}
  {emb : ∀ i, Embedding S (X i)}
  {F : Flow (fun i => rebase (emb i)) w}
  (I : F.Image rd)
  {γ H c ε : ℝ} {L m : ℕ} {s : Finset (MatIso (Words L m) (Words L m))}

include I
lemma success (e : Embedding Z (Y.pull (clearFiber R))) (h : Achievement S γ H c ε s) :
    Success Z γ H c ε s :=
  let ⟨tr⟩ := I.innerTrace e
  Regauge.success_pull (success_grounded S h (tr.pre (fun i => intoStep (emb i))))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Flow.Image
end
end

/-! Identifying levels on repeated arrays. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Readout

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

section
open bipro

private def oneData (C : Ac) [Tensor C] [Rows C] (I : Type) [Finite I] [Nonempty I] :=
  (1 : Row C).repsIso I

private lemma mult_proj (A : Row C) (i : I) :
    (A.repsMul I).hom ≫ₐ (A.repsIso I).hom ≫ₐ bipro.proj _ i =
    ((oneData C I).hom ≫ₐ bipro.proj _ i) ▷ₐ A.obj ≫ₐ (tLUnit A.obj).hom := by
  simp [Row.repsMul, oneData]

  erw [AF.biproIso_hom_proj_seq, ← Mor.seq_assoc, ← (tRight A.obj).map_seq]
  rfl

private lemma mult_incl (A : Row C) (i : I) :
    (tLUnit A.obj).inv ≫ₐ (incl (fun _ => (1 : Row C).obj) i ≫ₐ (oneData C I).inv) ▷ₐ A.obj ≫ₐ
      (A.repsMul I).hom ≫ₐ (A.repsIso I).hom = incl (fun _ => A.obj) i := by
  apply bipro.ext_in
  intro j
  simp only [Mor.seq_assoc, mult_proj]
  erw [← Mor.seq_assoc ((incl (fun _ => (1 : Row C).obj) i ≫ₐ (oneData C I).inv) ▷ₐ A.obj),
    ← (tRight A.obj).map_seq]
  rw [Mor.seq_assoc (incl _ _), IsoA.inv_hom_seq]
  by_cases h : i = j
  · subst j
    erw [incl_proj, incl_proj, AF.map_aid, Mor.aid_seq, IsoA.inv_hom]
  · erw [incl_proj_ne _ h, incl_proj_ne _ h, AF.map_zero, Mor.zero_seq, Mor.seq_zero]

end

variable [Abel C] (r : Readout S)

lemma stable_cut {x : S A} {y : S B} {h : A.Same B}
    {f : Mor A.obj B.obj} (hf : S.Stable h x f y) (t) :
    f.push (r.cut x t) ≤ r.cut y t := by
  have he := congrArg (fun p => r.cut p t) hf.eqn
  simp only [r.act, r.sum, Row.Iso.shear] at he
  rintro _ ⟨v, hv, rfl⟩
  have hv' : bip.pair v (f v) ∈ (r.cut x t).prod (r.cut y t) := by
    rw [← he]
    refine ⟨bip.pair v 0, ⟨by simpa using hv, by simp⟩, ?_⟩
    apply bip.el_ext <;> simp [bip.shear]
  simpa using hv'.2

lemma rep (x : S A) (t) :
    (A.repsIso I).hom.push (r.cut (S.rep I x) t) =
      Sb.prodPi (fun _ => r.cut x t) := by
  have h : ((1 : Row C).reps I).Same 1 := rfl
  rw [LMS.rep, r.act]
  apply le_antisymm
  · apply Sb.le_prodPi_iff.mpr
    intro i
    rw [← Mor.seq_push, ← Mor.seq_push, mult_proj]
    apply r.stable_cut
    exact ((S.stable_zero_zero h _).whisker_right x).seq
      (S.act_oneMul x ▸ S.stable_act _ (.oneMul A))
  · apply Sb.prodPi_le_iff.mpr
    intro i
    rw [← mult_incl, ← Mor.push_le_iff, ← Mor.seq_assoc,
      Mor.seq_push, Mor.seq_push]
    have hu := S.stable_act_inv (S.mul 0 x) (.oneMul A)
    rw [S.act_oneMul] at hu
    exact Mor.push_mono _ (Mor.push_mono _ <| r.stable_cut
      (hu.seq ((S.stable_zero_zero h.symm _).whisker_right x)) _)

lemma tile (x : S (A.reps J)) (t) :
    (A.repsIso (I × J)).hom.push (r.cut (S.tile I x) t) =
      ((A.repsIso J).hom.push (r.cut x t)).replicate I := by
  rw [LMS.tile, r.act, ← Mor.seq_push]
  simp [Row.repsFlat]
  rw [Mor.seq_push, r.rep, Mor.seq_push, bipro.push_prodPi]
  have e : (copies.packProd A.obj (Equiv.refl (I × J))).hom =
      (bipro.flattenProd (fun _ : I × J => A.obj)).hom := by
    apply bipro.ext_in
    intro i
    erw [copies.packProd, IsoA.trans_hom, Mor.seq_assoc,
      bipro.reindex_hom_proj (fun _ => A.obj) (Equiv.refl (I × J)) i]
  erw [← e]
  rfl

lemma gate [QLinear C] (x : S (A.reps I)) (g : MatIso I J) (t) :
    (A.repsIso J).hom.push (r.cut (S.gate g x) t) =
      (g.iso A.obj).hom.push ((A.repsIso I).hom.push (r.cut x t)) := by
  rw [LMS.gate, r.act, ← Mor.seq_push, ← Mor.seq_push]
  simp [Row.gate]

end OAI.NumberTheory.Langlands.LMS.Readout

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Separation LMS

variable {C : Ac.{0}} [Tensor C] [Rows C] [Abel C] [Measured C] [LengthComplete C]

structure Recording (S : LMS C) extends Readout S where
  pos (A : Row C) : 0 < len C A.obj
  log {A : Row C} : S A → Score (Sb A.obj)
  ge {A} (x : S A) (t) : (log x).ge t = cut x t
  metric {A} (x y : S A) : (log x).nd2 (log y) = dist x y

namespace Recording
variable {S : LMS C} (r : Recording S) {A : Row C}
  {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

def array (x : S (A.reps I)) : Score (Sb (copies I A.obj)) :=
  (A.repsIso I).rankHom.mapScore (r.log x)

lemma ge_array (x : S (A.reps I)) (t) :
    (r.array x).ge t = (A.repsIso I).hom.push (r.cut x t) := by
  rw [← r.ge]
  rfl

lemma array_nd2 (x y : S (A.reps I)) :
    (r.array x).nd2 (r.array y) = dist x y :=
  (RankHom.nd2_mapScore _ (by simp) _ _).trans (r.metric x y)

lemma array_tile (x : S (A.reps I)) :
    r.array (S.tile J x) = (r.array x).replicate J := by
  refine Score.ext (funext fun t => ?_)
  rw [Score.ge_replicate, ge_array, ge_array]
  exact r.tile x t

lemma array_shift (s) :
    r.array (I := I) (A := A) (shift 0 s) = Score.constant s := by
  refine Score.ext (funext fun t => ?_)
  rw [ge_array, r.scalar, Score.ge_constant]
  split
  · rw [Mor.push_top]
    exact IsoA.hom_epic _ |>.range
  · rw [Mor.push_bot]

lemma array_mono {x y : S (A.reps I)} (h : x ≤ y) :
    r.array x ≤ r.array y := by
  intro t
  rw [ge_array, ge_array]
  apply Mor.push_mono
  rw [← sup_eq_right, ← r.sup, sup_eq_right.mpr h]

variable [QLinear C]

lemma array_gate (x : S (A.reps I)) (g : MatIso I J) :
    r.array (S.gate g x) = g.act (r.array x) := by
  refine Score.ext (funext fun t => ?_)
  rw [MatIso.ge_act, ge_array, ge_array]
  exact r.gate x g t

lemma turn (x : S (A.reps I)) (e : J × I ≃ J × I) (he : e.symm = e) :
    ((r.array x).replicate J).nd2 ((r.array x).tile e) =
    dist (S.tile J x) (S.gate (.ofEquiv e) (S.tile J x)) := by
  rw [← r.array_nd2, array_gate, array_tile, MatIso.ofEquiv_act, Score.tile_eq, he]

include r
lemma meso {γ H c ε : ℝ} {L m : ℕ} {s : Finset (Gate L m)} (h : Success S γ H c ε s) :
    ∃ E : C, ∃ F : WordScore L m E, 0 < len C E ∧ MesoFlag γ H c ε s F := by
  obtain ⟨A, x, hx, hx', hm⟩ := h
  refine ⟨A.obj, r.array x, r.pos _, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨(r.array_shift _).ge.trans (r.array_mono hx),
      (r.array_mono hx').trans (r.array_shift _).le⟩
  · rw [Score.switch, r.turn _ _ rfl]
    simpa [switchMove] using hm.switch
  · have he (i) : slotSwitch (r.array x) i = S.slotMove x i :=
      r.turn _ _ (exchange_symm _)
    simp_rw [he]
    simpa using hm.slots
  · intro g hg
    rw [← array_gate, array_nd2]
    simpa using hm.motion g hg

end Recording
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
end
end

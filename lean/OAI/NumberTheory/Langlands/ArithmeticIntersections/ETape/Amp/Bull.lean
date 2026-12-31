module

public import OAI.NumberTheory.Langlands.Boost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.JetLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible

/-! Amplification of the toric packet system. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Amp
open Arith TapeMap Toric
open scoped Ac

section
variable {R : Arith} (a : Amp R) (D E : R.Bundle)

abbrev cmp := a.m.cmp D (a.b D) (.refl _)
abbrev cut := a.m.g.subVia (a.cmp D)

lemma gen (f : Mor D.obj E.obj) :
    a.m.g.Carries (a.cmp D) (a.cmp E) (D.map E f)
      ((a.b D).map (a.b E) (a.m.c.map f)) :=
  (a.m.carries_iff ..).mp (a.m.c.carries_map f)

lemma cut_rank (X) : R.rank (a.cut D X).obj = R.rank X.obj := by
  simpa using a.dil.rank_sub (a.cmp D) X

lemma cut_d {X} (h : D.Rational X) :
    (a.b D).d (a.cut D X) = D.d X := by
  simpa using a.dil.d_subCmp D (a.b D) (.refl _) h

lemma cut_tensor (X) : a.cut D X = (tLeft a.A.gen).sub X := by
  have e : a.cmp D = .refl _ := Bundle.cmp_tensorLeft ..
  rw [cut,e,AF.subVia_refl]
  rfl

lemma localize [HaveCanSpec] [Full R] (v : R.Place) (x y X) :
    v.canSpec.sp x y _ (a.cut D X) =
      a.m.c.subVia (a.j v x y _) (v.canSpec.sp x y D X) :=
  a.dil.sp_subCmp v.canSpec v.canSpec ((a.reduct v).iso x y) D (a.b D) (.refl _)
    (IsDense.dense D X)

lemma len (v : R.Place) (x y X) :
    v.len (a.m.c.subVia (a.j v x y D.obj) X).obj = v.len X.obj := by
  unfold Place.len
  rw [a.dil.deg_sub,one_mul]

end

variable {B : Base} {L : ℝ} (a : Amp B.R) (J : Jets B L)

@[implicit_reducible]
def zoom : Jets B L where
  tape d := a.boost (J.tape d)
  proj f := a.link (J.proj f)
  pkt d I w i P x := a.cut _ (J.pkt d I w i P x)

lemma proj {c d} (f : Slice c d) (I w) :
    a.m.g.Carries (a.cmp _) (a.cmp _) (J.projSG f I w) ((a.zoom J).projSG f I w) :=
  a.gen ..

lemma res (c I K w) :
    a.m.g.Carries (a.cmp _) (a.cmp _) ((J.tape c).resG I K w)
      (((a.zoom J).tape c).resG I K w) :=
  a.gen ..

lemma age (c I w x) : (a.zoom J).age c I w x = a.cut _ (J.age c I w x) := by
  unfold Jets.age
  split
  · exact ((a.res ..).subVia_range a.m.exactG).symm
  · exact (AF.subVia_bot ..).symm

lemma rect (c I w s P d) :
    (a.zoom J).rect c I w s P d = a.cut _ (J.rect c I w s P d) :=
  (a.m.exactG.subVia_finset_inf (a.cmp _) s (fun _ ↦ _)).symm

variable {J} [Full B.R]

lemma monomial (h : J.Monomial) : (a.zoom J).Monomial where
  tape c := a.laws (h.tape c)
  mult c := h.mult c
  valid f := a.valid (h.valid f)
  idT c _ k := a.id (h.idT c k)
  idS c I w := a.id (h.idS c I w)
  transT f g _ k := a.comp (h.transT f g k)
  transS f g I w := a.comp (h.transS f g I w)
  splitT k u := a.lift (h.splitT k u)
  splitS I w k := a.lift (h.splitS I w k)

variable [HaveCanSpec]

theorem jets (h : J.Laws) : (a.zoom J).Laws where
  toMonomial := a.monomial h.toMonomial
  mono c I w i P := (AF.subVia_mono ..).comp (h.mono c I w i P)
  rational c I w i P d :=
    AddMap.rational_subCmp (m := a.m) _ (a.b (J.S c I w)) (.refl _) (h.rational c I w i P d)
  rank c I w s P d := by
    rw [a.rect, a.cut_rank, h.rank]
    exact congrArg (· * _) (a.rank _).symm
  res c _ _ w i P d k :=
    ((a.res ..).subVia_pull a.m.exactG _).symm.trans
      (congrArg (a.cut _) (h.res c w i P d k))
  rad p c I u w i P d k :=
    ((a.gen _ _ ((J.tape c).radS p I u w)).subVia_push a.m.exactG _).symm.trans
      (congrArg (a.cut _) (h.rad p c I i P d k))
  proj f I w i P d :=
    ((a.proj ..).subVia_push a.m.exactG _).symm.trans
      (congrArg (a.cut _) (h.proj f I w i P d))
  left I w k := (congrArg (a.cut _) (h.left I w k)).trans ((a.proj ..).subVia_ker a.m.exactG)
  right I w k := (congrArg (a.cut _) (h.right I w k)).trans ((a.proj ..).subVia_ker a.m.exactG)
  mds c I w i s d k := by
    have e := congrArg (fun X ↦ B.R.rank X.obj)
      (a.m.exactG.sum_via (a.cmp _) s (fun P ↦ J.pkt c I w i P (d P)))
    refine e.symm.trans ((a.cut_rank ..).trans ((h.mds c I w i s d k).trans ?_))
    exact congrArg (· * _) (a.rank _).symm
  cheap F c I w s P d k := by
    have r : (J.S c I w).Rational (J.rect c I w s P d) := by
      clear k
      unfold Jets.rect
      induction s using Finset.induction_on with
      | empty => exact Bundle.rational_top _
      | insert _ _ _ ih =>
        rw [Finset.inf_insert]
        exact (h.rational ..).inf ih
    rw [a.rect]
    change -((a.b _).d _).toReal ≤ _
    rw [a.cut_d _ r]
    exact h.cheap F c I w s P d k
  cross c I K w x y i P Q d k l r := by
    have g := a.m.c.subVia_mono (a.j _ x y _) (h.cross c w i d k l r)
    erw [((a.cross ..).subVia_push a.m.exactC _),
        ←a.localize, ←a.localize] at g
    exact g
  slab v x y c I w i P Q _ _ _ k l m n o p q r := by
    have g := a.m.c.subVia_mono (a.j _ x y _) (h.slab v c I w i k l m n o p q r)
    rw [a.m.exactC.subVia_sup, ←a.localize, ←a.localize, ←a.localize] at g
    rw [a.age]
    exact g
  sp_mds {F} v x y c I w i s d k l m n o := by
    let u := B.place F (.finite v)
    have g := a.m.exactC.sum_via (a.j u x y _) s
      (fun P ↦ u.canSpec.sp x y _ (J.pkt c I w i P (d P)))
    simp only [←a.localize] at g
    refine (congrArg (fun X ↦ u.len X.obj) g.symm).trans
      ((a.len ..).trans ((h.sp_mds v c I w i s d k l m n o).trans ?_))
    exact congrArg (fun z ↦ _ * (z * _)) (a.rank _).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Amp

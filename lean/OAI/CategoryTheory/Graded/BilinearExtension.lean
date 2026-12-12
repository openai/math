import OAI.CategoryTheory.Graded.AdjoiningRoots
import OAI.CategoryTheory.Graded.BilinearFunctors

/-!
A bilinear functor preserving the central parameters lifts across their square-root extensions.
-/

/-! ## Binary operations and scalar extension -/

namespace OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
set_option genInjectivity false

variable {S T U : GradedCategory}

variable {L M N : Type}

def PreservesFamily (P : S.CentralFamily L) (Q : T.CentralFamily M) (k : L → M)
    (F : S.GradedFunctor T) :
    Prop :=
  ∀ i, F.Sends (P.element i) (Q.element (k i))

structure PreservesBoth (P : S.CentralFamily L) (Q : T.CentralFamily M) (R : U.CentralFamily N)
    (l : L → N) (r : M → N)
    (m : S.BilinearFunctor T U) : Prop where
  left (y) : PreservesFamily P R l (m.left y)
  right (x) : PreservesFamily Q R r (m.right x)

variable [Fintype L] [Fintype M] [Fintype N]
variable {P : S.CentralFamily L} {Q : T.CentralFamily M} {R : U.CentralFamily N} {k : L → M}

namespace PreservesFamily
variable {F : S.GradedFunctor T} (s : PreservesFamily P Q k F)

def lift : P.rootExtension.GradedFunctor Q.rootExtension :=
  P.lift (Q.embedBase.after F) (fun i => Q.squareRoot (k i)) (fun i => by
    rw [Q.squareRoot_sq]
    exact (s i).trans (Q.sends_extendCenter _))

lemma lift_embedBase {x x'} (a : S.h x x') :
    s.lift.h (P.embedBase.h a) = Q.embedBase.h (F.h a) :=
  P.lift_embedBase _ _ _ _

lemma squareRoot (i) : s.lift.Sends (P.squareRoot i) (Q.squareRoot (k i)) :=
  P.lift_squareRoot _ (fun i => Q.squareRoot (k i)) _ i

lemma extendCenter {z w} (h : F.Sends z w) : s.lift.Sends (P.extendCenter z) (Q.extendCenter w) :=
  P.lift_extendCenter _ _ _ (h.trans (Q.sends_extendCenter _))

end PreservesFamily

variable {l : L → N} {r : M → N}

namespace PreservesBoth

variable {m : S.BilinearFunctor T U} (s : PreservesBoth P Q R l r m)

/-- Shared output object of the partial unary lifts. -/
private abbrev liftedObj (m : S.BilinearFunctor T U) (R : U.CentralFamily N) (x : S) (y : T) :=
  R.embedBase.obj (m.obj x y)

private def leftMap (y : T) {x x'} :
    P.arrow x x' →ₗ[ℂ] R.rootExtension.h (liftedObj m R x y) (liftedObj m R x' y) :=
  (s.left y).lift.h

private def rightMap (x : S) {y y'} :
    Q.arrow y y' →ₗ[ℂ] R.rootExtension.h (liftedObj m R x y) (liftedObj m R x y') :=
  (s.right x).lift.h

variable {x x' : S} {y y' : T}

omit [Fintype M] in
private lemma leftMap_squareRoot (y) (i) (a : P.arrow x x') :
    s.leftMap y ((P.squareRoot i).act a) = (R.squareRoot (l i)).act (s.leftMap y a) :=
  ((s.left y).squareRoot i).act a

omit [Fintype L] in
private lemma rightMap_squareRoot (x) (i) (b : Q.arrow y y') :
    s.rightMap x ((Q.squareRoot i).act b) = (R.squareRoot (r i)).act (s.rightMap x b) :=
  ((s.right x).squareRoot i).act b

omit [Fintype M] in
private lemma leftMap_embedBase (y) (a : S.h x x') :
    s.leftMap y (P.embedBase.h a) = R.embedBase.h ((m.left y).h a) :=
  (s.left y).lift_embedBase a

omit [Fintype L] in
private lemma rightMap_embedBase (x) (b : T.h y y') :
    s.rightMap x (Q.embedBase.h b) = R.embedBase.h ((m.right x).h b) :=
  (s.right x).lift_embedBase b

private lemma swap_embedBase (a : S.h x x') (b : T.h y y') (g : S.IsHomogeneous 0 a ∨
      T.IsHomogeneous 0 b) :
    s.leftMap y' (P.embedBase.h a) ▪ s.rightMap x (Q.embedBase.h b) =
    s.rightMap x' (Q.embedBase.h b) ▪ s.leftMap y (P.embedBase.h a) := by
  rw [leftMap_embedBase, rightMap_embedBase, leftMap_embedBase, rightMap_embedBase,
      ← R.embedBase.comp, ← R.embedBase.comp, m.swap a b g]

private lemma swap (a : P.arrow x x') (b : Q.arrow y y') (g : P.rootExtension.IsHomogeneous 0 a ∨
      Q.rootExtension.IsHomogeneous 0 b) :
    s.leftMap y' a ▪ s.rightMap x b = s.rightMap x' b ▪ s.leftMap y a := by
  rcases g with g|g
  · refine P.squareRootGrade g (fun a => s.leftMap y' a ▪ s.rightMap x b =
        s.rightMap x' b ▪ s.leftMap y a) ?_ ?_ ?_
    · intro e ge
      induction b using Q.squareRootInd with
      | inset f => exact s.swap_embedBase e f (.inl ge)
      | add _ _ h k => rw [map_add,mul_add,map_add,add_mul,h,k]
      | wave _ _ h => rw [rightMap_squareRoot,rightMap_squareRoot,Center.act_inner,Center.act_outer,h]
    · intro _ _ h k
      rw [map_add, add_mul, map_add, mul_add, h, k]
    · intro _ _ h
      rw [leftMap_squareRoot, leftMap_squareRoot, Center.act_outer, Center.act_inner, h]
  · refine Q.squareRootGrade g (fun b => s.leftMap y' a ▪ s.rightMap x b =
        s.rightMap x' b ▪ s.leftMap y a) ?_ ?_ ?_
    · intro f gf
      induction a using P.squareRootInd with
      | inset e => exact s.swap_embedBase e f (.inr gf)
      | add _ _ h k => rw [map_add,add_mul,map_add,mul_add,h,k]
      | wave _ _ h => rw [leftMap_squareRoot,leftMap_squareRoot,Center.act_outer,Center.act_inner,h]
    · intro _ _ h k
      rw [map_add, mul_add, map_add, add_mul, h, k]
    · intro _ _ h
      rw [rightMap_squareRoot, rightMap_squareRoot, Center.act_inner, Center.act_outer, h]

private def arrow :
    P.arrow x x' →ₗ[ℂ] Q.arrow y y' →ₗ[ℂ] R.rootExtension.h (liftedObj m R x y)
      (liftedObj m R x' y') :=
  LinearMap.mk₂ ℂ (fun a b => s.leftMap y' a ▪ s.rightMap x b)
    (fun _ _ _ => by rw [map_add, add_mul])
    (fun _ _ _ => by rw [map_smul, smul_mul])
    (fun _ _ _ => by rw [map_add, mul_add])
    (fun _ _ _ => by rw [map_smul, mul_smul])

private lemma arrow_embedBase (a : S.h x x') (b : T.h y y') :
    s.arrow (P.embedBase.h a) (Q.embedBase.h b) = R.embedBase.h (m.h a b) := by
  change s.leftMap y' _ ▪ s.rightMap x _ = _
  rw [leftMap_embedBase, rightMap_embedBase, ← R.embedBase.comp, ← m.lr]

private lemma arrow_mul {x'' y''} (a : P.arrow x' x'') (b : Q.arrow y' y'')
    (c : P.arrow x x') (d : Q.arrow y y') (g : Q.rootExtension.IsHomogeneous 0 b ∨
        P.rootExtension.IsHomogeneous 0 c) :
    s.arrow (a ▪ c) (b ▪ d) = s.arrow a b ▪ s.arrow c d := by
  change s.leftMap y'' _ ▪ s.rightMap x _ = (s.leftMap y'' a ▪ s.rightMap x' b) ▪ s.leftMap y' c ▪
    s.rightMap x d
  rw [show s.leftMap y'' (a ▪ c) = s.leftMap y'' a ▪ s.leftMap y'' c from (s.left _).lift.comp a c,
      show s.rightMap x (b ▪ d) = s.rightMap x b ▪ s.rightMap x d from (s.right _).lift.comp b d]

  rw [assoc, ← assoc (a := s.leftMap y'' c), s.swap c b g.symm, assoc (a := s.rightMap x' b), assoc]

def lift : P.rootExtension.BilinearFunctor Q.rootExtension R.rootExtension where
  obj x y := R.embedBase.obj (m.obj x y)
  h := s.arrow
  iden x y :=
    (s.arrow_embedBase (S.one x) (T.one y)).trans
      ((congrArg R.embedBase.h (m.iden _ _)).trans (R.embedBase.iden _))
  comp := s.arrow_mul
  grade ga gb := ((s.left _).lift.grade ga).mul ((s.right _).lift.grade gb)

lemma lift_embedBase (a : S.h x x') (b : T.h y y') :
    s.lift.h (P.embedBase.h a) (Q.embedBase.h b) = R.embedBase.h (m.h a b) :=
  s.arrow_embedBase ..

private lemma gradedFunctorEq {ob : S → T} {a b ga gb ca cb ia ib} :
    (∀ x y f, a (x := x) (y := y) f = b (x := x) (y := y) f) →
    GradedFunctor.mk ob a ga ca ia = GradedFunctor.mk ob b gb cb ib := by
  intro e
  have h : @a = @b := by funext x y; exact LinearMap.ext (e x y)
  subst b; rfl

lemma lift_left (y) :
    s.lift.left (Q.embedBase.obj y) = (s.left y).lift := by
  apply gradedFunctorEq
  intro x x' a
  change s.leftMap y (x := x) (x' := x') a ▪ s.rightMap x (Q.rootExtension.one
      (Q.embedBase.obj y)) =
    s.leftMap y (x := x) (x' := x') a
  rw [show s.rightMap x (Q.rootExtension.one (Q.embedBase.obj y)) = R.rootExtension.one _ from
    (s.right x).lift.iden (Q.embedBase.obj y), R.rootExtension.mul_one]

lemma lift_right (x) :
    s.lift.right (P.embedBase.obj x) = (s.right x).lift := by
  apply gradedFunctorEq
  intro y y' b
  change s.leftMap y' (P.rootExtension.one (P.embedBase.obj x)) ▪ s.rightMap x (y := y)
    (y' := y') b =
    s.rightMap x (y := y) (y' := y') b
  rw [show s.leftMap y' (P.rootExtension.one (P.embedBase.obj x)) = R.rootExtension.one _ from
    (s.left y').lift.iden (P.embedBase.obj x), R.rootExtension.one_mul]

lemma squareRootL (i) : s.lift.SendsL (P.squareRoot i) (R.squareRoot (l i)) := by
  intro t
  induction t using Q.objInd with
  | inset y =>
    rw [s.lift_left]
    exact (s.left y).squareRoot i

lemma squareRootR (i) : s.lift.SendsR (Q.squareRoot i) (R.squareRoot (r i)) := by
  intro t
  induction t using P.objInd with
  | inset x =>
    rw [s.lift_right]
    exact (s.right x).squareRoot i

lemma extendCenterL {z w} (h : m.SendsL z w) :
    s.lift.SendsL (P.extendCenter z) (R.extendCenter w) := by
  intro t
  induction t using Q.objInd with
  | inset y =>
    rw [s.lift_left]
    exact (s.left y).extendCenter (h y)

lemma extendCenterR {z w} (h : m.SendsR z w) :
    s.lift.SendsR (Q.extendCenter z) (R.extendCenter w) := by
  intro t
  induction t using P.objInd with
  | inset x =>
    rw [s.lift_right]
    exact (s.right x).extendCenter (h x)

lemma preservesCenterProduct {u v w} (h : m.PreservesCenterProduct u v w) :
    s.lift.PreservesCenterProduct (P.extendCenter u) (Q.extendCenter v) (R.extendCenter w) := by
  apply BilinearFunctor.PreservesCenterProduct.of_cls
  intro x y
  induction x using P.objInd
  induction y using Q.objInd
  rename_i x y
  rw [← (P.sends_extendCenter u).cls, ← (Q.sends_extendCenter v).cls, s.lift_embedBase]
  exact ((R.sends_extendCenter w).cls (m.obj x y)).symm.trans (congrArg R.embedBase.h (h.cls x y))

end PreservesBoth

set_option backward.isDefEq.respectTransparency false

def IsoToId.lift {F : S.GradedFunctor S} (c : IsoToId F) (s : PreservesFamily P P id F) :
    IsoToId s.lift where
  app x := (c.app x).map P.embedBase
  square {x x'} a := by
    induction x using P.objInd
    induction x' using P.objInd
    induction a using P.squareRootInd with
    | inset a =>
      rw [s.lift_embedBase]
      exact (c.square a).map P.embedBase
    | add _ _ h k =>
      rw [map_add]
      exact h.add k
    | wave i _ h =>
      rw [(s.squareRoot i).act]
      exact h.act (P.squareRoot i)

def PreservesBoth.leftIsoToId {m : S.BilinearFunctor T S} {r : M → L}
    (s : PreservesBoth P Q P id r m) {y} (c : IsoToId (m.left y)) :
    IsoToId (s.lift.left (Q.embedBase.obj y)) := by
  rw [s.lift_left]
  exact c.lift (s.left y)

def PreservesBoth.rightIsoToId {m : S.BilinearFunctor T T} {l : L → M}
    (s : PreservesBoth P Q Q l id m) {x} (c : IsoToId (m.right x)) :
    IsoToId (s.lift.right (P.embedBase.obj x)) := by
  rw [s.lift_right]
  exact c.lift (s.right x)

def Associator.lift {m : S.BilinearFunctor T S} {p} (c : Associator m p) {r : M → L}
    (s : PreservesBoth P Q P id r m) (t : PreservesBoth Q Q Q id id p) :
    Associator s.lift t.lift where
  app x y z := (c.app x y z).map P.embedBase
  square {x x' y y' z z'} a b d := by
    induction x using P.objInd
    induction x' using P.objInd
    induction y using Q.objInd
    induction y' using Q.objInd
    induction z using Q.objInd
    induction z' using Q.objInd
    induction a using P.squareRootInd with
    | add _ _ h k =>
      rw [BilinearFunctor.add_h, BilinearFunctor.add_h, BilinearFunctor.add_h]
      exact h.add k
    | wave i _ h =>
      rw [(s.squareRootL _).act, (s.squareRootL _).act, (s.squareRootL _).act]
      exact h.act (P.squareRoot i)
    | inset a =>
      induction b using Q.squareRootInd with
      | add _ _ h k =>
        rw [BilinearFunctor.h_add, BilinearFunctor.add_h, BilinearFunctor.add_h,
            BilinearFunctor.h_add]
        exact h.add k
      | wave i _ h =>
        rw [(s.squareRootR _).act, (s.squareRootL (r i)).act, (t.squareRootL i).act,
            (s.squareRootR _).act]
        exact h.act (P.squareRoot (r i))
      | inset b =>
        induction d using Q.squareRootInd with
        | add _ _ h k =>
          rw [BilinearFunctor.h_add, BilinearFunctor.h_add, BilinearFunctor.h_add]
          exact h.add k
        | wave i _ h =>
          rw [(s.squareRootR _).act, (t.squareRootR i).act, (s.squareRootR _).act]
          exact h.act (P.squareRoot (r i))
        | inset d =>
          erw [s.lift_embedBase a b, s.lift_embedBase (m.h a b) d, t.lift_embedBase b d,
            s.lift_embedBase a (p.h b d)]
          exact (c.square a b d).map P.embedBase

def Interchange.lift {m n : S.BilinearFunctor T S} (c : Interchange m n) {r k : M → L}
    (s : PreservesBoth P Q P id r m) (t : PreservesBoth P Q P id k n) :
    Interchange s.lift t.lift where
  app x y z := (c.app x y z).map P.embedBase
  square {x x' y y' z z'} a b d g := by
    induction x using P.objInd
    induction x' using P.objInd
    induction y using Q.objInd
    induction y' using Q.objInd
    induction z using Q.objInd
    induction z' using Q.objInd
    rename_i x x' y y' z z'
    refine Q.squareRootGrade g
      (fun b => ((c.app x y z).map P.embedBase).Square ((c.app x' y' z').map P.embedBase)
        (t.lift.h (s.lift.h a b) d : _) (s.lift.h (t.lift.h a d) b : _)) ?_ ?_ ?_
    · intro b g
      induction a using P.squareRootInd with
      | add _ _ h k =>
        rw [BilinearFunctor.add_h, BilinearFunctor.add_h, BilinearFunctor.add_h,
            BilinearFunctor.add_h]
        exact h.add k
      | wave i _ h =>
        rw [(s.squareRootL _).act, (t.squareRootL _).act, (t.squareRootL _).act,
            (s.squareRootL _).act]
        exact h.act (P.squareRoot i)
      | inset a =>
        induction d using Q.squareRootInd with
        | add _ _ h k =>
          rw [BilinearFunctor.h_add, BilinearFunctor.h_add, BilinearFunctor.add_h]
          exact h.add k
        | wave i _ h =>
          rw [(t.squareRootR _).act, (t.squareRootR _).act, (s.squareRootL _).act]
          exact h.act (P.squareRoot (k i))

        | inset d =>
          erw [s.lift_embedBase a b, t.lift_embedBase (m.h a b) d, t.lift_embedBase a d,
            s.lift_embedBase (n.h a d) b]
          exact (c.square a b d g).map P.embedBase
    · intro _ _ h j
      rw [BilinearFunctor.h_add, BilinearFunctor.add_h, BilinearFunctor.h_add]
      exact h.add j
    · intro i _ h
      rw [(s.squareRootR _).act, (t.squareRootL _).act, (s.squareRootR _).act]
      exact h.act (P.squareRoot (r i))

def CommutesLeft.lift {F : S.GradedFunctor S} {m : S.BilinearFunctor S S} (c : CommutesLeft F m)
    (s : PreservesFamily P P id F) (t : PreservesBoth P P P id id m) :
    CommutesLeft s.lift t.lift where
  app x y := (c.app x y).map P.embedBase
  square {x x' y y'} a b := by
    induction x using P.objInd
    induction x' using P.objInd
    induction y using P.objInd
    induction y' using P.objInd
    induction a using P.squareRootInd with
    | add _ _ h k =>
      rw [BilinearFunctor.add_h, map_add, map_add, BilinearFunctor.add_h]
      exact h.add k
    | wave i _ h =>
      rw [(t.squareRootL _).act, (s.squareRoot _).act, (s.squareRoot _).act, (t.squareRootL _).act]
      exact h.act (P.squareRoot i)
    | inset a =>
      induction b using P.squareRootInd with
      | add _ _ h k =>
        rw [BilinearFunctor.h_add, map_add, map_add, BilinearFunctor.h_add]
        exact h.add k
      | wave i _ h =>
        rw [(t.squareRootR _).act, (s.squareRoot _).act, (s.squareRoot _).act,
            (t.squareRootR _).act]
        exact h.act (P.squareRoot i)
      | inset b =>
        erw [t.lift_embedBase a b, s.lift_embedBase (m.h a b), s.lift_embedBase a,
            s.lift_embedBase b,
          t.lift_embedBase (F.h a) (F.h b)]
        exact (c.square a b).map P.embedBase

end

end OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

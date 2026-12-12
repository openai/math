import OAI.CategoryTheory.DG.MarkedBimodule.Evaluation

/-!
A balanced pairing contracts an external product against the evaluation cap.
-/

/-!
## Capping a box

A strictly balanced pairing defines a discharge for capping against the pairing. Apply in
particular to module actions.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Grassmann
open _root_.CategoryTheory BigradedDG

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
    {i i' : I} {j j' : J} {k k' : K} {l l' : L}

section
variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule C D}

abbrev bimodulePair (x : BimoduleFiber P i j) (y : BimoduleFiber Q k l) :
    BimoduleFiber (P.tensor Q) (i, k) (j, l) := pair x y

lemma leftAct_pair (a : GrassmannHom A.toCategory i i') (b : GrassmannHom C.toCategory k k')
    (x : BimoduleFiber P i j) (y : BimoduleFiber Q k l) :
    leftAct _ (homPair a b) (bimodulePair x y) = bimodulePair (leftAct P a x) (leftAct Q b y) :=
  bi_tensor_pair (P.pairLeft ..) (Q.pairLeft ..) _ _ _ _

lemma rightAct_pair (x : BimoduleFiber P i j) (y : BimoduleFiber Q k l)
    (a : GrassmannHom B.toCategory j' j) (b : GrassmannHom D.toCategory l' l) :
    rightAct _ (bimodulePair x y) (homPair a b) = bimodulePair (rightAct P x a) (rightAct Q y b) :=
  bi_tensor_pair (P.pairRight ..) (Q.pairRight ..) _ _ _ _

end

section
open MonoidalCategory
variable {X Y Z U W : Cochain} (p : EquivariantPairing X U W) (q : EquivariantPairing Y Z U)

private def stackOp (u : Grassmann (X ⊗ Y)) (z : Grassmann Z) : Grassmann W :=
  tensorLift (fun x y => p.op x (q.op y z)) (fun _ => p.evenLinear_left _)
    (fun _ => (p.evenLinear_right _).comp (q.evenLinear_left _)) u

private lemma stackOp_left (z) : EvenLinear (stackOp p q · z) := evenLinear_tensorLift ..

private lemma stackOp_pair (x y z) :
    stackOp p q (pair x y) z = p.op x (q.op y z) := tensorLift_pair ..

def EquivariantPairing.stack : EquivariantPairing (X ⊗ Y) Z W where
  op := stackOp p q
  evenLinear_left := stackOp_left p q
  evenLinear_right u := Determining.external pair_determining (fun z x => stackOp p q x z) (stackOp_left p q) (fun _ => by
    simp only [stackOp_pair]
    exact (p.evenLinear_right _).comp (q.evenLinear_right _)) u
  stable t u z := Determining.transform_ext pair_determining t (stackOp_left ..) (stackOp_left ..)
    (fun _ => by rw [transform_pair, stackOp_pair, stackOp_pair, p.stable, q.stable]) u

lemma EquivariantPairing.stack_pair (x y z) :
    (p.stack q).op (Grassmann.pair x y) z = p.op x (q.op y z) :=
  stackOp_pair ..

end

def EquivariantPairing.rightAct (P : Morita.Bimodule A B) (i j j') :
    EquivariantPairing (P.c i j) (B.homComplex j' j) (P.c i j') :=
  ⟨Grassmann.rightAct P, evenLinear_rightAct_left P, evenLinear_rightAct_right, transform_rightAct⟩

/-- A pairing on legs from the two sides of `B`. -/
structure Contraction (P : Morita.Bimodule A B.op) (Q : Morita.Bimodule C B)
    (R : Morita.Bimodule A C.op) where
  apply (i : I) (j : J) (k : K) : EquivariantPairing (P.c i j) (Q.c k j) (R.c i k)
  left {i i' : I} {j : J} {k : K} (a : GrassmannHom A.toCategory i i') (x y) :
    (apply i' j k).op (leftAct P a x) y = leftAct R a ((apply i j k).op x y)
  right {i : I} {j : J} {k k' : K} (x) (a : GrassmannHom C.toCategory k k') (y) :
    (apply i j k').op x (leftAct Q a y) = rightAct R ((apply i j k).op x y) (opHom a)
  slide {i : I} {j j' : J} {k : K} (x) (b : GrassmannHom B.toCategory j j') (y) :
    (apply i j' k).op (rightAct P x (opHom b)) y = (apply i j k).op x (rightAct Q y b)

lemma bimodulePairDetermining (P : Morita.Bimodule A B) (Q : Morita.Bimodule C D) (u : I × K)
    (v : J × L) :
    Determining (fun xy : _ × _ => (bimodulePair xy.1 xy.2 : BimoduleFiber (P.tensor Q) u v)) :=
  pair_determining

lemma homPairDetermining (A : Morita.IndexedCategory I) (B : Morita.IndexedCategory J)
    (u v : I × J) :
    Determining (fun ab : _ × _ => (homPair ab.1 ab.2 : GrassmannHom (A ⊠ B).toCategory u v)) :=
  pair_determining

lemma ext_of_determining_pair {X Y W : Cochain} {α β : Sort*} {p : α → Grassmann X}
    {q : β → Grassmann Y}
    (hp : Determining p) (hq : Determining q)
    {f g : Grassmann X → Grassmann Y → Grassmann W}
    (fx : ∀ u, EvenLinear (f · u)) (gx : ∀ u, EvenLinear (g · u))
    (fu : ∀ x, EvenLinear (f x)) (gu : ∀ x, EvenLinear (g x))
    (e : ∀ x y, f (p x) (q y) = g (p x) (q y))
    (x u) : f x u = g x u :=
  hp (fx u) (gx u) (fun _ => hq (fu _) (gu _) (e _) _) x

namespace Contraction

variable {P : Morita.Bimodule A B.op} {Q : Morita.Bimodule C B} {R : Morita.Bimodule A C.op}
    (s : Contraction P Q R)

private def contract (u : I × K) (v : J × J) :
    EquivariantPairing ((P.tensor Q).c u v) ((evaluationModule B).c v ()) (R.unsplit.c u ()) :=
  (s.apply u.1 v.1 u.2).stack (EquivariantPairing.rightAct Q u.2 v.2 v.1)

private lemma contractPair (x : BimoduleFiber P i j) (y : BimoduleFiber Q k j')
    (w : GrassmannHom B.toCategory j j') :
    (s.contract (i, k) (j, j')).op (bimodulePair x y) (cap w) =
      (s.apply i j k).op x (rightAct Q y w) :=
  EquivariantPairing.stack_pair (s.apply i j k) (EquivariantPairing.rightAct Q k j' j) x y w

private lemma equivariancePair
    (a : GrassmannHom A.toCategory i i') (b : GrassmannHom C.toCategory k k')
    (x : BimoduleFiber P i j) (y : BimoduleFiber Q k j') (w : GrassmannHom B.toCategory j j') :
    (s.contract (i', k') (j, j')).op
        (leftAct (P.tensor Q) (homPair a b) (bimodulePair x y)) (cap w) =
      leftAct R.unsplit (homPair a b) ((s.contract (i, k) (j, j')).op (bimodulePair x y)
          (cap w)) := by
  rw [leftAct_pair, contractPair, contractPair, rightAct_leftAct, left, right]
  exact (R.leftAction_unsplit a b _).symm

private lemma equivariance {u u' : I × K} {v : J × J}
    (w : BimoduleFiber (evaluationModule B) v ())
    (a : GrassmannHom (A ⊠ C).toCategory u u') (x : BimoduleFiber (P.tensor Q) u v) :
    (s.contract u' v).op (leftAct _ a x) w =
      leftAct R.unsplit a ((s.contract u v).op x w) := by
  revert a x
  exact ext_of_determining_pair (homPairDetermining A C u u') (bimodulePairDetermining P Q u v)
    (fun _ => (EquivariantPairing.evenLinear_left ..).comp (evenLinear_leftAct_left _))
    (fun _ => evenLinear_leftAct_left _)
    (fun _ => (EquivariantPairing.evenLinear_left ..).comp (evenLinear_leftAct_right _ _))
    (fun _ => (evenLinear_leftAct_right ..).comp (EquivariantPairing.evenLinear_left ..))
    (fun _ _ => s.equivariancePair _ _ _ _ w)

private lemma balancePair {d e : J}
    (x : BimoduleFiber P i j) (y : BimoduleFiber Q k d)
    (a : GrassmannHom B.toCategory j j') (b : GrassmannHom B.toCategory e d)
    (w : GrassmannHom B.toCategory j' e) :
    (s.contract (i, k) (j', e)).op
        (rightAct _ (bimodulePair x y) (homPair (opHom a) b)) (cap w) =
      (s.contract (i, k) (j, d)).op (bimodulePair x y)
        (leftAct _ (homPair (opHom a) b) (cap w)) := by
  rw [rightAct_pair, leftAct_cap, contractPair, contractPair, slide, rightAct_mul, rightAct_mul]

private lemma balance {u : I × K} {v v' : J × J}
    (w : BimoduleFiber (evaluationModule B) v' ())
    (x : BimoduleFiber (P.tensor Q) u v) (a : GrassmannHom (B.op ⊠ B).toCategory v' v) :
    (s.contract u v').op (rightAct _ x a) w =
      (s.contract u v).op x (leftAct _ a w) := by
  revert x a
  exact ext_of_determining_pair (bimodulePairDetermining P Q u v) (homPairDetermining B.op B v' v)
    (fun _ => (EquivariantPairing.evenLinear_left ..).comp (evenLinear_rightAct_left ..))
    (fun _ => EquivariantPairing.evenLinear_left ..)
    (fun _ => (EquivariantPairing.evenLinear_left ..).comp (evenLinear_rightAct_right ..))
    (fun _ => (EquivariantPairing.evenLinear_right ..).comp (evenLinear_leftAct_left ..))
    (fun xy ab => s.balancePair xy.1 xy.2 ab.1 ab.2 w)

private lemma scalar {u : I × K} {v : J × J}
    (x : BimoduleFiber (P.tensor Q) u v) (w : BimoduleFiber (evaluationModule B) v ())
      (a : GrassmannHom Morita.scalarAlgebra.toCategory () ()) :
    (s.contract u v).op x (rightAct _ w a) =
      rightAct R.unsplit ((s.contract u v).op x w) a := by
  have h : Determining (fun _ : Unit => ident Morita.scalarAlgebra.toCategory ()) :=
    unitVec_determining
  revert a
  exact h ((EquivariantPairing.evenLinear_right ..).comp (evenLinear_rightAct_right _))
    (evenLinear_rightAct_right _)
    (fun _ => by rw [rightAct_ident, rightAct_ident])

def toBalancedPairing : BalancedPairing (P.tensor Q) (evaluationModule B) R.unsplit where
  pairing u v _ := s.contract u v
  balance _ _ _ := s.balance ..
  left _ _ _ := s.equivariance ..
  right _ _ _ := s.scalar ..

def barAugmentation : Morita.BalancedPairing (P.tensor Q) (evaluationModule B) R.unsplit :=
  s.toBalancedPairing.barAugmentation

lemma pairing (x : BimoduleFiber P i j) (y : BimoduleFiber Q k j) :
    bi (s.barAugmentation.pairing (i, k) (j, j) ())
      (bimodulePair x y) (cap (A := B) (ident B.toCategory j)) =
        (s.apply i j k).op x y := by
  refine ((s.contract _ _).bi_pair ..).trans ((s.contractPair x y (ident B.toCategory j)).trans ?_)
  rw [rightAct_ident]

def leftContraction (P : Morita.Bimodule A B.op) : Contraction P B.diagonal P where
  apply i j k := EquivariantPairing.rightAct P i j k
  left a x y := rightAct_leftAct a x y
  right := by
    intro i j k k' x a y
    show rightAct P x (opHom (a ⋄ₛ y)) = rightAct P (rightAct P x (opHom y)) (opHom a)
    exact (congrArg (rightAct P x) (opHom_mul y a).symm).trans (rightAct_mul x _ _)
  slide := by
    intro i j j' k x b y
    show rightAct P (rightAct P x (opHom b)) (opHom y) = rightAct P x (opHom (y ⋄ₛ b))
    exact (rightAct_mul x (opHom b) (opHom y)).symm.trans (congrArg (rightAct P x) (opHom_mul b y))

private def swap {X Y Z : Cochain} (p : EquivariantPairing X Y Z) : EquivariantPairing Y X Z :=
  ⟨fun y x => p.op x y, p.evenLinear_right, p.evenLinear_left, fun _ _ _ => p.stable ..⟩

end Contraction

abbrev opBimodule {P : Morita.Bimodule A B} (x : BimoduleFiber P i j) :
    BimoduleFiber P.transpose j i := x

lemma rev_leftAct {P : Morita.Bimodule A B} (a : GrassmannHom A.toCategory i i')
    (x : BimoduleFiber P i j) :
    rightAct P.transpose (opBimodule x) (opHom a) = opBimodule (leftAct P a x) :=
  bi_transform (P.pairLeft ..) a x

lemma rev_rightAct {P : Morita.Bimodule A B} (x : BimoduleFiber P i j)
    (b : GrassmannHom B.toCategory j' j) :
    leftAct P.transpose (opHom b) (opBimodule x) = opBimodule (rightAct P x b) :=
  bi_transform (P.pairRight ..) x b

namespace Contraction

private abbrev backArr (x : GrassmannHom B.op.toCategory j j') : GrassmannHom B.toCategory j' j := x

private lemma rightContraction_left (Q : Morita.Bimodule C B)
    {d : J} (a : GrassmannHom B.toCategory j j') (x : GrassmannHom B.toCategory j' d)
      (y : BimoduleFiber Q k d) :
    opBimodule (rightAct Q y (backArr (opHom a ⋄ₛ opHom x))) =
      leftAct Q.transpose (opHom a) (opBimodule (rightAct Q y x)) := by
  rw [opHom_mul, rev_rightAct]
  exact congrArg (opBimodule (P := Q)) (rightAct_mul y x a)

private lemma rightContraction_slide (Q : Morita.Bimodule C B)
    {d : J} (x : GrassmannHom B.toCategory d j) (b : GrassmannHom B.toCategory j j')
      (y : BimoduleFiber Q k j') :
    rightAct Q y (backArr (opHom x ⋄ₛ opHom b)) =
      rightAct Q (rightAct Q y b) x := by
  rw [opHom_mul]
  exact rightAct_mul y b x

def rightContraction (Q : Morita.Bimodule C B) : Contraction B.op.diagonal Q Q.transpose where
  apply d j k := swap (EquivariantPairing.rightAct Q k j d)
  left a x y := rightContraction_left Q a x y
  right := by
    intro d j k k' x a y
    let x' : GrassmannHom B.toCategory d j := x
    show opBimodule (rightAct Q (leftAct Q a y) x') =
      rightAct Q.transpose (opBimodule (rightAct Q y x')) (opHom a)
    rw [rev_leftAct, rightAct_leftAct]
  slide x b y := rightContraction_slide Q x b y

lemma pairing_leftContraction (P : Morita.Bimodule A B.op) (x : BimoduleFiber P i j) :
    bi ((leftContraction P).barAugmentation.pairing (i, j) (j, j) ())
      (bimodulePair x (Q := B.diagonal) (ident B.toCategory j))
        (cap (A := B) (ident B.toCategory j)) = x :=
  ((leftContraction P).pairing x _).trans (rightAct_ident x)

lemma pairing_rightContraction (Q : Morita.Bimodule C B) (y : BimoduleFiber Q k j) :
    bi ((rightContraction Q).barAugmentation.pairing (j, k) (j, j) ())
      (bimodulePair (P := B.op.diagonal) (ident B.op.toCategory j) y)
        (cap (A := B) (ident B.toCategory j)) = y :=
  ((rightContraction Q).pairing _ y).trans (rightAct_ident y)

end Contraction
end Grassmann

open GrassmannH _root_.CategoryTheory Function

variable {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {i : I} {j : J}

open Grassmann.Contraction

lemma leftContraction_apply (P : BigradedDG.Morita.Bimodule A B.op) (x : P.grassmannH i j) :
    DerivedHom.mapGrassmannH (leftContraction P).barAugmentation.derived
      (bimodulePair x (diagUnit B j) ⋈ₕ cap (one B j)) =
      unsplit x := by
  rw [DerivedHom.mapGrassmannH_barAugmentation]
  exact Represents.eq
    (((represents_rep x).pair (represents_one B j)).bi (represents_one B j)
      ((leftContraction P).barAugmentation.pairing (i, j) (j, j) ()))
    (represents_rep x)
    (pairing_leftContraction P (rep x))

lemma rightContraction_apply (P : BigradedDG.Morita.Bimodule A B) (x : P.grassmannH i j) :
    DerivedHom.mapGrassmannH (rightContraction P).barAugmentation.derived
      (bimodulePair (diagUnit B.op j) x ⋈ₕ cap (one B j)) =
      unsplit (opBimodule x) := by
  rw [DerivedHom.mapGrassmannH_barAugmentation]
  exact Represents.eq
    (((represents_one B.op j).pair (represents_rep x)).bi (represents_one B j)
      ((rightContraction P).barAugmentation.pairing (j, i) (j, j) ()))
    (represents_rep x)
    (pairing_rightContraction P (rep x))

lemma iso_of_grassmann_bijective {P Q : BigradedDG.Morita.Bimodule A B} (f : P ⟶ Q)
    (h : ∀ i j, Bijective (DerivedHom.mapGrassmannH (ho f) (i := i) (j := j))) :
    IsIso (ho f) := by
  have w : WeakEq f := by
    intro i j
    apply (GrassmannH.arrow_bij ((BigradedDG.Morita.Bimodule.component i j).map f)).mp
    rw [← funext (DerivedHom.mapGrassmannH_ho f)]
    exact h i j
  exact w.isIso

lemma leftContraction_iso (P : BigradedDG.Morita.Bimodule A B.op) :
    IsIso (leftContraction P).barAugmentation.derived := by
  apply iso_of_grassmann_bijective
  rintro ⟨i, j⟩ _
  refine (Bijective.of_comp_iff _ (contractLeft_bijective P i j)).mp ?_
  change Bijective (DerivedHom.mapGrassmannH (leftContraction P).barAugmentation.derived ∘ _)
  rw [comp_def, funext (leftContraction_apply P)]
  exact bijective_id

lemma rightContraction_iso (P : BigradedDG.Morita.Bimodule A B) :
    IsIso (rightContraction P).barAugmentation.derived := by
  apply iso_of_grassmann_bijective
  rintro ⟨j, i⟩ _
  refine (Bijective.of_comp_iff _ (contractRight_bijective P i j)).mp ?_
  change Bijective (DerivedHom.mapGrassmannH (rightContraction P).barAugmentation.derived ∘ _)
  rw [comp_def, funext (rightContraction_apply P)]
  exact bijective_id

namespace MarkedBimodule
variable {S : Type*}

lemma ofBimodule_unsplit (a : S → I) (b : S → J) (P : BigradedDG.Morita.Bimodule A B.op)
    (x : ∀ s, P.grassmannH (a s) (b s)) :
    MarkedBimodule.unsplit (Y := ⟨B.toCategory, b⟩) (ofBimodule a b P x) =
      ofBimodule (fun s => (a s, b s)) (fun _ => ()) P.unsplit (fun s => GrassmannH.unsplit
          (x s)) := rfl

lemma ofBimodule_opBimodule (a : S → I) (b : S → J) (P : BigradedDG.Morita.Bimodule A B)
    (x : ∀ s, P.grassmannH (a s) (b s)) :
    MarkedBimodule.opBimodule (ofBimodule a b P x) =
      ofBimodule b a P.transpose (fun s => GrassmannH.opBimodule (x s)) := rfl

lemma ofBimodule_split (a : S → I) (b : S → J) (P : BigradedDG.Morita.LeftModule (A ⊠ B))
    (x : ∀ s, P.grassmannH (a s, b s) ()) :
    MarkedBimodule.split (X := ⟨A.toCategory, a⟩) (Y := ⟨B.toCategory, b⟩)
        (ofBimodule (fun s => (a s, b s)) (fun _ => ()) P x) =
      ofBimodule a b (P.split ()) (fun s => GrassmannH.split (x s)) := rfl

private lemma contraction_left_D
    (a : S → I) (b : S → J) (P : BigradedDG.Morita.Bimodule A B.op)
    (x : ∀ s, P.grassmannH (a s) (b s)) :
    ofBimodule a b P x ⊠ₛ id ⟨B.toCategory, b⟩ ◆ₛ MarkedBimodule.cap ⟨B.toCategory, b⟩ ≈ₛ
      MarkedBimodule.unsplit (Y := ⟨B.toCategory, b⟩) (ofBimodule a b P x) := by

  erw [ofBimodule_id, ofBimodule_cap, ofBimodule_tensor, ofBimodule_comp, ofBimodule_unsplit]
  have := leftContraction_iso P
  exact ofBimodule_iso _ _ (asIso (leftContraction P).barAugmentation.derived) _ _
    (fun s => leftContraction_apply P (x s))

variable {X Y : PointedDGCat S}

lemma contraction_left (L : MarkedBimodule X Y.op) :
    L ⊠ₛ id Y ◆ₛ MarkedBimodule.cap Y ≈ₛ L.unsplit :=
  contraction_left_D (A := X.dg) (B := Y.dg) X.mark Y.mark L.bimodule L.mark

private lemma contraction_right_D
    (a : S → I) (b : S → J) (P : BigradedDG.Morita.Bimodule A B)
    (x : ∀ s, P.grassmannH (a s) (b s)) :
    id ⟨B.op.toCategory, b⟩ ⊠ₛ ofBimodule a b P x ◆ₛ MarkedBimodule.cap ⟨B.toCategory, b⟩ ≈ₛ
      MarkedBimodule.unsplit (Y := ⟨A.toCategory, a⟩) (MarkedBimodule.opBimodule
          (ofBimodule a b P x)) := by
  erw [ofBimodule_id, ofBimodule_cap, ofBimodule_tensor, ofBimodule_comp,
    ofBimodule_opBimodule, ofBimodule_unsplit]
  have := rightContraction_iso P
  exact ofBimodule_iso _ _ (asIso (rightContraction P).barAugmentation.derived) _ _
    (fun s => rightContraction_apply P (x s))

lemma contraction_right (L : MarkedBimodule X Y) :
    id Y.op ⊠ₛ L ◆ₛ MarkedBimodule.cap Y ≈ₛ L.opBimodule.unsplit :=
  contraction_right_D (A := X.dg) (B := Y.dg) X.mark Y.mark L.bimodule L.mark

lemma cap_slide (L : MarkedBimodule X Y) :
    id Y.op ⊠ₛ L ◆ₛ MarkedBimodule.cap Y ≈ₛ L.opBimodule ⊠ₛ id X ◆ₛ MarkedBimodule.cap X :=
  (contraction_right L).trans (contraction_left L.opBimodule).symm

end MarkedBimodule

end

end OAI.CategoryTheory.DG

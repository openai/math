module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Pipe
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.CohomPush

/-! # Relative Čech descent by solid estimates

For a complex-valued presheaf and finite family, suppose on each multiple
intersection (also the empty word), taking its value after base change
gives a solid presheaf on the base. If probes lift, the presheaf satisfies
Čech descent along the family. The argument does *not* require chart
hypotheses for this family in the site used for solidity. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

namespace Relative

open CategoryTheory NumberTheory.Langlands.AG.Space

variable {X U V Z : Spc} (A : Coeff X) (P : Family X)

/-- Value on the multiple intersection, after any base change. -/
abbrev onMeet {n} (w : P.Word n) := (A.pull (P.base w)).push (P.base w)

abbrev level (n) := fork (onMeet A P (n := n))

abbrev dom (u : U ⟶ X) {n} (w : P.Word n) := pb (P.base w) u

abbrev over (u : U ⟶ X) {n} (w : P.Word n) : dom P u w ⟶ X :=
  pb.fst _ _ ≫ P.base w

variable (u : U ⟶ X) {m n : ℕ}

def face (w : P.Word n) (α : Δ m n) :
    dom P u w ⟶ dom P u (fun i => w (α i)) :=
  pb.lift (pb.fst .. ≫ P.face w α) (pb.snd ..) (pb.condition ..)

@[instance_reducible]
def ladder : CoCx where
  c n := (level A P n).val u
  map α := Cx.Pi.lift fun w =>
    (A.r (over P u _) (face P u w α)).comp (Cx.Pi.eval (A := fun w => A.val (over P u w)) (fun i => w (α i)))
  map_id _ j x := funext fun w => A.r_id (over P u w) j (x w)
  map_comp β α j x := funext fun w =>
    (A.r_r _ (face P u _ α) (face P u w β) j (x _)).symm

def changeBase (f : V ⟶ U) : (ladder A P u).Hom (ladder A P (f ≫ u)) where
  hom n := (level A P n).r u f
  comm α j x := funext fun w =>
    (A.r_r _ (Coeff.pushMap _ u f) (face P (f ≫ u) w α) j (x _)).trans
      (A.r_r _ (face P u w α) (Coeff.pushMap _ u f) j (x _)).symm

@[instance_reducible]
def stair : Pipe X where
  B u := (ladder A P u).bix
  r u f := (changeBase A P u f).bix
  id u i := (level A P (i+1)).r_id u
  comp u f g i := (level A P (i+1)).r_r u f g

def up : (level A P 0).Hom (stair A P).total where
  app u := (ladder A P u).aug
  natural u f := (changeBase A P u f).total_aug

/-! ## Split after lifting -/

structure Jump (x : Z ⟶ X) where
  i : P.I
  y : Z ⟶ P.U i
  e : y ≫ P.u i = x

/-- A test point in an n-fold intersection. -/
def test (x : Z ⟶ X) (y : Z ⟶ U) (h : x = y ≫ u) (t : Fin n → Jump P x) :
    Z ⟶ dom P u (fun j => (t j).i) :=
  pb.lift (P.lift _ x (fun j => (t j).y) (fun j => (t j).e)) y h

/-- Universal jumps. -/
def all (w : P.Word n) (j : Fin n) : Jump P (over P u w) where
  i := w j
  y := pb.fst _ _ ≫ P.π w j
  e := congrArg (pb.fst (P.base w) u ≫ ·) (P.over w j)

variable (s : Jump P u)

def head (w : P.Word n) : Jump P (over P u w) where
  i := s.i
  y := pb.snd _ _ ≫ s.y
  e := (congrArg (pb.snd (P.base w) u ≫ ·) s.e).trans (pb.condition ..).symm

def extend (w : P.Word n) : Fin (n+1) → Jump P (over P u w) :=
  Fin.cons (head P u s w) (all P u w)

def follow (w : P.Word n) (α : Δ m n)
    (t : Jump P (over P u (fun i => w (α i)))) :
    Jump P (over P u w) where
  i := t.i
  y := face P u w α ≫ t.y
  e := congrArg (face P u w α ≫ ·) t.e

def eval (w : P.Word n) (t : Fin m → Jump P (over P u w)) :
    ((ladder A P u).c m).Hom (A.val (over P u w)) :=
  (A.r (over P u _) (test P u (over P u w) _ (pb.condition ..) t)).comp
    (Cx.Pi.eval (A := fun v => A.val (over P u v)) _)

lemma eval_map {l} (w : P.Word n) (t : Fin m → Jump P (over P u w))
    (α : Δ l m) (i x) :
    (eval A P u w t).f i (((ladder A P u).map α).f i x) =
      (eval A P u w (fun j => t (α j))).f i x :=
  A.r_r _ (face P u _ α) (test P u _ _ (pb.condition ..) t) i (x _)

lemma eval_follow {l} (w : P.Word n) (α : Δ m n)
    (t : Fin l → Jump P (over P u (fun i => w (α i)))) (i x) :
    (A.r (over P u _) (face P u w α)).f i ((eval A P u _ t).f i x) =
      (eval A P u w (fun j => follow P u w α (t j))).f i x :=
  A.r_r _ (test P u _ _ (pb.condition ..) t) (face P u w α) i (x _)

def extra (i : ℕ) : ((ladder A P u).row i).Extra where
  h n := (Cx.Pi.lift (fun w => eval A P u w (extend P u s w))).f i
  left n x := by
    refine funext fun w => (eval_map A P u w (extend P u s w) (Δ.id n).skip i x).trans ?_
    exact A.r_id (over P u w) i (x w)
  natural α x := by
    refine funext fun w => (eval_map A P u w (extend P u s w) α.take i x).trans
      (Eq.trans ?_ (eval_follow A P u w α (extend P u s _) i x).symm)
    exact congrArg (fun t => (eval A P u w t).f i x) (funext fun j => by
      cases j using Fin.cases <;> rfl)

/-! ## Comparison at X -/

def whole : (A.cech P).Hom (ladder A P (𝟙 X)) where
  hom _ := Cx.Pi.map (fun w => A.r (P.base w) (pb.fst _ _))
  comm α i x := funext fun w =>
    (A.r_r _ _ (face P (𝟙 X) w α) i (x _)).trans
      (A.r_r _ (P.face w α) _ i (x _)).symm

lemma whole_qi (n) : ((whole A P).hom n).QI := by
  refine Cx.Pi.qi (fun w => A.r (P.base w) (pb.fst _ (𝟙 X))) (fun w => ?_)
  have := (pb.isPullback (P.base w) (𝟙 X)).isIso_fst_of_isIso
  exact Cx.Hom.qi_of_bijective _ (A.res_bijective _ rfl)

theorem descent (S : Site) [Finite P.I]
    (lift : ∀ q : S.Pt X, Nonempty (Jump P q.x))
    (h : ∀ n (w : P.Word n), Solid S (onMeet A P w)) :
    A.Desc P := by
  have d n : Solid S (level A P n) :=
    solid_fork _ (h n)
  have q : (ladder A P (𝟙 X)).aug.QI := by
    refine Solid.detect (up A P) (d 0) ((stair A P).solid_total (fun i => d (i+1))) (fun x => ?_)
    exact (ladder A P x.x).aug_qi (fun i => (extra A P x.x (lift x).some i).qi)
  have eqn : (whole A P).total.comp (A.cech P).aug =
      (ladder A P (𝟙 X)).aug.comp ((whole A P).hom 0) := by
    ext; exact (whole A P).total_aug ..
  have qc : (A.cech P).aug.QI := by
    apply ((whole A P).total_qi (fun i => whole_qi _ _ _)).of_comp
    rw [eqn]
    exact q.comp (whole_qi A P 0)
  exact qc.comp ((A.pre P 0).qi_of_bijective (A.pre_zero P))

end Relative
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

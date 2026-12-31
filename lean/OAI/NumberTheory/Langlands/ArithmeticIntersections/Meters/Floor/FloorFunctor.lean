module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorPrint
public import OAI.NumberTheory.Langlands.LabelRows
public import OAI.NumberTheory.Langlands.RowFun.RowFun
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-!
# Flattening — row functor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open scoped Ac SG

namespace Floor

open CategoryTheory.Langlands

variable {D : Type} [Finite D] {C : Ac.{0}} [Tensor C]
variable {L : LabelCat C (Shelf D)} (R : LabelCat C Floor)
variable {X Y Z W : L.cat}

variable [L.Law] [R.Law]
open LabelCat

lemma Board.chase {R : LabelCat C Floor} [R.Law] (x : Board R X) (y : Board R Y)
    {f : Mor X Y} {g : Mor (mat R X) (mat R Y)}
    (h : ∀ a, ∃ b u v,
      (x.c a).i ≫ₐ f = u ≫ₐ (y.c b).i ∧ (x.c a).j ≫ₐ g = v ≫ₐ (y.c b).j ∧
        gloss R (x.c a).hv (y.c b).hv u = v) :
    x.Trace y f g := by
  intro a t
  obtain ⟨b,u,v,p,q,r⟩ := h a
  rw [← Mor.seq_assoc, p, Mor.seq_assoc, gloss_seq _ _ (y.c b).hv,
    r, y.corner, ← Mor.seq_assoc _ g, q, Mor.seq_assoc]

lemma gloss_assoc (x : L.Pure X) (y : L.Pure Y) (z : L.Pure Z) :
    gloss R ((x.mul y).mul z) (x.mul (y.mul z)) (tAssoc X Y Z).hom =
      (tAssoc (mat R X) (mat R Y) (mat R Z)).hom := by
  rw [assoc_eq x y z, gloss_single]
  exact (assoc_eq (mat_pure R x) (mat_pure R y) (mat_pure R z)).symm

lemma imprint_assoc (X Y Z : L.cat) :
    imprint R (tAssoc X Y Z).hom = (tAssoc (mat R X) (mat R Y) (mat R Z)).hom := by
  refine (track _ _).unique (Board.chase _ _ ?_)
  rintro ⟨⟨a,b⟩,c⟩
  let x := (basis R X).c a
  let y := (basis R Y).c b
  let z := (basis R Z).c c
  exact ⟨(a,b,c), _, _, tAssoc_nat x.i y.i z.i, tAssoc_nat x.j y.j z.j,
    gloss_assoc R x.hv y.hv z.hv⟩

lemma gloss_braid (x : L.Pure X) (y : L.Pure Y) :
    gloss R (x.mul y) (y.mul x) (tBraid X Y).hom =
      (tBraid (mat R X) (mat R Y)).hom := by
  rw [braid_eq x y, gloss_single]
  exact (braid_eq (mat_pure R x) (mat_pure R y)).symm

lemma imprint_braid (X Y : L.cat) :
    imprint R (tBraid X Y).hom = (tBraid (mat R X) (mat R Y)).hom := by
  refine (track _ _).unique (Board.chase _ _ ?_)
  rintro ⟨a,b⟩
  let x := (basis R X).c a
  let y := (basis R Y).c b
  exact ⟨(b,a), _, _, tBraid_nat x.i y.i, tBraid_nat x.j y.j,
    gloss_braid R x.hv y.hv⟩

lemma gloss_lunit (x : L.Pure X) :
    gloss R (L.pure_unit.mul x) x (tLUnit X).hom =
      (tLUnit (mat R X)).hom := by
  rw [lunit_eq x, gloss_single]
  exact (lunit_eq (mat_pure R x)).symm

lemma imprint_lunit (X : L.cat) :
    imprint R (tLUnit X).hom = (tLUnit (mat R X)).hom := by
  refine (track _ _).unique (Board.chase _ _ ?_)
  rintro ⟨_,a⟩
  let x := (basis R X).c a
  exact ⟨a, _, _, tLUnit_nat x.i, tLUnit_nat x.j,
    gloss_lunit R x.hv⟩

lemma gloss_runit (x : L.Pure X) :
    gloss R (x.mul L.pure_unit) x (tRUnit X).hom =
      (tRUnit (mat R X)).hom := by
  rw [runit_eq x, gloss_single]
  exact (runit_eq (mat_pure R x)).symm

lemma imprint_runit (X : L.cat) :
    imprint R (tRUnit X).hom = (tRUnit (mat R X)).hom := by
  refine (track _ _).unique (Board.chase _ _ ?_)
  rintro ⟨a,_⟩
  let x := (basis R X).c a
  exact ⟨a, _, _, tRUnit_nat x.i, tRUnit_nat x.j,
    gloss_runit R x.hv⟩

open SG

def grade : (Shelf D).Pi0 →* Floor.Pi0 where
  toFun := Quotient.lift (fun s => cl (lot s)) (by rintro _ _ ⟨g⟩; exact (door g).cl_eq)
  map_one' := rfl
  map_mul' x y := by
    induction x using Pi0.induction
    induction y using Pi0.induction
    rfl

@[instance_reducible] def take [Rows C]
    (L : LabelCat C (Shelf D)) [L.Law] (R : LabelCat C Floor) [R.Law] :
    RowFun L.cat R.cat where
  toAF := negative L R
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := StrictTFun.mul_nat (imprint_tensor R f g)
  assoc X Y Z := StrictTFun.assoc (imprint_assoc R X Y Z)
  braid X Y := StrictTFun.braid (imprint_braid R X Y)
  lunit X := StrictTFun.lunit (imprint_lunit R X)
  runit X := StrictTFun.runit (imprint_runit R X)
  grade := {
    toFun a := (a.1, ⟨grade a.2.down⟩)
    map_one' := rfl
    map_mul' _ _ := Prod.ext rfl (congrArg ULift.up (grade.map_mul _ _)) }
  active A := ⟨mat_pure R A.pure, A.active.2.1, congrArg grade A.cl_lLab⟩
  dim _ := rfl

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

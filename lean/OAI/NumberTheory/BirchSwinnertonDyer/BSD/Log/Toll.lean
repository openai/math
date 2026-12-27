module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter.Scale

/-!
# Scaled-moderate integer action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I J : Type} {b : Budget I}

def tollRing (b : Budget I) : Subring (I → ℤ) where
  carrier := {z | ScaledModerate b.v b.T (fun i => z i)}
  zero_mem' := ScaledModerate.const b.v b.T (↑(0:ℤ))
  one_mem' := ScaledModerate.const b.v b.T (↑(1:ℤ))
  add_mem' hx hy := (ScaledModerate.add hx hy).congr (fun _ => (Int.cast_add ..).symm)
  mul_mem' hx hy := (ScaledModerate.mul hx hy).congr (fun _ => (Int.cast_mul ..).symm)
  neg_mem' hx := (ScaledModerate.neg hx).congr (fun _ => (Int.cast_neg ..).symm)

/-- Ring of scaled-moderate integers. -/
abbrev Toll (b : Budget I) := ↥(tollRing b)

variable {R : Type*} [Ring R] {L : Plot R} {S : I → Subring R}

namespace Toll

variable (z : Toll b)

lemma scaled : ScaledModerate b.v b.T (fun i => z.val i) := z.property

def pull (r : J → I) {c : Budget J} (le : (b.comp r).Le c) : Toll c :=
  ⟨fun j => z.val (r j), (z.scaled.comp r).mono le.rel le.scaleRatio⟩

@[simp] lemma val_pull (r : J → I) {c : Budget J} (le : (b.comp r).Le c) (j : J) :
    (z.pull r le).val j = z.val (r j) := rfl

section

variable {X Y : Raw R}

private lemma mat (n : ℤ) (f : X ⟶ Y) : (n • f).matrix = n • f.matrix :=
  map_zsmul (⟨⟨fun f => f.matrix, rfl⟩, fun _ _ => rfl⟩ :
    (X ⟶ Y) →+ Matrix Y.shape X.shape R) n f

private lemma enc (a : Presentation X) (b : Presentation Y) (n : ℤ) (f : X ⟶ Y) :
    a.encode b (n • f) = n • a.encode b f := by
  rw [Presentation.encode, Preadditive.zsmul_comp, Preadditive.comp_zsmul, mat]
  rfl

private lemma supported (n : ℤ) (f : X ⟶ Y) (S : Subring R) (h : f.over S) :
    (n • f).over S := by
  intro i j
  rw [mat, Matrix.smul_apply]
  exact S.zsmul_mem (h i j) _

end

lemma good_id (X : VP L b S) :
    VP.Good X X (fun i => z.val i • 𝟙 _) := by
  intro p q hp hq
  have hf := X.compare hp hq
  have hz : L.Tame b (fun i => (z.val i : R)) := Plot.Tame.intCast z.scaled
  refine ⟨hf.row,hf.col, ?_⟩
  refine ((hz.comp Sigma.fst).mul hf.tame).congr fun i => ?_
  rw [present, present, enc, Matrix.smul_apply, zsmul_eq_mul]

lemma supported_id (X : VP L b S) (i : I) :
    (z.val i • 𝟙 (X.raw i)).over (S i) :=
  supported _ _ _ (X.over i).id

def endo (X : VP L b S) : X ⟶ X :=
  ⟨_, z.supported_id X, z.good_id X⟩

@[simp] lemma endo_raw (X : VP L b S) (i : I) :
    (z.endo X).raw i = z.val i • 𝟙 _ := rfl

def center : Toll b →+* CatCenter (VP L b S) where
  toFun y :=
    { app := y.endo
      naturality := fun _ _ f => VP.Hom.ext fun i => by simp }
  map_one' := CatCenter.ext _ _ fun X => VP.Hom.ext fun i => one_smul ℤ (𝟙 (X.raw i))
  map_mul' x y := CatCenter.ext _ _ fun X => VP.Hom.ext fun i => by
    change (x.val i * y.val i) • 𝟙 _ = _ ≫ _
    simp [mul_smul]
  map_zero' := CatCenter.ext _ _ fun X => VP.Hom.ext fun i => zero_smul ℤ (𝟙 (X.raw i))
  map_add' x y := CatCenter.ext _ _ fun X => VP.Hom.ext fun i =>
    add_smul (x.val i) (y.val i) (𝟙 (X.raw i))

lemma center_app (X : VP L b S) : z.center.app X = z.endo X := rfl

@[simp] lemma raw_app_center (X : VP L b S) (i : I) :
    (z.center.app X).raw i = z.val i • 𝟙 _ := rfl

lemma pairs_pull (r : J → I) {c : Budget J} (le : (b.comp r).Le c)
    {T : J → Subring R} (hS : ∀ j, S (r j) ≤ T j) :
    z.center.Pairs (z.pull r le).center (VP.pull (L := L) r le hS) :=
  fun _ => rfl

lemma pairs_eval (i : I) :
    z.center.Pairs (z.val i) (VP.eval (L := L) (b := b) (S := S) i) :=
  fun _ => (CatCenter.app_intCast ..).symm

open P2

/-- Scalar action on sheaves with VP coefficients. -/
def sh {K T : Type*} [Preorder T] :
    Toll b →+* CatCenter (Sh K T (Obj (VP L b S))) :=
  CatCenter.onSh.comp (CatCenter.onObj.comp center)

lemma sh_def {K T : Type*} [Preorder T] :
    (z.sh : CatCenter (Sh K T (Obj (VP L b S)))) =
      z.center.onObj.onSh := rfl

end Toll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

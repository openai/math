module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Transform
public import Mathlib.Algebra.Ring.Subring.Basic

/-! The category of idempotent matrices, via trivial singleton control. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
universe u v

variable {I : Type u}

def Bounds.any (R : I → Type v) [∀ i, Ring (R i)] : Bounds R where
  Size _ := True
  size_zero := trivial
  size_one := trivial
  size_add _ _ := trivial
  Good _ := True
  size_of_good _ := ⟨trivial,trivial⟩
  good_bit _ _ _ := trivial
  good_sub _ _ := trivial
  good_mul _ _ := trivial

abbrev Raw (R : Type v) [Ring R] := Proj (Bounds.any (fun _ : Unit => R)).strict

section singleton

variable {R : Type v} [Ring R]

abbrev Proj.shape (X : Raw R) := X.n ()

abbrev Proj.proj (X : Raw R) : Matrix X.shape X.shape R := X.e ()

abbrev Proj.Hom.matrix {X Y : Raw R} (f : X ⟶ Y) : Matrix Y.shape X.shape R :=
  f.mat ()

def Proj.over (X : Raw R) (S : Subring R) : Prop :=
  ∀ i j, X.proj i j ∈ S

def Proj.Hom.over {X Y : Raw R} (f : X ⟶ Y) (S : Subring R) : Prop :=
  ∀ i j, f.matrix i j ∈ S

namespace Raw

@[instance_reducible]
def mk (m : Shape) (p : Matrix m m R) (idem : p*p=p) : Raw R where
  n := fun _ => m
  e := fun _ => p
  good := trivial
  idem := ⟨trivial,trivial,sub_eq_zero.mpr (MF.ext fun _ => idem)⟩

def hom {X Y : Raw R} (a : Matrix Y.shape X.shape R)
    (right : a * X.proj = a) (left : Y.proj * a = a) : X ⟶ Y :=
  Proj.Hom.mk (fun _ => a) trivial
    (.of_eq trivial trivial (MF.ext fun _ => right))
    (.of_eq trivial trivial (MF.ext fun _ => left))

end Raw

namespace Proj

@[simp] theorem proj_idem (X : Raw R) : X.proj * X.proj = X.proj :=
  congrArg (fun a => a ()) X.idem_eq

namespace Hom
variable {X Y Z : Raw R}

theorem ext_matrix {f g : X ⟶ Y} (h : f.matrix = g.matrix) : f = g :=
  Hom.ext (MF.ext fun _ => h)

@[simp] theorem right_matrix (f : X ⟶ Y) : f.matrix * X.proj = f.matrix :=
  congrArg (fun a => a ()) f.right_eq

@[simp] theorem left_matrix (f : X ⟶ Y) : Y.proj * f.matrix = f.matrix :=
  congrArg (fun a => a ()) f.left_eq

@[simp] theorem matrix_id (X : Raw R) : matrix (𝟙 X) = X.proj := rfl

@[simp] theorem matrix_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).matrix = g.matrix * f.matrix := rfl

@[simp] theorem matrix_hom (a : Matrix Y.shape X.shape R) (hr hl) :
    (Raw.hom (X:=X) (Y:=Y) a hr hl).matrix = a := rfl

@[simp] theorem matrix_zero : (0 : X ⟶ Y).matrix = 0 := rfl
@[simp] theorem matrix_add (f g : X ⟶ Y) : (f+g).matrix = f.matrix + g.matrix := rfl
@[simp] theorem matrix_neg (f : X ⟶ Y) : (-f).matrix = -f.matrix := rfl
@[simp] theorem matrix_sub (f g : X ⟶ Y) : (f-g).matrix = f.matrix - g.matrix := rfl

variable {S : Subring R}
theorem over.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f.over S) (hg : g.over S) :
    (f ≫ g).over S := by
  intro i j
  rw [matrix_comp, Matrix.mul_apply]
  exact S.sum_mem (fun k _ => S.mul_mem (hg _ k) (hf k _))

theorem over.zero : (0 : X ⟶ Y).over S := fun _ _ => S.zero_mem

theorem over.add {f g : X ⟶ Y} (hf : f.over S) (hg : g.over S) : (f+g).over S :=
  fun i j => S.add_mem (hf i j) (hg i j)

theorem over.neg {f : X ⟶ Y} (hf : f.over S) : (-f).over S :=
  fun i j => S.neg_mem (hf i j)

theorem over.sub {f g : X ⟶ Y} (hf : f.over S) (hg : g.over S) : (f-g).over S :=
  fun i j => S.sub_mem (hf i j) (hg i j)

end Hom

theorem over.id {S : Subring R} {X : Raw R} (hx : X.over S) :
    Hom.over (𝟙 X) S := hx

end Proj
end singleton

namespace Proj

variable {R : I → Type v} [∀ i, Ring (R i)]
  (C : Control R) [C.Exact]

/-- Pointwise evaluation, available for exact control. -/
@[instance_reducible]
def eval (i : I) : Proj C ⥤ Raw (R i) where
  obj X := Raw.mk (X.n i) (X.e i) (congrArg (fun a => a i) X.idem_eq)
  map f := Raw.hom (f.mat i)
    (congrArg (fun a => a i) f.right_eq) (congrArg (fun a => a i) f.left_eq)
  map_id X := Hom.ext_matrix (congrArg (fun a => a i) (Hom.mat_id X))
  map_comp f g := Hom.ext_matrix (congrArg (fun a => a i) (Hom.mat_comp f g))

instance (i : I) : (eval C i).Additive where
  map_add := Hom.ext_matrix (congrArg (fun a => a i) (Hom.mat_add ..))

@[simp] theorem matrix_eval_map {X Y : Proj C} (i : I) (f : X ⟶ Y) :
    ((eval C i).map f).matrix = f.mat i := rfl

end Proj
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer

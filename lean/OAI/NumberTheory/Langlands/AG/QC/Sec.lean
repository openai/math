module

public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import OAI.NumberTheory.Langlands.AG.QC.Unit

/-!
# Sections
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}

/-- A section of a quasi-coherent module, as compatible values at all
affine points. (This type is in `Type 1`. For schemes it can be shrunk to
`Type`.) -/
structure Sec (M : QC X) where
  /-- Evaluate at a point -/
  eval {A : CommAlgCat.{0} k} (x : X A) : M.obj x
  naturality {A B : CommAlgCat.{0} k} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    M.map φ h (eval x) = eval y

namespace Sec

attribute [simp] naturality

@[ext] lemma ext {s t : M.Sec} (h : ∀ A (x : X A), s.eval x = t.eval x) : s = t := by
  obtain ⟨s,_⟩ := s
  obtain ⟨t,_⟩ := t
  cases show @s = @t from funext fun A => funext (h A)
  rfl

@[simp] lemma eval_mk (f : ∀ {A} (x : X A), M.obj x) (h) (x : X A) :
    (mk f h).eval x = f x :=
  rfl

instance : Zero M.Sec := ⟨⟨fun _ => 0, by simp⟩⟩

instance : Add M.Sec := ⟨fun s t => ⟨fun x => s.eval x + t.eval x, by simp⟩⟩

instance : Neg M.Sec := ⟨fun s => ⟨fun x => -s.eval x, by simp⟩⟩

instance : Sub M.Sec := ⟨fun s t => ⟨fun x => s.eval x - t.eval x, by simp⟩⟩


@[simp] lemma eval_zero (x : X A) : (0 : M.Sec).eval x = 0 := rfl

@[simp] lemma eval_add (s t : M.Sec) (x : X A) :
    (s + t).eval x = s.eval x + t.eval x := rfl

@[simp] lemma eval_neg (s : M.Sec) (x : X A) :
    (-s).eval x = -s.eval x := rfl

@[simp] lemma eval_sub (s t : M.Sec) (x : X A) :
    (s - t).eval x = s.eval x - t.eval x := rfl

instance : AddCommGroup M.Sec where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul k M.Sec where
  smul r s := ⟨fun {A} x => algebraMap k A r • s.eval x, by
    intro _ _ _ _ φ _
    rw [map_smul', naturality, show φ _ = _ from φ.hom.commutes r]⟩

@[simp] lemma eval_smul (r : k) (s : M.Sec) (x : X A) :
    (r • s).eval x = algebraMap k A r • s.eval x := rfl

instance : Module k M.Sec where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  zero_smul _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_smul]
  smul_add _ _ _ := by ext; simp


/-- Evaluation as a semilinear map -/
def evalL (M : QC X) (x : X A) : M.Sec →ₛₗ[algebraMap k A] M.obj x where
  toFun s := s.eval x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalL_apply (s : M.Sec) (x : X A) : evalL M x s = s.eval x := rfl

@[simp] lemma eval_sum {ι : Type*} (t : Finset ι) (s : ι → M.Sec) (x : X A) :
    (∑ i ∈ t, s i).eval x = ∑ i ∈ t, (s i).eval x :=
  map_sum (evalL M x) _ _

/-- Morphism from unit -/
def hom (s : M.Sec) : unit X ⟶ M where
  app {A} x a := (a : A) • s.eval x
  app_add {A} x a b := add_smul (R := (A : Type)) a b (s.eval x)
  app_smul {_} x a b := mul_smul a b (s.eval x)
  naturality := by simp

@[simp] lemma hom_app (s : M.Sec) (x : X A) (a : A) :
    s.hom.app x a = a • s.eval x :=
  rfl

lemma unit_app (f : unit X ⟶ M) (x : X A) (a : A) :
    f.app x a = a • f.app x 1 := by
  rw [← f.app_smul]
  exact congrArg (f.app x) (mul_one a).symm

/-- Section corresponding to morphism from unit -/
def ofHom (f : unit X ⟶ M) : M.Sec where
  eval x := f.app x 1
  naturality := by
    intro _ _ _ _ φ _
    rw [← f.naturality, unit_map, show φ _ = _ from φ.hom.map_one]


@[simp] lemma eval_ofHom (f : unit X ⟶ M) (x : X A) :
    (ofHom f).eval x = f.app x 1 := rfl

@[simp] lemma hom_ofHom (f : unit X ⟶ M) : (ofHom f).hom = f :=
  hom_ext fun _ x a => (unit_app f x a).symm

@[simp] lemma ofHom_hom (s : M.Sec) : ofHom s.hom = s :=
  ext fun A x => one_smul A (s.eval x)

/-- Sections are equivalent to morphisms from the unit. -/
@[simps]
def ofHomEquiv (M : QC X) : (unit X ⟶ M) ≃ₗ[k] M.Sec where
  toFun := ofHom
  invFun := hom
  left_inv := hom_ofHom
  right_inv := ofHom_hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Image section -/
def map (f : M ⟶ N) (s : M.Sec) : N.Sec where
  eval x := f.app x (s.eval x)
  naturality := by intros; rw [← f.naturality, naturality]

@[simp] lemma eval_map (f : M ⟶ N) (s : M.Sec) (x : X A) :
    (map f s).eval x = f.app x (s.eval x) :=
  rfl

/-- Map on sections -/
def mapL (f : M ⟶ N) : M.Sec →ₗ[k] N.Sec where
  toFun := map f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] lemma mapL_apply (f : M ⟶ N) (s : M.Sec) : mapL f s = map f s := rfl


@[simp] lemma map_id (s : M.Sec) : map (𝟙 M) s = s := rfl

@[simp] lemma map_comp {P : QC X} (f : M ⟶ N) (g : N ⟶ P) (s : M.Sec) :
    map (f ≫ g) s = map g (map f s) :=
  rfl

@[simp] lemma hom_map (f : M ⟶ N) (s : M.Sec) : (map f s).hom = s.hom ≫ f :=
  hom_ext fun _ x a => (f.app_smul x a _).symm

lemma map_ofHom (f : M ⟶ N) (g : unit X ⟶ M) : map f (ofHom g) = ofHom (g ≫ f) :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Pullback of section -/
def pull (f : Y ⟶ X) (s : M.Sec) : ((QC.pull f).obj M).Sec where
  eval y := s.eval (f.app y)
  naturality := by simp

@[simp] lemma eval_pull (f : Y ⟶ X) (s : M.Sec) (y : Y A) :
    (pull f s).eval y = s.eval (f.app y) :=
  rfl

/-- Pullback on sections -/
def pullL (f : Y ⟶ X) (M : QC X) : M.Sec →ₗ[k] ((QC.pull f).obj M).Sec where
  toFun := pull f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pullL_apply (f : Y ⟶ X) (s : M.Sec) : pullL f M s = pull f s := rfl

lemma pull_map (f : Y ⟶ X) (g : M ⟶ N) (s : M.Sec) :
    pull f (map g s) = map ((QC.pull f).map g) (pull f s) :=
  rfl


lemma hom_pull (f : Y ⟶ X) (s : M.Sec) :
    (pull f s).hom = (QC.pull f).map s.hom :=
  rfl

lemma pull_id (s : M.Sec) : pull (𝟙 X) s = s := rfl

lemma pull_comp {Z : Space k} (f : Z ⟶ Y) (g : Y ⟶ X) (s : M.Sec) :
    pull (f ≫ g) s = pull f (pull g s) := rfl

end Sec
end OAI.NumberTheory.Langlands.AG.QC

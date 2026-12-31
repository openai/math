module

public import OAI.NumberTheory.Langlands.ED.Model.ClassicalPoints
public import OAI.NumberTheory.Langlands.ED.CurveMaps

/-!
# Group structure

We define the curve structure from the geometric fact that addition and
rotation are given by morphisms.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG
open scoped Classical

def Test (X : Space K0) : Prop :=
  ∀ f g : X ⟶ C, (∀ x : X BaseAlg, f.app x = g.app x) → f = g

class GroupReady : Prop where
  one : Test C
  two : Test (C ×ₛ C)
  three : Test ((C ×ₛ C) ×ₛ C)
  add : ∃ f : C ×ₛ C ⟶ C, ∀ x, group (f.app x) = group x.1 + group x.2
  rot : ∃ f : C ⟶ C, ∀ x, group (f.app x) = turn (group x)

variable {A B : CommAlgCat.{0} K0}

section Flip

open QC Line

set_option backward.isDefEq.respectTransparency.types false in
/-- The deck transformation. -/
def flipD : D ⟶ D where
  app p := ⟨p.1, -p.2⟩
  naturality φ p := by simp; rfl

lemma equation_flip (p : D A) :
    equation.eval (flipD.app p) = equation.eval p := by
  unfold equation
  erw [Sec.eval_sub, Sec.eval_sub]
  apply congrArg₂ (· - ·) _ rfl
  change TensorProduct.tmul A (-p.2) (-p.2) = TensorProduct.tmul A p.2 p.2
  rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

def invol : C ⟶ C := equation.zeros.lift (equation.zeros.ι ≫ flipD) fun p =>
  (equation_flip _).trans p.property

lemma Rep.invol {p : C A} {x t y} (h : Rep p x t y) :
    Rep (invol.app p) x t (-y) := by
  obtain ⟨e, rfl, rfl, rfl⟩ := h
  exact ⟨⟨e.coeffL⟩, rfl, rfl, (e.mul e).coeff_neg _⟩

@[simp] lemma invol_group (p) : group (invol.app p) = -group p := by
  obtain ⟨q, rfl⟩ := realize_surj p
  rw [group_realize, ← Equiv.eq_symm_apply]
  cases q with
  | zero => exact rep_zero.invol.eq (by rw [neg_zero]; exact rep_zero)
  | some x y h =>
    apply (rep_some h).invol.eq
    rw [← negY x y]
    exact rep_some ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h)

end Flip

variable {X : Space K0}

def nul (X : Space K0) : X ⟶ C where
  app _ := origin _
  naturality _ _ := (map_origin _).symm

@[simp] lemma nul_group (x : X BaseAlg) : group ((nul X).app x) = 0 := group_realize 0

lemma Test.on (h : Test X) (x : X A) (f g : X ⟶ C)
    (eq : ∀ p, group (f.app p) = group (g.app p)) :
    f.app x = g.app x := by rw [h f g (fun p => group.injective (eq p))]

variable [GroupReady]

def plus := GroupReady.add.choose
def rot := GroupReady.rot.choose
def plus' (f g : X ⟶ C) := Space.prod.lift f g ≫ plus

@[simp] lemma plus_group (p) :
    group (plus.app p) = group p.1 + group p.2 := GroupReady.add.choose_spec p
@[simp] lemma rot_group (p) :
    group (rot.app p) = turn (group p) := GroupReady.rot.choose_spec p
@[simp] lemma plus'_group (f g : X ⟶ C) (p) :
    group ((plus' f g).app p) = group (f.app p) + group (g.app p) := plus_group _

open Space.prod

local instance : Zero (C A) := ⟨origin _⟩
local instance : Neg (C A) := ⟨invol.app⟩
local instance : Add (C A) := ⟨fun x y => plus.app (x, y)⟩

instance : AddCommGroup (C A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_zero x := GroupReady.one.on x (plus' (𝟙 _) (nul _)) (𝟙 _) (by simp)
  zero_add x := GroupReady.one.on x (plus' (nul _) (𝟙 _)) (𝟙 _) (by simp)
  neg_add_cancel x := GroupReady.one.on x (plus' invol (𝟙 _)) (nul _) (by simp)
  add_comm x y := GroupReady.two.on (x, y) plus (plus' snd fst) (by simp [add_comm])
  add_assoc x y z := GroupReady.three.on ((x, y), z) (plus' (fst ≫ plus) snd)
    (plus' (fst ≫ fst) (plus' (fst ≫ snd) snd)) (by simp [add_assoc])

lemma rot_add (x y : C A) : rot.app (x + y) = rot.app x + rot.app y :=
  GroupReady.two.on (x, y) (plus ≫ rot) (plus' (fst ≫ rot) (snd ≫ rot)) (by simp [turn_add])

lemma rot_rot (x : C A) : rot.app (rot.app x) = -x :=
  GroupReady.one.on x (rot ≫ rot) invol (by simp [turn_twice])

lemma map_plus (φ : A ⟶ B) (x y : C A) :
    C.map φ (x+y) = C.map φ x + C.map φ y :=
  (plus.naturality φ (x, y)).symm

def rotation : C A →+ C A := AddMonoidHom.mk' rot.app rot_add

local instance : SMul GaussianInt (C A) :=
  ⟨fun z x => z.re • x + z.im • rotation x⟩

lemma smul (z : GaussianInt) (x : C A) :
    z • x = z.re • x + z.im • rotation x := rfl

instance : Module GaussianInt (C A) where
  one_smul x := by simp [smul]
  zero_smul x := by simp [smul]
  smul_zero z := by simp [smul]
  add_smul z w x := by simp [smul, add_smul]; abel
  smul_add z x y := by simp [smul, smul_add]; abel
  mul_smul z w x := by
    simp [smul, add_smul, smul_add, smul_smul]
    rw [show rotation (rotation x) = _ from rot_rot x]
    simp
    abel

lemma map_smul (φ : A ⟶ B) (z : GaussianInt) (x : C A) :
    C.map φ (z • x) = z • C.map φ x := by
  let f := AddMonoidHom.mk' (C.map φ) (map_plus φ)
  change f _ = _
  rw [smul, map_add, map_zsmul, map_zsmul,
    show f (rotation x) = rotation (f x) from (rot.naturality φ x).symm]
  rfl

/-- The model with the group law. -/
@[instance_reducible]
def curve : Curve where
  E := C
  e_map_add := map_plus
  e_map_smul := map_smul

end OAI.NumberTheory.Langlands.ED.Model

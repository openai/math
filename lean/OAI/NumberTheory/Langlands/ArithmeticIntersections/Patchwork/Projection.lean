module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Specs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Matrix
public import OAI.NumberTheory.Langlands.LabelRows
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Raw sensor matrix representations

Paper 1, realization connector pricing. For each old base row with sensor,
project an arrow to a matrix on the sensor's alphabet by actually sending a gate
to its representative (a permutation eventually).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Filter
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I : Type} {S : Specs I}

/-- Target category/representation for projecting sensor arrows at a fixed index.
Parameter `L` is used to give access to the labelled-category API. -/
structure Projection (L : LabelCat C S.sensors) (i : I) where
  D : Ac.{0}
  [tensor : Tensor D]
  F : TFun C D

attribute [instance] Projection.tensor

namespace Projection

variable [Rows C] {L : LabelCat C S.sensors} [L.Law]
variable {i : I} (P : Projection L i)

@[instance_reducible] def space (A : Row L.cat) : Space P.D :=
  ⟨A.lLab.flat.abc i, P.F A.lBase.obj⟩

def mul (A B : Row L.cat) :
    (P.space A * P.space B).Iso (P.space (A * B)) :=
  ⟨Equiv.refl _, P.F.mul A.lBase.obj B.lBase.obj⟩

def unit : Space.Iso 1 (P.space 1) :=
  ⟨Equiv.refl _, P.F.unit⟩

section
variable (A B : Row L.cat)

def basic (g : GA A.lLab B.lLab) :
    Mor A.lBase.obj B.lBase.obj →+ Mat (P.space A) (P.space B) :=
  AddMonoidHom.mk' (fun f => Mat.jump (g.rep i) (P.F.map f)) fun f f' =>
    Mat.ext fun x y => by
      simp only [Mat.add_apply, Mat.jump, AF.map_add]
      split
      · rfl
      · simp

/-- Matrix at this index. -/
def map : Mor A.obj B.obj →+ Mat (P.space A) (P.space B) :=
  (Finsupp.liftAddHom (P.basic A B)).comp (L.decode A.pure B.pure).toAddMonoidHom

theorem map_single (g : GA A.lLab B.lLab) (f) :
    P.map A B (L.single A.pure B.pure g f) =
      Mat.jump (g.rep i) (P.F.map f) := by
  unfold map
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, LabelCat.decode_single,
      Finsupp.liftAddHom_apply_single]
  rfl

end

theorem map_aid (A : Row L.cat) :
    P.map A A (aid _) = .id _ := by
  erw [L.aid_eq A.pure, P.map_single, AF.map_aid,
    funext (Specs.rep_id A.lLab i)]
  rfl

theorem map_seq (A B D : Row L.cat) (f : Mor A.obj B.obj) (g : Mor B.obj D.obj) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    P.map A D (f ≫ₐ g) = P.map A B f ≫ₛ P.map B D g := by
  induction f using L.mor_induction A.pure B.pure with
  | zero => filter_upwards with i P; simp
  | add _ _ hi hi' =>
    filter_upwards [hi, hi'] with i hi hi' P
    rw [Mor.add_seq, map_add, map_add, Mat.add_seq, hi, hi']
  | single e a =>
    induction g using L.mor_induction B.pure D.pure with
    | zero => filter_upwards with i P; simp
    | add _ _ hi hi' =>
      filter_upwards [hi, hi'] with i hi hi' P
      rw [Mor.seq_add, map_add, map_add, Mat.seq_add, hi, hi']
    | single e' b =>
      filter_upwards [(e.mark.seq e'.mark).ae] with i z P
      erw [L.single_seq, map_single, map_single, map_single, Mat.jump_seq, AF.map_seq,
        funext z]
      rfl

theorem mul_nat (A A' B B' : Row L.cat) (f : Mor A.obj A'.obj) (g : Mor B.obj B'.obj) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    P.map A A' f ⊗ₛ P.map B B' g ≫ₛ (P.mul A' B').hom =
        (P.mul A B).hom ≫ₛ P.map (A * B) (A' * B') (f ⊗ₐ g) := by
  induction f using L.mor_induction A.pure A'.pure with
  | zero => filter_upwards with i P; simp
  | add _ _ hi hi' =>
    filter_upwards [hi, hi'] with i hi hi' P
    erw [add_tMap, map_add, map_add, Mat.add_tensor, Mat.add_seq, hi, hi', Mat.seq_add]
  | single e a =>
    induction g using L.mor_induction B.pure B'.pure with
    | zero => filter_upwards with i P; simp
    | add _ _ hi hi' =>
      filter_upwards [hi, hi'] with i hi hi' P
      erw [tMap_add, map_add, map_add, Mat.tensor_add, Mat.add_seq, hi, hi', Mat.seq_add]
    | single e' b =>
      filter_upwards [(e.mark.tensor e'.mark).ae] with i z P
      erw [L.single_tensor, map_single, map_single, map_single, Mat.jump_tensor,
        funext z]
      erw [Space.Iso.hom, Space.Iso.hom, Mat.jump_seq, Mat.jump_seq]
      exact congrArg _ (P.F.mul_nat a b)

theorem assoc (A B D : Row L.cat) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    (P.mul A B).hom ⊗ₛ Mat.id _ ≫ₛ (P.mul (A * B) D).hom ≫ₛ
        P.map _ _ (Row.Iso.mulAssoc A B D).hom =
      (Space.Iso.assoc ..).hom ≫ₛ Mat.id _ ⊗ₛ (P.mul B D).hom ≫ₛ (P.mul A (B * D)).hom := by
  filter_upwards [(Specs.mark_assoc A.lLab B.lLab D.lLab).ae] with i z P
  erw [L.assoc_eq A.pure B.pure D.pure, map_single, funext z]
  simp only [Space.Iso.hom, Mat.id, Mat.jump_tensor, Mat.jump_seq]
  exact congrArg _ (P.F.assoc A.lBase.obj B.lBase.obj D.lBase.obj)

theorem braid (A B : Row L.cat) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    (P.mul A B).hom ≫ₛ P.map _ _ (Row.Iso.mulComm A B).hom =
        (Space.Iso.braid ..).hom ≫ₛ (P.mul B A).hom := by
  filter_upwards [(Specs.mark_braid A.lLab B.lLab).ae] with i z P
  erw [L.braid_eq A.pure B.pure, map_single, funext z]
  simp only [Space.Iso.hom, Mat.jump_seq]
  exact congrArg _ (P.F.braid A.lBase.obj B.lBase.obj)

theorem lunit (A : Row L.cat) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    (P.unit).hom ⊗ₛ Mat.id _ ≫ₛ (P.mul 1 A).hom ≫ₛ P.map _ _ (Row.Iso.oneMul A).hom =
        (Space.Iso.lunit _).hom := by
  filter_upwards [(Specs.mark_lUnit A.lLab).ae] with i z P
  erw [L.lunit_eq A.pure, map_single, funext z]
  simp only [Space.Iso.hom, Mat.id, Mat.jump_tensor, Mat.jump_seq]
  exact congrArg _ (P.F.lunit A.lBase.obj)

theorem runit (A : Row L.cat) :
    ∀ᶠ i in S.fog.f, ∀ P : Projection L i,
    Mat.id _ ⊗ₛ (P.unit).hom ≫ₛ (P.mul A 1).hom ≫ₛ P.map _ _ (Row.Iso.mulOne A).hom =
        (Space.Iso.runit _).hom := by
  filter_upwards [(Specs.mark_rUnit A.lLab).ae] with i z P
  erw [L.runit_eq A.pure, map_single, funext z]
  simp only [Space.Iso.hom, Mat.id, Mat.jump_tensor, Mat.jump_seq]
  exact congrArg _ (P.F.runit A.lBase.obj)

end Projection
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

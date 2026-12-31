module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.Hue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.CollarWings
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.LiteralWings

/-!
# Actors on painted families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare

open CategoryTheory.Langlands

open scoped Ac
open Beta BLine LForm BF Wings

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q R : FG C} {A : LForm P} {B : LForm Q} {D : LForm R}
  {X Y Z : Row (FB C)}

def doubleCoord (a : A.Coord X) (b : B.Coord Y) : (A.tensor B).Coord (X * Y) :=
  ⟨a.toChart.tensor b.toChart⟩

variable [LMS.CompletionTheory.{0}]

lemma place_two (a : A.Coord X) (b : B.Coord Y) (x : FB.system C X) (y : FB.system C Y) :
    Cell.tensor (a.place x) (b.place y) = (doubleCoord a b).place ((FB.system C).mul x y) := by
  apply EBT.Cell.ext
  rw [Cell.val_tensor, a.val_place, b.val_place, (doubleCoord a b).val_place, Row.val_asCell_mul]
  exact CForm.tensor_reframe ..

lemma dimmer (a : A.Coord X) (b : B.Coord Y) (d : D.Coord Z)
    (f : Wire X Y) (x : Cell A) (y : Cell B) (z : Cell D) :
    Cell.tensor (addImage a b f x y) z =
      addImage (doubleCoord a d) (doubleCoord b d) (pad f Z)
        (Cell.tensor x z) (Cell.tensor y z) := by
  obtain ⟨_,rfl⟩ := a.place.surjective x
  obtain ⟨_,rfl⟩ := b.place.surjective y
  obtain ⟨_,rfl⟩ := d.place.surjective z
  simp only [addImage, OrderIso.symm_apply_apply, place_two]
  rw [bring_mul]

variable [Subsingleton (Eval C)]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {b : Box K} {W : Wings b (FB.system C)} {c : K} (h : pt c ∈ b.trunk)
  {f : K → Wire X Y} (hf : W.Actor f)
  (u : A.Coord X) (v : B.Coord Y)
  {x : Collars b → Cell A} {y : Collars b → Cell B}

include hf

lemma Paint.act (hx : Paint W (collarStage h) .pos x)
    (hy : Paint W (collarStage h) .pos y) :
    Paint W (collarStage h) .pos (fun i => addImage u v (f (param c i)) (x i) (y i)) := by
  obtain ⟨_,D,one,hx,hy⟩ := hx.together hy
  obtain ⟨Z,⟨d⟩⟩ := D.exists_coord (by rw [one]; exact one_pos)
  refine ⟨_,D,one,?_⟩
  simp only [dimmer u v d]
  exact (hf.pad Z).insign h _ _ hx hy

lemma Hue.act (hx : Hue W (collarStage h) .pos x)
    (hy : Hue W (collarStage h) .pos y) :
    Hue W (collarStage h) .pos (fun i => addImage u v (f (param c i)) (x i) (y i)) := by
  intro ε he
  obtain ⟨_,_,hu,hv,a⟩ := hx.pair hy he
  exact ⟨_,hu.act h hf u v hv,fun i hi => (rdist_addImage ..).trans (a i hi)⟩

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

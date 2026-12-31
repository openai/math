module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ShiftPower

/-! Specialization to one place: the functor preserves timing feasibility. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

variable {R : Arith} [SlopeTensor R] {W : Set R.Place} (v : W) [v.val.Central]
  {X Y Z H : R.boundCat W}

theorem atPlace_eq (f : Mor X Y) : atPlace v f = (v.val.showT v.property).map f := rfl

theorem atPlace_incl {X Y : R.B} (f : Mor X Y) :
    atPlace v ((R.bound W).incl.map f) = v.val.atL.map f :=
  v.val.showT_incl v.property f

set_option backward.isDefEq.respectTransparency.types false in
theorem atPlace_zero : atPlace v (0 : Mor X Y) = 0 := (v.val.showT v.property).map_zero ..

set_option backward.isDefEq.respectTransparency.types false in
theorem atPlace_add (f g : Mor X Y) : atPlace v (f + g) = atPlace v f + atPlace v g :=
  (v.val.showT v.property).map_add ..

theorem atPlace_id (X : R.boundCat W) : atPlace v (aid X) = aid _ :=
  (v.val.showT v.property).map_aid ..

theorem atPlace_seq (f : Mor X Y) (g : Mor Y Z) :
    atPlace v (f ≫ₐ g) = atPlace v f ≫ₐ atPlace v g :=
  (v.val.showT v.property).map_seq ..

theorem atPlace_tensor (f : Mor X Y) (g : Mor Z H) :
    atPlace v (f ⊗ₐ g) = atPlace v f ⊗ₐ atPlace v g :=
  v.val.showing_tensor
    (v.val.visible_of_inBounds v.property f.2)
    (v.val.visible_of_inBounds v.property g.2)

/-- If the bounded generic arrow agrees with the integral one under the hood. -/
theorem atPlace_integral {f : Mor X Y} (x : Mor (C := R.B) X Y)
    (hx : Bundle.map X Y x = f.1) :
    atPlace v f = v.val.atL.map x := by
  have e : (R.bound W).incl.map x = f := Subtype.ext hx
  exact e ▸ atPlace_incl v x

theorem atPlace_assoc (X Y Z : R.boundCat W) :
    atPlace v (tAssoc X Y Z).hom = (tAssoc _ _ _).hom :=
  atPlace_integral v (tAssoc (C := R.B) X Y Z).hom (Bundle.map_tAssoc_hom X Y Z)

theorem atPlace_braid (X Y : R.boundCat W) :
    atPlace v (tBraid X Y).hom = (tBraid _ _).hom :=
  atPlace_integral v (tBraid (C := R.B) X Y).hom (Bundle.map_tBraid_hom X Y)

theorem atPlace_lunit (X : R.boundCat W) :
    atPlace v (tLUnit X).hom = (tLUnit _).hom :=
  atPlace_integral v (tLUnit (C := R.B) X).hom (Bundle.map_tLUnit_hom X)

theorem atPlace_runit (X : R.boundCat W) :
    atPlace v (tRUnit X).hom = (tRUnit _).hom :=
  atPlace_integral v (tRUnit (C := R.B) X).hom (Bundle.map_tRUnit_hom X)

theorem atPlace_inl (X Y : R.boundCat W) :
    atPlace v (bip.inl : Mor X (bip X Y)) = bip.inl :=
  atPlace_integral v bip.inl (Bundle.map_inl X Y)

theorem atPlace_inr (X Y : R.boundCat W) :
    atPlace v (bip.inr : Mor Y (bip X Y)) = bip.inr :=
  atPlace_integral v bip.inr (Bundle.map_inr X Y)

theorem atPlace_fst (X Y : R.boundCat W) :
    atPlace v (bip.fst : Mor (bip X Y) X) = bip.fst :=
  atPlace_integral v bip.fst (Bundle.map_fst X Y)

theorem atPlace_snd (X Y : R.boundCat W) :
    atPlace v (bip.snd : Mor (bip X Y) Y) = bip.snd :=
  atPlace_integral v bip.snd (Bundle.map_snd X Y)

abbrev stampAt : Tensor.OnStamp (Tensor.stamp (R.boundCat W)) :=
  Tensor.onStamp v.val.L

def strictAt : Strict (R.boundCat W) (stampAt v) where
  map := atPlace v
  map_id := atPlace_id v
  map_add := atPlace_add v
  map_seq := atPlace_seq v
  map_tensor := atPlace_tensor v
  map_assoc := atPlace_assoc v
  map_braid := atPlace_braid v
  map_lunit := atPlace_lunit v
  map_runit := atPlace_runit v

variable {A B : Ports (R.boundCat W)}

theorem Runs.specialize {f} (hf : Runs A B f) :
    Runs (C := v.val.L) A B (atPlace v f) :=
  (strictAt v).runs hf

theorem Allowed.specialize {S L : Type} {F : Format S L} {σ f}
    (hf : Allowed (C := R.boundCat W) Bundle.BoundedSlopes A B F σ f) :
    Allowed (C := v.val.L) Bundle.BoundedSlopes A B F σ (fun i => atPlace v (f i)) :=
  ⟨hf.source, hf.target, hf.scores, fun i => (hf.runs i).specialize v⟩

theorem Config.Runs.specialize {S L : Type} {x : Config A.pos B.pos S L} {f}
    (hf : x.Runs A B f) :
    x.Runs (C := v.val.L) A B (fun i => atPlace v (f i)) :=
  fun i => (hf i).specialize v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

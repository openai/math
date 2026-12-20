module
public import OAI.NumberTheory.BSD.Cat.Slice
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Reduction to a tensor substage

Criterion lifting the tensor product to a slice closed under tensoring.
Used for reduction at a place: in the category of objects killed in a
fixed duration, the unit is not the ambient unit but its reduction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slice
open Obj Function

variable {C : Stage} [C.Tensor]

/-- Data of a tensor reduction. We specify also the needed invertibility for
tensoring the projection on the unit with any object of the slice. -/
structure Reduction (s : Slice C) where
  F : AddFun C C
  proj (X) : X ⟶ₒ F.obj X
  comp_proj {X Y} (f : X ⟶ₒ Y) : F.map f ∘ₒ proj X = proj Y ∘ₒ f
  surj (X) : Surjective (proj X)
  tens (X Y) : F.obj (X ⊗ₒ Y) ≅ₒ F.obj X ⊗ₒ F.obj Y
  tens_proj (X Y) : (tens X Y).hom ∘ₒ proj (X ⊗ₒ Y) = proj X ⊗ₕ proj Y
  ok (X) : s.ok (F.obj X)
  ok_tens {X Y} (hx : s.ok X) (hy : s.ok Y) : s.ok (X ⊗ₒ Y)
  bij_unit_left {X} (hx : s.ok X) : Bijective (proj C.unit ⊗ₕ X.id)
  bij_unit_right {X} (hx : s.ok X) : Bijective (X.id ⊗ₕ proj C.unit)

namespace Reduction
variable {s : Slice C} (r : s.Reduction) {W X Y Z : C.Obj}

abbrev u := r.F.obj C.unit

def l (hx : s.ok X) : r.u ⊗ₒ X ≅ₒ X :=
  (Iso.symm ⟨_, r.bij_unit_left hx⟩).trans X.unitLeft

def d (hx : s.ok X) : X ⊗ₒ r.u ≅ₒ X :=
  (Iso.symm ⟨_, r.bij_unit_right hx⟩).trans X.unitRight

omit [C.Tensor] in
private lemma cancel {f : X ⟶ₒ Y} (hf : Surjective f) {g h : Y ⟶ₒ Z}
    (he : g ∘ₒ f = h ∘ₒ f) : g = h := by
  apply Hom.ext
  rintro y
  obtain ⟨x, rfl⟩ := hf y
  exact DFunLike.congr_fun he x

omit [C.Tensor] in
private lemma cancelIso (e : X ≅ₒ Y) (f : X ≅ₒ Z) :
    (e.symm.trans f).hom ∘ₒ e.hom = f.hom := by
  apply Hom.ext
  intro x
  exact congrArg f (e.symm_apply_apply x)

lemma l_proj_id (hx : s.ok X) :
    (r.l hx).hom ∘ₒ r.proj C.unit ⊗ₕ X.id = X.unitLeft.hom :=
  cancelIso ⟨_, r.bij_unit_left hx⟩ _

lemma d_proj_id (hx : s.ok X) :
    (r.d hx).hom ∘ₒ X.id ⊗ₕ r.proj C.unit = X.unitRight.hom :=
  cancelIso ⟨_, r.bij_unit_right hx⟩ _

lemma l_proj (hy : s.ok Y) (f : X ⟶ₒ Y) :
    (r.l hy).hom ∘ₒ r.proj C.unit ⊗ₕ f = f ∘ₒ X.unitLeft.hom := by
  rw [← unitLeft_nat, ← r.l_proj_id hy, Hom.assoc, ← Hom.tens_comp]
  rfl

lemma d_proj (hy : s.ok Y) (f : X ⟶ₒ Y) :
    (r.d hy).hom ∘ₒ f ⊗ₕ r.proj C.unit = f ∘ₒ X.unitRight.hom := by
  rw [← unitRight_nat, ← r.d_proj_id hy, Hom.assoc, ← Hom.tens_comp]
  rfl

lemma l_nat (hx : s.ok X) (hy : s.ok Y) (f : X ⟶ₒ Y) :
    (r.l hy).hom ∘ₒ r.u.id ⊗ₕ f = f ∘ₒ (r.l hx).hom := by
  apply cancel (r.bij_unit_left hx).2
  rw [Hom.assoc, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id, l_proj,
    Hom.assoc, l_proj_id]

lemma d_nat (hx : s.ok X) (hy : s.ok Y) (f : X ⟶ₒ Y) :
    (r.d hy).hom ∘ₒ f ⊗ₕ r.u.id = f ∘ₒ (r.d hx).hom := by
  apply cancel (r.bij_unit_right hx).2
  rw [Hom.assoc, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id, d_proj,
    Hom.assoc, d_proj_id]

lemma tri (hx : s.ok X) (hy : s.ok Y) :
    X.id ⊗ₕ (r.l hy).hom ∘ₒ (X.assoc r.u Y).hom = (r.d hx).hom ⊗ₕ Y.id := by
  let e : X ⊗ₒ C.unit ≅ₒ X ⊗ₒ r.u := ⟨_, r.bij_unit_right hx⟩
  have hs : Surjective ((X.id ⊗ₕ r.proj C.unit) ⊗ₕ Y.id) :=
    (e.tens (.refl Y)).surjective
  apply cancel hs
  rw [Hom.assoc, Obj.assoc_nat, ← Hom.assoc, ← Hom.tens_comp, l_proj_id,
    ← Hom.tens_comp, d_proj_id]
  exact Tensor.triangle X Y

lemma natural {X' Y' : C.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (r.tens X' Y').hom ∘ₒ r.F.map (f ⊗ₕ g) =
      r.F.map f ⊗ₕ r.F.map g ∘ₒ (r.tens X Y).hom := by
  apply cancel (r.surj _)
  rw [Hom.assoc, comp_proj, ← Hom.assoc, tens_proj,
    Hom.assoc, tens_proj, ← Hom.tens_comp, ← Hom.tens_comp,
    comp_proj, comp_proj]

lemma assoc (X Y Z : C.Obj) :
    (r.F.obj X).id ⊗ₕ (r.tens Y Z).hom ∘ₒ
      (r.tens X (Y ⊗ₒ Z)).hom ∘ₒ r.F.map (X.assoc Y Z).hom =
    ((r.F.obj X).assoc (r.F.obj Y) (r.F.obj Z)).hom ∘ₒ
      (r.tens X Y).hom ⊗ₕ (r.F.obj Z).id ∘ₒ (r.tens (X ⊗ₒ Y) Z).hom := by
  apply cancel (r.surj _)
  simp only [Hom.assoc]
  rw [comp_proj, ← Hom.assoc (r.tens _ _).hom, tens_proj, ← Hom.assoc,
    ← Hom.tens_comp, tens_proj, tens_proj, ← Hom.tens_comp, tens_proj,
    Obj.assoc_nat]
  rfl

lemma braid (X Y : C.Obj) :
    (r.tens Y X).hom ∘ₒ r.F.map (X.braid Y).hom =
    ((r.F.obj X).braid (r.F.obj Y)).hom ∘ₒ (r.tens X Y).hom := by
  apply cancel (r.surj _)
  rw [Hom.assoc, comp_proj, ← Hom.assoc, tens_proj, Hom.assoc, tens_proj, Obj.braid_nat]

lemma unitLeft (X : C.Obj) :
    r.F.map X.unitLeft.hom = (r.l (r.ok X)).hom ∘ₒ (r.tens C.unit X).hom := by
  apply cancel (r.surj _)
  rw [comp_proj, Hom.assoc, tens_proj, l_proj]

lemma unitRight (X : C.Obj) :
    r.F.map X.unitRight.hom = (r.d (r.ok X)).hom ∘ₒ (r.tens X C.unit).hom := by
  apply cancel (r.surj _)
  rw [comp_proj, Hom.assoc, tens_proj, d_proj]

variable [s.Law]

@[implicit_reducible] def bin (x y : s.stage.Obj) : s.stage.Obj :=
  s.wrap _ (r.ok_tens (s.ok_forget x) (s.ok_forget y))

/-- The tensor on the slice. Tensor/assoc/braid inherited, unit `r.u`. -/
@[implicit_reducible] def tensor : s.stage.Tensor where
  obj := r.bin
  unit := s.wrap r.u (r.ok _)
  map f g := s.preimage (s.forget.map f ⊗ₕ s.forget.map g)
  assoc x y z := s.preimageIso (Obj.assoc (s.forget.obj x) (s.forget.obj y) (s.forget.obj z))
  braid x y := s.preimageIso (Obj.braid (s.forget.obj x) (s.forget.obj y))
  unitLeft x := s.preimageIso (r.l (s.ok_forget x))
  unitRight x := s.preimageIso (r.d (s.ok_forget x))
  map_id x y := s.forget.injective_map <|
    id_tens_id (s.forget.obj x) (s.forget.obj y)
  map_comp f' f g' g := s.forget.injective_map <|
    Hom.tens_comp (s.forget.map f') (s.forget.map f) (s.forget.map g') (s.forget.map g)
  add_map f f' g := s.forget.injective_map <|
    Hom.add_tens (s.forget.map f) (s.forget.map f') (s.forget.map g)
  map_add f g g' := s.forget.injective_map <|
    Hom.tens_add (s.forget.map f) (s.forget.map g) (s.forget.map g')
  assoc_nat f g h := s.forget.injective_map <|
    Obj.assoc_nat (s.forget.map f) (s.forget.map g) (s.forget.map h)
  braid_nat f g := s.forget.injective_map <|
    Obj.braid_nat (s.forget.map f) (s.forget.map g)
  unitLeft_nat f := s.forget.injective_map <|
    r.l_nat (s.ok_forget _) (s.ok_forget _) (s.forget.map f)
  unitRight_nat f := s.forget.injective_map <|
    r.d_nat (s.ok_forget _) (s.ok_forget _) (s.forget.map f)
  pentagon w x y z := s.forget.injective_map <|
    Tensor.pentagon (s.forget.obj w) (s.forget.obj x) (s.forget.obj y) (s.forget.obj z)
  triangle x y := s.forget.injective_map <|
    r.tri (s.ok_forget x) (s.ok_forget y)
  symmetry x y := s.forget.injective_map <|
    Tensor.symmetry (s.forget.obj x) (s.forget.obj y)
  hexagon x y z := s.forget.injective_map <|
    Tensor.hexagon (s.forget.obj x) (s.forget.obj y) (s.forget.obj z)
  rexact x _ _ _ _ _ e :=
    have h := Tensor.rexact (s.forget.obj x) (s.forget.map_rexact e)
    ⟨(s.forget_exact _ _).mp h.1, h.2⟩

/-- Lifted reduction functor. -/
@[implicit_reducible] def lift : AddFun C s.stage :=
  s.lift r.F r.ok

instance [r.F.RExact] : r.lift.RExact :=
  inferInstanceAs (s.lift r.F r.ok).RExact

set_option backward.isDefEq.respectTransparency false in
/-- Reduction is monoidal; the comparison tensorator forgets to `r.tens`. -/
@[implicit_reducible] def monoidal :
    letI := r.tensor; r.lift.Monoidal :=
  letI := r.tensor
  { tens := fun X Y => s.preimageIso (r.tens X Y)
    unit := Iso.refl _
    naturality := fun f g => s.forget.injective_map (r.natural f g)
    assoc := fun X Y Z => s.forget.injective_map (r.assoc X Y Z)
    braid := fun X Y => s.forget.injective_map (r.braid X Y)
    unitLeft := fun X => by
      change _ = _ ∘ₒ s.stage.unit.id ⊗ₕ _ ∘ₒ _
      rw [id_tens_id, Hom.id_comp]
      exact s.forget.injective_map (r.unitLeft X)
    unitRight := fun X => by
      change _ = _ ∘ₒ _ ⊗ₕ s.stage.unit.id ∘ₒ _
      rw [id_tens_id, Hom.id_comp]
      exact s.forget.injective_map (r.unitRight X) }

end Reduction
end OAI.NumberTheory.ShaFiniteness.Stage.Slice

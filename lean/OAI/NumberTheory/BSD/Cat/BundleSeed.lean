module
public import OAI.NumberTheory.BSD.Cat.Seed
public import OAI.NumberTheory.BSD.C03.Ops

/-!
# The additive seed of bundles

On any coherent arithmetic category `A`, bundle operations give a
seed `A.bundleSeed` with models:

* `A.objModel` in the arithmetic category (full and faithful; every
  object a quotient),
* `A.fiberModel` in the generic category (faithful; generating in the
  trimmed case).

Objects, arrows, the primitive operations and both projections
agree definitionally with the bundle API. Here are also identity
conversions for crossing the API boundary in the object and arrow
types: `B.asSeed`, `f.asSeed` go to seed types; `A.unseed`,
`A.unseedMap` go to bundle types. Isomorphisms convert with
`i.asSeed` and `A.unseedIso` (only guaranteed definitionally forward
on homs).

See also `OAI.NumberTheory.BSD.Cat.BundleTensor`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC

open ShaFiniteness Stage
open scoped AddSeed

@[implicit_reducible]
def bundleSeed (A : AC) : AddSeed where
  Obj := A.Bundle
  nonempty := ⟨.pi (Empty.elim)⟩
  Hom := Bundle.Hom
  id B := B.id
  comp g f := g.comp f
  prod := Bundle.prod
  fst := Bundle.fst
  snd := Bundle.snd
  inl := Bundle.inl
  inr := Bundle.inr
  id_comp := Bundle.Hom.id_comp
  comp_id := Bundle.Hom.comp_id
  assoc := Bundle.Hom.comp_assoc
  add_comp := Bundle.Hom.add_comp
  comp_add := Bundle.Hom.comp_add
  fst_inl := Bundle.fst_inl
  fst_inr := Bundle.fst_inr
  snd_inl := Bundle.snd_inl
  snd_inr := Bundle.snd_inr
  total := Bundle.biprod_eq

variable (A : AC)

@[implicit_reducible]
def objModel : A.bundleSeed.Model A.C where
  obj := Bundle.obj
  map := Bundle.Hom.obj
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

@[implicit_reducible]
def fiberModel : A.bundleSeed.Model A.G where
  obj := Bundle.fiber
  map := Bundle.Hom.fiber
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

theorem objModel_prodIso (X Y) :
    A.objModel.prodIso X Y = Obj.Iso.refl (A.objModel.obj (A.bundleSeed.prod X Y)) := rfl

theorem fiberModel_prodIso (X Y) :
    A.fiberModel.prodIso X Y = Obj.Iso.refl (A.fiberModel.obj (A.bundleSeed.prod X Y)) := rfl

variable {A}

abbrev Bundle.asSeed (X : A.Bundle) : A.bundleSeed.Obj := X
abbrev Bundle.Hom.asSeed {X Y : A.Bundle} (f : X ⟶ᵦ Y) : X.asSeed ⟶ₚ Y.asSeed := f

def Bundle.Iso.asSeed {X Y : A.Bundle} (i : X ≅ᵦ Y) : X.asSeed ≅ₚ Y.asSeed where
  hom := i.hom
  inv := i.symm.hom
  hom_inv := i.hom_symm_hom
  inv_hom := i.symm_hom_hom

variable (A)

abbrev unseed (X : A.bundleSeed.Obj) : A.Bundle := X
abbrev unseedMap {X Y : A.bundleSeed.Obj} (f : X ⟶ₚ Y) : A.unseed X ⟶ᵦ A.unseed Y := f

def unseedIso {X Y : A.bundleSeed.Obj} (i : X ≅ₚ Y) : A.unseed X ≅ᵦ A.unseed Y where
  obj := A.objModel.mapIso i
  fiber := A.fiberModel.mapIso i
  comm := (A.unseedMap i.hom).comm

theorem objModel_faithful : A.objModel.Faithful :=
  fun _ _ _ _ => Bundle.Hom.ext

theorem objModel_full : A.objModel.Full :=
  fun X _ f => ⟨(A.unseed X).ofObj _ f, rfl⟩

theorem objModel_covers : A.objModel.Covers := by
  intro Y
  obtain ⟨X, hX, f, hf⟩ := A.exists_cover Y
  exact ⟨Bundle.mkObj A X hX, f, hf⟩

theorem fiberModel_faithful : A.fiberModel.Faithful :=
  fun _ _ _ _ => Bundle.Hom.ext_fiber

theorem fiberModel_generates [A.Trimmed] : A.fiberModel.Generates :=
  fun Y => Trimmed.subquot Y

theorem bundle_skeleton :
    ∃ (ι : Type 1) (Y : ι → A.Bundle), ∀ B, ∃ i, Nonempty (B ≅ᵦ Y i) := by
  obtain ⟨ι, X, h⟩ := Bounded.skeleton (C := A.C)
  let Y (i : {j // TF (X j)}) := Bundle.mkObj A (X i.val) i.property
  refine ⟨_, Y, fun B => ?_⟩
  obtain ⟨j, ⟨e⟩⟩ := h B.obj
  let i : {j // TF (X j)} := ⟨j, B.free.of_injective e.symm.hom e.symm.injective⟩
  exact ⟨i, ⟨B.ofIso (Y i) e⟩⟩

theorem bundleSeed_essSmall : A.bundleSeed.EssSmall := by
  obtain ⟨ι, Y, h⟩ := A.bundle_skeleton
  refine ⟨ι, Y, fun B => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := h B
  exact ⟨i, ⟨e.asSeed⟩⟩

end OAI.NumberTheory.BSD.AC

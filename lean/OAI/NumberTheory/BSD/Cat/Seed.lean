module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

/-!
# Additive generators

To present abelian categories by generators with subobject data, we use
a category `S : OAI.NumberTheory.ShaFiniteness.AddSeed` of generator labels and wires. It is pre-additive,
nonempty and has binary biproducts. `S.Model C` is an additive functor into a
`C : OAI.NumberTheory.ShaFiniteness.Stage`. `S.AddFun T` (i.e., `OAI.NumberTheory.ShaFiniteness.AddSeed.AddFun S T`) is the analogous
notion for an AddSeed target.

Notation, after `open scoped OAI.NumberTheory.ShaFiniteness.AddSeed` or `open OAI.NumberTheory.ShaFiniteness.AddSeed`:

* `X ⟶ₚ Y` for `S.Hom X Y`; `g ∘ₚ f` for `S.comp g f`.
* `X ≅ₚ Y` for `S.Iso X Y`.

As for Stage, arrows compose right-to-left; iso transitivity left-to-right.
For example `S.assoc h g f : (h ∘ₚ g) ∘ₚ f = h ∘ₚ g ∘ₚ f`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
universe u v

set_option linter.checkUnivs false in
/-- A category of generator labels and wires for abelian category presentations. -/
structure AddSeed where
  Obj : Type u
  nonempty : Nonempty Obj
  Hom : Obj → Obj → Type v
  [group (X Y : Obj) : AddCommGroup (Hom X Y)]

  id (X : Obj) : Hom X X
  comp {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y) : Hom X Z
  prod (X Y : Obj) : Obj
  fst (X Y : Obj) : Hom (prod X Y) X
  snd (X Y : Obj) : Hom (prod X Y) Y
  inl (X Y : Obj) : Hom X (prod X Y)
  inr (X Y : Obj) : Hom Y (prod X Y)

  id_comp {X Y} (f : Hom X Y) : comp (id Y) f = f
  comp_id {X Y} (f : Hom X Y) : comp f (id X) = f
  assoc {X Y Z W} (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    comp (comp h g) f = comp h (comp g f)
  add_comp {X Y Z} (g g' : Hom Y Z) (f : Hom X Y) :
    comp (g + g') f = comp g f + comp g' f
  comp_add {X Y Z} (g : Hom Y Z) (f f' : Hom X Y) :
    comp g (f + f') = comp g f + comp g f'

  fst_inl (X Y) : comp (fst X Y) (inl X Y) = id X
  fst_inr (X Y) : comp (fst X Y) (inr X Y) = 0
  snd_inl (X Y) : comp (snd X Y) (inl X Y) = 0
  snd_inr (X Y) : comp (snd X Y) (inr X Y) = id Y
  total (X Y) : comp (inl X Y) (fst X Y) + comp (inr X Y) (snd X Y) = id (prod X Y)

namespace AddSeed
attribute [instance] nonempty group
attribute [simp] id_comp comp_id fst_inl fst_inr snd_inl snd_inr total

scoped infixr:25 " ⟶ₚ " => AddSeed.Hom _
scoped infixr:80 " ∘ₚ " => AddSeed.comp _

variable (S : AddSeed) {X Y Z W : S.Obj}

/-! ## Basic arrow calculus -/

@[simp]
theorem comp_zero (f : Y ⟶ₚ Z) : f ∘ₚ (0 : X ⟶ₚ Y) = 0 :=
  add_left_cancel (a := f ∘ₚ (0 : X ⟶ₚ Y)) <| by rw [← S.comp_add, add_zero, add_zero]

@[simp]
theorem zero_comp (f : X ⟶ₚ Y) : (0 : Y ⟶ₚ Z) ∘ₚ f = 0 :=
  add_left_cancel (a := (0 : Y ⟶ₚ Z) ∘ₚ f) <| by rw [← S.add_comp, add_zero, add_zero]

def compHom (g : Y ⟶ₚ Z) : (X ⟶ₚ Y) →+ (X ⟶ₚ Z) :=
  { toFun := S.comp g
    map_zero' := S.comp_zero _
    map_add' := S.comp_add g }

def precompHom (f : X ⟶ₚ Y) : (Y ⟶ₚ Z) →+ (X ⟶ₚ Z) :=
  { toFun := (· ∘ₚ f)
    map_zero' := S.zero_comp _
    map_add' := fun _ _ => S.add_comp _ _ _ }

@[simp]
theorem neg_comp (g : Y ⟶ₚ Z) (f : X ⟶ₚ Y) :
    (-g) ∘ₚ f = -(g ∘ₚ f) :=
  map_neg (S.precompHom f) g

@[simp]
theorem comp_neg (g : Y ⟶ₚ Z) (f : X ⟶ₚ Y) :
    g ∘ₚ (-f) = -(g ∘ₚ f) :=
  map_neg (S.compHom g) f

theorem sub_comp (g g' : Y ⟶ₚ Z) (f : X ⟶ₚ Y) :
    (g - g') ∘ₚ f = g ∘ₚ f - g' ∘ₚ f :=
  map_sub (S.precompHom f) g g'

theorem comp_sub (g : Y ⟶ₚ Z) (f f' : X ⟶ₚ Y) :
    g ∘ₚ (f - f') = g ∘ₚ f - g ∘ₚ f' :=
  map_sub (S.compHom g) f f'

theorem prod_ext {f g : X ⟶ₚ S.prod Y Z}
    (hl : S.fst Y Z ∘ₚ f = S.fst Y Z ∘ₚ g)
    (hr : S.snd Y Z ∘ₚ f = S.snd Y Z ∘ₚ g) : f = g := by
  rw [← S.id_comp f, ← S.id_comp g, ← S.total,
      S.add_comp, S.add_comp, S.assoc, S.assoc, S.assoc, S.assoc, hl, hr]

theorem prod_ext' {f g : S.prod X Y ⟶ₚ Z}
    (hl : f ∘ₚ S.inl X Y = g ∘ₚ S.inl X Y)
    (hr : f ∘ₚ S.inr X Y = g ∘ₚ S.inr X Y) : f = g := by
  rw [← S.comp_id f, ← S.comp_id g, ← S.total,
      S.comp_add, S.comp_add, ← S.assoc, ← S.assoc, ← S.assoc, ← S.assoc, hl, hr]

def pair (f : X ⟶ₚ Y) (g : X ⟶ₚ Z) : X ⟶ₚ S.prod Y Z :=
  S.inl Y Z ∘ₚ f + S.inr Y Z ∘ₚ g

@[simp] theorem fst_pair (f : X ⟶ₚ Y) (g : X ⟶ₚ Z) :
    S.fst Y Z ∘ₚ S.pair f g = f := by
  simp [pair, S.comp_add, ← S.assoc]

@[simp] theorem snd_pair (f : X ⟶ₚ Y) (g : X ⟶ₚ Z) :
    S.snd Y Z ∘ₚ S.pair f g = g := by
  simp [pair, S.comp_add, ← S.assoc]

def copair (f : X ⟶ₚ Z) (g : Y ⟶ₚ Z) : S.prod X Y ⟶ₚ Z :=
  f ∘ₚ S.fst X Y + g ∘ₚ S.snd X Y

@[simp] theorem copair_inl (f : X ⟶ₚ Z) (g : Y ⟶ₚ Z) :
    S.copair f g ∘ₚ S.inl X Y = f := by
  simp [copair, S.add_comp, S.assoc]

@[simp] theorem copair_inr (f : X ⟶ₚ Z) (g : Y ⟶ₚ Z) :
    S.copair f g ∘ₚ S.inr X Y = g := by
  simp [copair, S.add_comp, S.assoc]

theorem pair_comp (f : Y ⟶ₚ Z) (g : Y ⟶ₚ W) (h : X ⟶ₚ Y) :
    S.pair f g ∘ₚ h = S.pair (f ∘ₚ h) (g ∘ₚ h) := by
  simp [pair, S.add_comp, S.assoc]

theorem comp_copair (h : Z ⟶ₚ W) (f : X ⟶ₚ Z) (g : Y ⟶ₚ Z) :
    h ∘ₚ S.copair f g = S.copair (h ∘ₚ f) (h ∘ₚ g) := by
  simp [copair, S.comp_add, S.assoc]

theorem pair_proj (f : X ⟶ₚ S.prod Y Z) :
    S.pair (S.fst _ _ ∘ₚ f) (S.snd _ _ ∘ₚ f) = f := by
  apply S.prod_ext <;> simp

theorem copair_inj (f : S.prod X Y ⟶ₚ Z) :
    S.copair (f ∘ₚ S.inl _ _) (f ∘ₚ S.inr _ _) = f := by
  apply S.prod_ext' <;> simp

def prodMap (f : X ⟶ₚ Z) (g : Y ⟶ₚ W) : S.prod X Y ⟶ₚ S.prod Z W :=
  S.pair (f ∘ₚ S.fst X Y) (g ∘ₚ S.snd X Y)

@[simp] theorem fst_prodMap (f : X ⟶ₚ Z) (g : Y ⟶ₚ W) :
    S.fst _ _ ∘ₚ S.prodMap f g = f ∘ₚ S.fst X Y := by simp [prodMap]

@[simp] theorem snd_prodMap (f : X ⟶ₚ Z) (g : Y ⟶ₚ W) :
    S.snd _ _ ∘ₚ S.prodMap f g = g ∘ₚ S.snd X Y := by simp [prodMap]

@[simp] theorem prodMap_inl (f : X ⟶ₚ Z) (g : Y ⟶ₚ W) :
    S.prodMap f g ∘ₚ S.inl X Y = S.inl _ _ ∘ₚ f := by
  simp [prodMap, S.pair_comp, S.assoc]
  simp [pair]

@[simp] theorem prodMap_inr (f : X ⟶ₚ Z) (g : Y ⟶ₚ W) :
    S.prodMap f g ∘ₚ S.inr X Y = S.inr _ _ ∘ₚ g := by
  simp [prodMap, S.pair_comp, S.assoc]
  simp [pair]

/-! ## Isomorphisms -/

structure Iso (X Y : S.Obj) where
  hom : X ⟶ₚ Y
  inv : Y ⟶ₚ X
  hom_inv : hom ∘ₚ inv = S.id Y
  inv_hom : inv ∘ₚ hom = S.id X

scoped infixr:25 " ≅ₚ " => AddSeed.Iso _

namespace Iso
variable {S}
attribute [simp] hom_inv inv_hom

@[ext]
theorem ext {i j : X ≅ₚ Y} (h : i.hom = j.hom) : i = j := by
  have e : i.inv = j.inv := by
    rw [← S.id_comp i.inv, ← j.inv_hom, S.assoc, ← h, i.hom_inv, S.comp_id]
  cases i; cases j; cases h; cases e; rfl

@[simp] theorem hom_inv_comp (i : X ≅ₚ Y) (f : Z ⟶ₚ Y) :
    i.hom ∘ₚ i.inv ∘ₚ f = f := by
  rw [← S.assoc, hom_inv, S.id_comp]

@[simp] theorem inv_hom_comp (i : X ≅ₚ Y) (f : Z ⟶ₚ X) :
    i.inv ∘ₚ i.hom ∘ₚ f = f := by
  rw [← S.assoc, inv_hom, S.id_comp]

@[simp] theorem comp_hom_inv (i : X ≅ₚ Y) (f : Y ⟶ₚ Z) :
    (f ∘ₚ i.hom) ∘ₚ i.inv = f := by
  rw [S.assoc, hom_inv, S.comp_id]

@[simp] theorem comp_inv_hom (i : X ≅ₚ Y) (f : X ⟶ₚ Z) :
    (f ∘ₚ i.inv) ∘ₚ i.hom = f := by
  rw [S.assoc, inv_hom, S.comp_id]

def refl (X : S.Obj) : X ≅ₚ X :=
  ⟨S.id _, S.id _, S.id_comp _, S.id_comp _⟩

def symm (i : X ≅ₚ Y) : Y ≅ₚ X :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

def trans (i : X ≅ₚ Y) (j : Y ≅ₚ Z) : X ≅ₚ Z :=
  ⟨j.hom ∘ₚ i.hom, i.inv ∘ₚ j.inv, by simp [S.assoc], by simp [S.assoc]⟩

@[simp] theorem refl_hom : (refl X).hom = S.id X := rfl
@[simp] theorem refl_inv : (refl X).inv = S.id X := rfl
@[simp] theorem symm_hom (i : X ≅ₚ Y) : i.symm.hom = i.inv := rfl
@[simp] theorem symm_inv (i : X ≅ₚ Y) : i.symm.inv = i.hom := rfl
@[simp] theorem trans_hom (i : X ≅ₚ Y) (j : Y ≅ₚ Z) :
    (i.trans j).hom = j.hom ∘ₚ i.hom := rfl
@[simp] theorem trans_inv (i : X ≅ₚ Y) (j : Y ≅ₚ Z) :
    (i.trans j).inv = i.inv ∘ₚ j.inv := rfl

end Iso

/-- The essential object size is at most Type 1. -/
def EssSmall : Prop :=
  ∃ (ι : Type 1) (Y : ι → S.Obj), ∀ X, ∃ i, Nonempty (X ≅ₚ Y i)

/-! ## Additive functors -/

structure AddFun (T : AddSeed) where
  obj : S.Obj → T.Obj
  map {X Y : S.Obj} : (X ⟶ₚ Y) → (obj X ⟶ₚ obj Y)
  map_id (X : S.Obj) : map (S.id X) = T.id _
  map_comp {X Y Z : S.Obj} (g : Y ⟶ₚ Z) (f : X ⟶ₚ Y) :
    map (g ∘ₚ f) = map g ∘ₚ map f
  map_add {X Y : S.Obj} (f g : X ⟶ₚ Y) : map (f + g) = map f + map g

namespace AddFun

variable {S} {T U : AddSeed} (F : S.AddFun T)

attribute [simp] map_id map_comp map_add

@[simp]
theorem map_zero : F.map (0 : X ⟶ₚ Y) = 0 :=
  add_left_cancel (a := F.map 0) (by rw [← F.map_add, add_zero, add_zero])

def mapHom : (X ⟶ₚ Y) →+ (F.obj X ⟶ₚ F.obj Y) :=
  ⟨⟨F.map, F.map_zero⟩, F.map_add⟩

@[simp] theorem map_neg (f : X ⟶ₚ Y) : F.map (-f) = -F.map f :=
  _root_.map_neg F.mapHom f

@[simp] theorem map_sub (f g : X ⟶ₚ Y) : F.map (f - g) = F.map f - F.map g :=
  _root_.map_sub F.mapHom f g

@[implicit_reducible] def id (S : AddSeed) : S.AddFun S :=
  ⟨_root_.id, _root_.id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

@[implicit_reducible] def comp (G : T.AddFun U) (F : S.AddFun T) : S.AddFun U where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id _ := by simp
  map_comp _ _ := by simp
  map_add _ _ := by simp

theorem id_obj (X : S.Obj) : (id S).obj X = X := rfl
theorem id_map (f : X ⟶ₚ Y) : (id S).map f = f := rfl
theorem comp_obj (G : T.AddFun U) (F : S.AddFun T) (X : S.Obj) :
    (G.comp F).obj X = G.obj (F.obj X) := rfl
theorem comp_map (G : T.AddFun U) (F : S.AddFun T) (f : X ⟶ₚ Y) :
    (G.comp F).map f = G.map (F.map f) := rfl

def mapIso (i : X ≅ₚ Y) : F.obj X ≅ₚ F.obj Y :=
  ⟨F.map i.hom, F.map i.inv,
    by rw [← F.map_comp, i.hom_inv, F.map_id],
    by rw [← F.map_comp, i.inv_hom, F.map_id]⟩

@[simp] theorem mapIso_hom (i : X ≅ₚ Y) :
    (F.mapIso i).hom = F.map i.hom := rfl

@[simp] theorem mapIso_inv (i : X ≅ₚ Y) :
    (F.mapIso i).inv = F.map i.inv := rfl

/-- Canonical iso comparing binary biproducts. -/
def prodIso (X Y : S.Obj) : F.obj (S.prod X Y) ≅ₚ T.prod (F.obj X) (F.obj Y) where
  hom := T.pair (F.map (S.fst X Y)) (F.map (S.snd X Y))
  inv := T.copair (F.map (S.inl X Y)) (F.map (S.inr X Y))
  hom_inv := by
    apply T.prod_ext'
    · rw [T.assoc, T.copair_inl, T.pair_comp, ← F.map_comp, ← F.map_comp]
      apply T.prod_ext <;> simp
    · rw [T.assoc, T.copair_inr, T.pair_comp, ← F.map_comp, ← F.map_comp]
      apply T.prod_ext <;> simp
  inv_hom := by
    rw [copair, T.add_comp, T.assoc, T.assoc, T.fst_pair, T.snd_pair,
      ← F.map_comp, ← F.map_comp, ← F.map_add, S.total, F.map_id]

theorem prodIso_hom :
    (F.prodIso X Y).hom = T.pair (F.map (S.fst X Y)) (F.map (S.snd X Y)) := rfl
theorem prodIso_inv :
    (F.prodIso X Y).inv = T.copair (F.map (S.inl X Y)) (F.map (S.inr X Y)) := rfl

def Faithful : Prop := ∀ ⦃X Y⦄, Function.Injective (F.map (X := X) (Y := Y))
def Full : Prop := ∀ ⦃X Y⦄, Function.Surjective (F.map (X := X) (Y := Y))

end AddFun
end AddSeed

/-! ## Stage as a seed -/

open AddSeed

@[implicit_reducible] def Stage.toAddSeed (C : Stage) : AddSeed where
  Obj := C.Obj
  nonempty := ⟨C.pi (Empty.elim)⟩
  Hom := (· ⟶ₒ ·)
  id X := X.id
  comp g f := g.comp f
  prod := (· ×ₒ ·)
  fst X Y := X.fst Y
  snd X Y := X.snd Y
  inl X Y := X.inl Y
  inr X Y := X.inr Y
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  add_comp _ _ _ := rfl
  comp_add _ _ _ := by ext; simp
  fst_inl _ _ := rfl
  fst_inr _ _ := rfl
  snd_inl _ _ := rfl
  snd_inr _ _ := rfl
  total X Y := by
    ext p
    change (p.1,0) + (0,p.2) = (p.1,p.2)
    simp

variable {C : Stage}

def Stage.Obj.Iso.toSeed {X Y : C.Obj} (i : X ≅ₒ Y) :
    C.toAddSeed.Iso X Y where
  hom := i.hom
  inv := i.symm.hom
  hom_inv := Stage.Obj.Hom.ext i.apply_symm_apply
  inv_hom := Stage.Obj.Hom.ext i.symm_apply_apply

def AddSeed.Iso.toStage {X Y : C.Obj} (i : C.toAddSeed.Iso X Y) :
    X ≅ₒ Y where
  hom := i.hom
  bijective := by
    let f : X ⟶ₒ Y := i.hom
    let g : Y ⟶ₒ X := i.inv
    have l : Function.LeftInverse g f :=
      fun x => DFunLike.congr_fun (show g.comp f = X.id from i.inv_hom) x
    have r : Function.LeftInverse f g :=
      fun y => DFunLike.congr_fun (show f.comp g = Y.id from i.hom_inv) y
    exact ⟨l.injective,r.surjective⟩

theorem Stage.toAddSeed_essSmall (C : Stage) [h : C.Bounded] :
    C.toAddSeed.EssSmall := by
  obtain ⟨I, Y, h⟩ := h.skeleton
  refine ⟨I, Y, fun X => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := h X
  exact ⟨i,⟨e.toSeed⟩⟩

/-! ## Models -/

namespace AddSeed

/-- An additive functor from seed to Stage. We separate it from
`S.AddFun C.toAddSeed` only to give the client native Stage types
for objects, cuts, arrows, isos. -/
structure Model (S : AddSeed) (C : Stage) where
  obj : S.Obj → C.Obj
  map {X Y : S.Obj} : (X ⟶ₚ Y) → (obj X ⟶ₒ obj Y)
  map_id (X) : map (S.id X) = (obj X).id
  map_comp {X Y Z : S.Obj} (g : Y ⟶ₚ Z) (f : X ⟶ₚ Y) :
    map (g ∘ₚ f) = (map g).comp (map f)
  map_add {X Y : S.Obj} (f g : X ⟶ₚ Y) : map (f + g) = map f + map g

variable {S : AddSeed}

@[implicit_reducible] def Model.toAddFun (F : S.Model C) : S.AddFun C.toAddSeed :=
  ⟨F.obj, F.map, F.map_id, F.map_comp, F.map_add⟩

@[implicit_reducible] def AddFun.toModel (F : S.AddFun C.toAddSeed) : S.Model C :=
  ⟨F.obj, F.map, F.map_id, F.map_comp, F.map_add⟩

namespace Model
variable {X Y : S.Obj} (F : S.Model C)

attribute [simp] map_id map_comp map_add

@[simp] theorem map_zero : F.map (0 : X ⟶ₚ Y) = 0 := F.toAddFun.map_zero

def mapHom : (X ⟶ₚ Y) →+ (F.obj X ⟶ₒ F.obj Y) := F.toAddFun.mapHom

@[simp] theorem map_neg (f : X ⟶ₚ Y) : F.map (-f) = -F.map f :=
  F.toAddFun.map_neg _

@[simp] theorem map_sub (f g : X ⟶ₚ Y) : F.map (f - g) = F.map f - F.map g :=
  F.toAddFun.map_sub _ _

@[implicit_reducible] def id (C : Stage) : C.toAddSeed.Model C := (AddFun.id _).toModel

@[implicit_reducible] def pre {R : AddSeed} (H : R.AddFun S) : R.Model C := (F.toAddFun.comp H).toModel

def mapIso (i : X ≅ₚ Y) : F.obj X ≅ₒ F.obj Y :=
  (F.toAddFun.mapIso i).toStage

theorem mapIso_hom (i : X ≅ₚ Y) : (F.mapIso i).hom = F.map i.hom := rfl

@[simp] theorem mapIso_apply (i : X ≅ₚ Y) (x : F.obj X) :
    F.mapIso i x = F.map i.hom x := rfl

@[simp] theorem mapIso_symm_apply (i : X ≅ₚ Y) (y : F.obj Y) :
    (F.mapIso i).symm y = F.map i.inv y := by
  apply (F.mapIso i).injective
  rw [Stage.Obj.Iso.apply_symm_apply, mapIso_apply]
  symm
  change ((F.map i.hom).comp (F.map i.inv)) y = y
  rw [← F.map_comp, i.hom_inv, F.map_id]; rfl

/-- Canonical iso comparing binary biproducts. -/
def prodIso (X Y : S.Obj) : F.obj (S.prod X Y) ≅ₒ F.obj X ×ₒ F.obj Y :=
  let A := F.obj X
  let B := F.obj Y
  let i : F.obj (S.prod X Y) ≅ₒ A ×ₒ B := (F.toAddFun.prodIso X Y).toStage
  ⟨(F.map (S.fst X Y)).prod (F.map (S.snd X Y)), by
    have h : i.hom = (F.map (S.fst X Y)).prod (F.map (S.snd X Y)) := by
      refine Stage.Obj.Hom.ext (fun x => ?_)
      change (F.map (S.fst X Y) x, 0) + (0, F.map (S.snd X Y) x) =
        (F.map (S.fst X Y) x, F.map (S.snd X Y) x)
      simp
    rw [← h]
    exact i.bijective⟩

theorem prodIso_hom :
    (F.prodIso X Y).hom = (F.map (S.fst X Y)).prod (F.map (S.snd X Y)) := rfl

theorem prodIso_apply (x : F.obj (S.prod X Y)) :
    F.prodIso X Y x = (F.map (S.fst X Y) x, F.map (S.snd X Y) x) := rfl

theorem prodIso_symm_apply (x : F.obj X ×ₒ F.obj Y) :
    (F.prodIso X Y).symm x = F.map (S.inl X Y) x.1 + F.map (S.inr X Y) x.2 := by
  apply (F.prodIso X Y).injective
  rw [Stage.Obj.Iso.apply_symm_apply, prodIso_apply, _root_.map_add, _root_.map_add]
  have h {U V W : S.Obj} (g : V ⟶ₚ W) (f : U ⟶ₚ V) (a : F.obj U) :
      F.map g (F.map f a) = F.map (g ∘ₚ f) a := by simp
  rw [h, h, h, h]
  simp

/-- Every object is a subquotient of the image of a seed object. -/
def Generates : Prop :=
  ∀ Y : C.Obj, ∃ (X : S.Obj) (D N : (F.obj X).Cut), D ≤ N ∧ Nonempty (D.interval N ≅ₒ Y)

/-- Every object is a quotient of the image of a seed object. -/
def Covers : Prop :=
  ∀ Y : C.Obj, ∃ (X : S.Obj) (f : F.obj X ⟶ₒ Y), Function.Surjective f

def Faithful : Prop := ∀ ⦃X Y⦄, Function.Injective (F.map (X := X) (Y := Y))

def Full : Prop := ∀ ⦃X Y⦄, Function.Surjective (F.map (X := X) (Y := Y))

end Model

end ShaFiniteness.AddSeed

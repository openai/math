module

public import OAI.NumberTheory.BSD.C06.Lex.Defs

/-!
# Basic algebra of left exact section functors

* Additivity.
* `F.mapIso U V e`; `F.homIso e`; `F.toVB U : F.obj U ≅ₒ F.on U.vb`.
* Endomorphism ring `F.End`, `F.endApp U`.
* Acyclicity under isomorphisms and retract of functor.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {S : LexChart} {C : Stage}
variable {F G H : LexMod S C}
variable {A B : VB S.X}

section maps

variable (F)

@[simp] theorem map_zero (U V : S.Obj) : F.map U V 0 = 0 := by
  simpa using F.map_add U V 0 0

/-- Mapping as an additive homomorphism. -/
def mapAddHom (U V : S.Obj) :
    (U.vb ⟶ᵥ V.vb) →+ (F.obj U ⟶ₒ F.obj V) where
  toFun := F.map U V
  map_zero' := F.map_zero U V
  map_add' := F.map_add U V

@[simp] theorem mapAddHom_apply (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    F.mapAddHom U V f = F.map U V f := rfl

@[simp] theorem map_neg (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    F.map U V (-f) = -(F.map U V f) :=
  (F.mapAddHom U V).map_neg _

@[simp] theorem map_sub (U V : S.Obj) (f g : U.vb ⟶ᵥ V.vb) :
    F.map U V (f - g) = F.map U V f - F.map U V g :=
  (F.mapAddHom U V).map_sub _ _

@[simp] theorem map_sum {ι : Type*} (U V : S.Obj) (s : Finset ι)
    (f : ι → (U.vb ⟶ᵥ V.vb)) :
    F.map U V (∑ i ∈ s, f i) = ∑ i ∈ s, F.map U V (f i) :=
  _root_.map_sum (F.mapAddHom U V) _ _

theorem map_comp_apply (U V W : S.Obj)
    (g : V.vb ⟶ᵥ W.vb) (f : U.vb ⟶ᵥ V.vb) (x : F.obj U) :
    F.map U W (g.comp f) x = F.map V W g (F.map U V f x) :=
  DFunLike.congr_fun (F.map_comp U V W g f) x

theorem map_congr (U V : S.Obj) {f g : U.vb ⟶ᵥ V.vb} (h : f = g) :
    F.map U V f = F.map U V g := congrArg _ h

@[simp] theorem hom_zero :
    F.hom (0 : A ⟶ᵥ B) = 0 :=
  F.map_zero _ _

@[simp] theorem hom_neg (f : A ⟶ᵥ B) : F.hom (-f) = -(F.hom f) :=
  F.map_neg _ _ _

@[simp] theorem hom_sub (f g : A ⟶ᵥ B) : F.hom (f - g) = F.hom f - F.hom g :=
  F.map_sub _ _ _ _

@[simp] theorem hom_sum {ι : Type*} (s : Finset ι)
    (f : ι → (A ⟶ᵥ B)) :
    F.hom (∑ i ∈ s, f i) = ∑ i ∈ s, F.hom (f i) :=
  F.map_sum _ _ _ _

theorem hom_comp_apply {B' : VB S.X} (g : B ⟶ᵥ B') (f : A ⟶ᵥ B) (x : F.on A) :
    F.hom (g.comp f) x = F.hom g (F.hom f x) :=
  DFunLike.congr_fun (F.hom_comp g f) x

end maps

section mapIso

variable (F)

/-- On an isomorphism. -/
def mapIso (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) : F.obj U ≅ₒ F.obj V where
  hom := F.map _ _ e.hom
  bijective := by
    refine Function.bijective_iff_has_inverse.mpr ⟨F.map V U e.inv, ?_, ?_⟩
    · intro x
      rw [← map_comp_apply, e.inv_hom, map_id, Obj.id_apply]
    · intro x
      rw [← map_comp_apply, e.hom_inv, map_id, Obj.id_apply]

theorem mapIso_hom (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.mapIso U V e).hom = F.map _ _ e.hom := rfl

theorem mapIso_apply (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) (x : F.obj U) :
    F.mapIso U V e x = F.map _ _ e.hom x := rfl

theorem mapIso_symm_apply (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) (x : F.obj V) :
    (F.mapIso U V e).symm x = F.map _ _ e.inv x := by
  apply (F.mapIso U V e).injective
  rw [Obj.Iso.apply_symm_apply, mapIso_apply, ← map_comp_apply, e.hom_inv,
    map_id, Obj.id_apply]

theorem mapIso_symm_hom (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.mapIso U V e).symm.hom = F.map _ _ e.inv :=
  Obj.Hom.ext fun _ => F.mapIso_symm_apply ..

@[simp] theorem mapIso_refl (U : S.Obj) :
    F.mapIso U U (.refl _) = .refl _ :=
  Obj.Iso.ext fun x => DFunLike.congr_fun (F.map_id U) x

theorem mapIso_trans (U V W : S.Obj) (e : U.vb ≃ᵥ V.vb) (e' : V.vb ≃ᵥ W.vb) :
    F.mapIso U W (e.trans e') = (F.mapIso U V e).trans (F.mapIso V W e') :=
  Obj.Iso.ext fun x => F.map_comp_apply U V W _ _ x

@[simp] theorem mapIso_symm (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    F.mapIso V U e.symm = (F.mapIso U V e).symm :=
  Obj.Iso.ext fun x => (F.mapIso_symm_apply U V e x).symm

def homIso (e : A ≃ᵥ B) : F.on A ≅ₒ F.on B := F.mapIso _ _ e

theorem homIso_hom (e : A ≃ᵥ B) : (F.homIso e).hom = F.hom e.hom := rfl

theorem homIso_apply (e : A ≃ᵥ B) (x : F.on A) :
    F.homIso e x = F.hom e.hom x := rfl

theorem homIso_symm_hom (e : A ≃ᵥ B) : (F.homIso e).symm.hom = F.hom e.inv :=
  F.mapIso_symm_hom _ _ _

theorem homIso_symm_apply (e : A ≃ᵥ B) (x : F.on B) :
    (F.homIso e).symm x = F.hom e.inv x :=
  F.mapIso_symm_apply _ _ _ x

@[simp] theorem homIso_refl (A : VB S.X) :
    F.homIso (.refl A) = .refl _ :=
  F.mapIso_refl _

@[simp] theorem homIso_trans {D : VB S.X} (e : A ≃ᵥ B) (e' : B ≃ᵥ D) :
    F.homIso (e.trans e') = (F.homIso e).trans (F.homIso e') :=
  F.mapIso_trans _ (.ofVB B) _ _ _

@[simp] theorem homIso_symm (e : A ≃ᵥ B) :
    F.homIso e.symm = (F.homIso e).symm :=
  F.mapIso_symm _ _ _

end mapIso

section toVB

variable (F)

/-- Comparison with the bundle itself. -/
def toVB (U : S.Obj) : F.obj U ≅ₒ F.on U.vb :=
  F.mapIso _ _ (.refl _)

theorem toVB_hom (U : S.Obj) :
    (F.toVB U).hom = F.map U (.ofVB U.vb) U.vb.id := rfl

theorem toVB_apply (U : S.Obj) (x : F.obj U) :
    F.toVB U x = F.map U (.ofVB U.vb) U.vb.id x := rfl

theorem toVB_symm_apply (U : S.Obj) (x : F.on U.vb) :
    (F.toVB U).symm x = F.map (.ofVB U.vb) U U.vb.id x :=
  F.mapIso_symm_apply _ _ _ x

theorem toVB_symm_hom (U : S.Obj) :
    (F.toVB U).symm.hom = F.map (.ofVB U.vb) U U.vb.id :=
  Obj.Hom.ext fun _ => F.toVB_symm_apply ..

theorem toVB_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) (x : F.obj U) :
    F.toVB V (F.map U V f x) = F.hom f (F.toVB U x) := by
  rw [toVB_apply, ← map_comp_apply, toVB_apply, hom, ← map_comp_apply]
  rfl

theorem toVB_symm_hom_apply (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) (x : F.on U.vb) :
    (F.toVB V).symm (F.hom f x) = F.map U V f ((F.toVB U).symm x) := by
  apply (F.toVB V).injective
  rw [Obj.Iso.apply_symm_apply, toVB_map, Obj.Iso.apply_symm_apply]

@[simp] theorem toVB_ofVB (A : VB S.X) :
    F.toVB (.ofVB A) = Obj.Iso.refl _ :=
  Obj.Iso.ext fun x => DFunLike.congr_fun (F.map_id _) x

end toVB

namespace Hom

@[simp] theorem id_comp (e : F.Hom G) : G.id.comp e = e := rfl

@[simp] theorem comp_id (e : F.Hom G) : e.comp F.id = e := rfl

theorem assoc {I : LexMod S C} (e'' : H.Hom I) (e' : G.Hom H) (e : F.Hom G) :
    (e''.comp e').comp e = e''.comp (e'.comp e) := rfl

@[simp] theorem zero_comp (e : F.Hom G) : (0 : G.Hom H).comp e = 0 := rfl

@[simp] theorem comp_zero (e : G.Hom H) : e.comp (0 : F.Hom G) = 0 := by ext; simp

theorem naturality_hom (e : F.Hom G) (f : A ⟶ᵥ B) :
    (e.on B).comp (F.hom f) = (G.hom f).comp (e.on A) :=
  e.naturality (.ofVB A) (.ofVB B) f

theorem naturality_hom_apply (e : F.Hom G) (f : A ⟶ᵥ B) (x : F.on A) :
    e.on B (F.hom f x) = G.hom f (e.on A x) :=
  e.naturality_apply _ _ _ x

theorem on_toVB (e : F.Hom G) (U : S.Obj) (x : F.obj U) :
    e.on U.vb (F.toVB U x) = G.toVB U (e.app U x) :=
  e.naturality_apply _ _ _ x

theorem app_toVB_symm (e : F.Hom G) (U : S.Obj) (x : F.on U.vb) :
    e.app U ((F.toVB U).symm x) = (G.toVB U).symm (e.on _ x) := by
  rw [toVB_symm_apply, toVB_symm_apply]
  exact e.naturality_apply ..

theorem ext_on {e e' : F.Hom G} (h : ∀ A, e.on A = e'.on A) : e = e' := by
  ext U x
  apply (G.toVB U).injective
  rw [← on_toVB, ← on_toVB, h]

instance : Add (F.Hom G) where
  add e e' := {
    app U := e.app U + e'.app U
    naturality := by intros; ext; simp [naturality_apply] }

instance : Neg (F.Hom G) where
  neg e := {
    app U := -e.app U
    naturality := by intros; ext; simp [naturality_apply] }

instance : Sub (F.Hom G) where
  sub e e' := {
    app U := e.app U - e'.app U
    naturality := by intros; ext; simp [naturality_apply] }

@[simp] theorem add_app (e e' : F.Hom G) (U : S.Obj) :
    (e + e').app U = e.app U + e'.app U := rfl

@[simp] theorem neg_app (e : F.Hom G) (U : S.Obj) :
    (-e).app U = - e.app U := rfl

@[simp] theorem sub_app (e e' : F.Hom G) (U : S.Obj) :
    (e - e').app U = e.app U - e'.app U := rfl

instance : AddCommGroup (F.Hom G) where
  add_assoc a b c := ext fun U => add_assoc (a.app U) _ _
  zero_add a := ext fun U => zero_add (a.app U)
  add_zero a := ext fun U => add_zero (a.app U)
  add_comm a b := ext fun U => add_comm (a.app U) (b.app U)
  neg_add_cancel a := ext fun U => neg_add_cancel (a.app U)
  sub_eq_add_neg a b := ext fun U => sub_eq_add_neg (a.app U) (b.app U)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sum_app {ι : Type*} (s : Finset ι) (e : ι → F.Hom G) (U : S.Obj) :
    (∑ i ∈ s, e i).app U = ∑ i ∈ s, (e i).app U :=
  _root_.map_sum
    (⟨⟨(·.app U), rfl⟩, fun _ _ => rfl⟩ : F.Hom G →+ (F.obj U ⟶ₒ G.obj U)) _ _

theorem add_comp (g g' : G.Hom H) (f : F.Hom G) :
    (g + g').comp f = g.comp f + g'.comp f := rfl

theorem comp_add (g : G.Hom H) (f f' : F.Hom G) :
    g.comp (f + f') = g.comp f + g.comp f' := by ext; simp

theorem sub_comp (g g' : G.Hom H) (f : F.Hom G) :
    (g - g').comp f = g.comp f - g'.comp f := rfl

theorem comp_sub (g : G.Hom H) (f f' : F.Hom G) :
    g.comp (f - f') = g.comp f - g.comp f' := by ext; simp

instance : Ring (F.Hom F) where
  one := F.id
  mul := comp
  mul_assoc := assoc
  one_mul := id_comp
  mul_one := comp_id
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

@[simp] theorem one_app (U : S.Obj) : (1 : F.Hom F).app U = 1 := rfl

@[simp] theorem mul_app (e e' : F.Hom F) (U : S.Obj) :
    (e * e').app U = e.app U * e'.app U := rfl

end Hom

abbrev End (F : LexMod S C) := F.Hom F

def endApp (F : LexMod S C) (U : S.Obj) :
    F.End →+* (F.obj U).End where
  toFun e := e.app U
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem endApp_apply (U : S.Obj) (e : F.End) :
    F.endApp U e = e.app U := rfl

namespace Iso

@[simp] theorem refl_trans (e : F.Iso G) : (refl F).trans e = e := rfl

@[simp] theorem trans_refl (e : F.Iso G) : e.trans (refl G) = e := rfl

@[simp] theorem refl_hom (F : LexMod S C) : (refl F).hom = F.id := rfl

@[simp] theorem trans_hom (e : F.Iso G) (e' : G.Iso H) :
    (e.trans e').hom = e'.hom.comp e.hom := rfl

theorem naturality_hom (e : F.Iso G) (f : A ⟶ᵥ B) :
    (e.on B).hom.comp (F.hom f) = (G.hom f).comp (e.on A).hom :=
  e.hom.naturality_hom f

theorem naturality_hom_apply (e : F.Iso G) (f : A ⟶ᵥ B) (x : F.on A) :
    e.on B (F.hom f x) = G.hom f (e.on A x) :=
  e.hom.naturality_hom_apply f x

@[simp] theorem symm_trans (e : F.Iso G) : e.symm.trans e = refl G := by
  ext; simp

@[simp] theorem trans_symm (e : F.Iso G) : e.trans e.symm = refl F := by
  ext; simp

@[simp] theorem symm_symm (e : F.Iso G) : e.symm.symm = e := by
  ext U x
  apply (e.symm.app U).injective
  simp

@[simp] theorem hom_comp_symm_hom (e : F.Iso G) :
    e.hom.comp e.symm.hom = G.id := by
  rw [← trans_hom, symm_trans, refl_hom]

@[simp] theorem symm_hom_comp_hom (e : F.Iso G) :
    e.symm.hom.comp e.hom = F.id := by
  rw [← trans_hom, trans_symm, refl_hom]

theorem hom_injective : Function.Injective (hom (F := F) (G := G)) := by
  intro e e' h
  ext U x
  exact DFunLike.congr_fun (congrArg (fun g => g.app U) h) x

theorem ext_on {e e' : F.Iso G} (h : ∀ A, e.on A = e'.on A) : e = e' :=
  hom_injective (Hom.ext_on fun A => congrArg Obj.Iso.hom (h A))

end Iso

section exact

/-- Constructor, using left exactness. -/
theorem acyclic_of_surj (h :
    ∀ ⦃B D : VB S.X⦄ ⦃f : A ⟶ᵥ B⦄ ⦃g : B ⟶ᵥ D⦄, VB.SES f g →
      Function.Surjective (F.hom g)) :
    F.Acyclic A where
  short s := ⟨(F.hom_ses s).1, (F.hom_ses s).2, h s⟩

/-- Tagged form. -/
theorem Acyclic.map_ses (U V W : S.Obj) (h : F.Acyclic U.vb)
    {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (F.map U V f).Short (F.map V W g) := by
  have hl := F.map_ses U V W s
  refine ⟨hl.1, hl.2, fun x => ?_⟩
  obtain ⟨y, hy⟩ := (h.short s).2.2 (F.toVB W x)
  obtain ⟨y, rfl⟩ := (F.toVB V).surjective y
  refine ⟨y, (F.toVB W).injective ?_⟩
  rw [toVB_map, hy]

theorem Exact.map_ses (h : F.Exact) (U V W : S.Obj)
    {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (F.map U V f).Short (F.map V W g) :=
  (h _).map_ses _ _ _ s

theorem Exact.hom_ses (h : F.Exact) {D : VB S.X}
    {f : A ⟶ᵥ B} {g : B ⟶ᵥ D} (s : VB.SES f g) :
    (F.hom f).Short (F.hom g) :=
  (h _).short s

theorem Acyclic.of_surjective (e : G.Hom F) (he : ∀ B, Function.Surjective (e.on B))
    (h : G.Acyclic A) :
    F.Acyclic A := by
  refine acyclic_of_surj ?_
  intro B D f g s x
  obtain ⟨x, rfl⟩ := he D x
  obtain ⟨y, rfl⟩ := (h.short s).2.2 x
  exact ⟨_, (e.naturality_hom_apply _ _).symm⟩

theorem Acyclic.retract_functor (i : F.Hom G) (p : G.Hom F)
    (hp : p.comp i = F.id) (h : G.Acyclic A) :
    F.Acyclic A :=
  h.of_surjective p fun B x => ⟨i.on B x, congrArg (fun e => e.on B x) hp⟩

theorem Iso.acyclic (e : F.Iso G) (h : F.Acyclic A) : G.Acyclic A :=
  h.of_surjective e.hom fun B => (e.on B).surjective

theorem Iso.acyclic_iff (e : F.Iso G) : F.Acyclic A ↔ G.Acyclic A :=
  ⟨e.acyclic, e.symm.acyclic⟩

theorem Iso.exact (e : F.Iso G) (h : F.Exact) : G.Exact :=
  fun A => e.acyclic (h A)

theorem Iso.exact_iff (e : F.Iso G) : F.Exact ↔ G.Exact :=
  ⟨e.exact, e.symm.exact⟩

theorem zero_exact : (0 : LexMod S C).Exact :=
  fun _ => acyclic_of_surj fun _ _ _ _ _ _ => ⟨0, Subsingleton.elim ..⟩

theorem Exact.retract_functor (i : F.Hom G) (p : G.Hom F)
    (hp : p.comp i = F.id) (h : G.Exact) :
    F.Exact :=
  fun A => (h A).retract_functor i p hp

theorem Acyclic.iso (h : F.Acyclic A) (e : A ≃ᵥ B) :
    F.Acyclic B := by
  apply acyclic_of_surj
  intro D D' f g s
  have s' : VB.SES (f.comp e.hom) g := {
    inj p := (s.inj p).comp (e.bij p).1
    exact p := (e.bij p).2.comp_exact_iff_exact.mpr (s.exact p)
    surj := s.surj }
  exact (h.short s').2.2

theorem acyclic_iff (F : LexMod S C) (e : A ≃ᵥ B) :
    F.Acyclic A ↔ F.Acyclic B :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

end exact

end OAI.NumberTheory.BSD.LexMod

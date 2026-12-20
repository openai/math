module

public import OAI.NumberTheory.BSD.C12.BLex.Integral
public import OAI.NumberTheory.BSD.C06.Lex.Basic

/-!
# Basic algebra for BLex

* Additivity.
* `F.mapIso U V e`; `F.homIso e`; `F.toVB U`.
* Endomorphism ring `F.End`.
* Exactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG

variable {S : LexChart} {A : AC}
variable {F G H : BLex S A} {X Y Z : VB S.X}

section maps

variable (F)

@[simp] theorem map_zero (U V : S.Obj) : F.map U V 0 = 0 :=
  AC.Bundle.Hom.ext (F.over.map_zero ..)

def mapAddHom (U V : S.Obj) : (U.vb ⟶ᵥ V.vb) →+ (F.obj U ⟶ᵦ F.obj V) where
  toFun := F.map U V
  map_zero' := F.map_zero U V
  map_add' := F.map_add U V

@[simp] theorem mapAddHom_apply (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    F.mapAddHom U V f = F.map U V f := rfl

@[simp] theorem map_neg (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    F.map U V (-f) = -F.map U V f := (F.mapAddHom U V).map_neg f

@[simp] theorem map_sub (U V : S.Obj) (f g : U.vb ⟶ᵥ V.vb) :
    F.map U V (f - g) = F.map U V f - F.map U V g := (F.mapAddHom U V).map_sub f g

@[simp] theorem map_sum {ι : Type*} (U V : S.Obj) (s : Finset ι) (f : ι → (U.vb ⟶ᵥ V.vb)) :
    F.map U V (∑ i ∈ s, f i) = ∑ i ∈ s, F.map U V (f i) :=
  _root_.map_sum (F.mapAddHom U V) _ _

theorem map_congr (U V : S.Obj) {f g : U.vb ⟶ᵥ V.vb} (h : f = g) :
    F.map U V f = F.map U V g := congrArg _ h

@[simp] theorem hom_zero : F.hom (0 : X ⟶ᵥ Y) = 0 := F.map_zero ..

@[simp] theorem hom_neg (f : X ⟶ᵥ Y) : F.hom (-f) = -F.hom f := F.map_neg ..

@[simp] theorem hom_sub (f g : X ⟶ᵥ Y) : F.hom (f - g) = F.hom f - F.hom g := F.map_sub ..

@[simp] theorem hom_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ᵥ Y)) :
    F.hom (∑ i ∈ s, f i) = ∑ i ∈ s, F.hom (f i) := F.map_sum ..

def mapIso (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) : F.obj U ≅ᵦ F.obj V where
  obj := F.over.mapIso U V e
  fiber := F.gen.mapIso U V e
  comm := (F.map U V e.hom).comm

@[simp] theorem mapIso_obj (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.mapIso U V e).obj = F.over.mapIso U V e := rfl
@[simp] theorem mapIso_fiber (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.mapIso U V e).fiber = F.gen.mapIso U V e := rfl

theorem mapIso_hom (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.mapIso U V e).hom = F.map U V e.hom := rfl

theorem mapIso_symm_hom (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    (F.mapIso U V e).symm.hom = F.map V U e.inv :=
  AC.Bundle.Hom.ext (F.over.mapIso_symm_hom U V e)

@[simp] theorem mapIso_refl (U : S.Obj) : F.mapIso U U (.refl _) = .refl _ :=
  AC.Bundle.Iso.ext (F.over.mapIso_refl U)

theorem mapIso_trans (U V W : S.Obj) (e : U.vb ≃ᵥ V.vb) (e' : V.vb ≃ᵥ W.vb) :
    F.mapIso U W (e.trans e') = (F.mapIso U V e).trans (F.mapIso V W e') :=
  AC.Bundle.Iso.ext (F.over.mapIso_trans U V W e e')

@[simp] theorem mapIso_symm (U V : S.Obj) (e : U.vb ≃ᵥ V.vb) :
    F.mapIso V U e.symm = (F.mapIso U V e).symm :=
  AC.Bundle.Iso.ext (F.over.mapIso_symm U V e)

def homIso (e : X ≃ᵥ Y) : F.on X ≅ᵦ F.on Y := F.mapIso _ _ e

@[simp] theorem homIso_obj (e : X ≃ᵥ Y) : (F.homIso e).obj = F.over.homIso e := rfl
@[simp] theorem homIso_fiber (e : X ≃ᵥ Y) : (F.homIso e).fiber = F.gen.homIso e := rfl

theorem homIso_hom (e : X ≃ᵥ Y) : (F.homIso e).hom = F.hom e.hom := rfl

theorem homIso_symm_hom (e : X ≃ᵥ Y) : (F.homIso e).symm.hom = F.hom e.inv :=
  F.mapIso_symm_hom ..

@[simp] theorem homIso_refl (X : VB S.X) : F.homIso (.refl X) = .refl _ := F.mapIso_refl _

@[simp] theorem homIso_trans (e : X ≃ᵥ Y) (e' : Y ≃ᵥ Z) :
    F.homIso (e.trans e') = (F.homIso e).trans (F.homIso e') :=
  F.mapIso_trans _ (.ofVB Y) _ _ _

@[simp] theorem homIso_symm (e : X ≃ᵥ Y) :
    F.homIso e.symm = (F.homIso e).symm := F.mapIso_symm ..

def toVB (U : S.Obj) : F.obj U ≅ᵦ F.on U.vb := F.mapIso _ _ (.refl _)

@[simp] theorem toVB_obj (U : S.Obj) : (F.toVB U).obj = F.over.toVB U := rfl
@[simp] theorem toVB_fiber (U : S.Obj) : (F.toVB U).fiber = F.gen.toVB U := rfl

theorem toVB_hom (U : S.Obj) : (F.toVB U).hom = F.map U (.ofVB U.vb) U.vb.id := rfl

theorem toVB_symm_hom (U : S.Obj) :
    (F.toVB U).symm.hom = F.map (.ofVB U.vb) U U.vb.id :=
  AC.Bundle.Hom.ext (F.over.toVB_symm_hom U)

theorem toVB_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.toVB V).hom ∘ᵦ F.map U V f = F.hom f ∘ᵦ (F.toVB U).hom :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (F.over.toVB_map U V f))

theorem toVB_symm_hom_comp (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.toVB V).symm.hom ∘ᵦ F.hom f = F.map U V f ∘ᵦ (F.toVB U).symm.hom :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (F.over.toVB_symm_hom_apply U V f))

@[simp] theorem toVB_ofVB (X : VB S.X) : F.toVB (.ofVB X) = .refl _ :=
  AC.Bundle.Iso.ext (F.over.toVB_ofVB X)

end maps

namespace Hom

theorem on_toVB (t : F.Hom G) (U : S.Obj) :
    t.on U.vb ∘ᵦ (F.toVB U).hom = (G.toVB U).hom ∘ᵦ t.app U :=
  t.naturality ..

theorem app_toVB_symm (t : F.Hom G) (U : S.Obj) :
    t.app U ∘ᵦ (F.toVB U).symm.hom = (G.toVB U).symm.hom ∘ᵦ t.on U.vb :=
  AC.Bundle.Hom.ext (Obj.Hom.ext (t.over.app_toVB_symm U))

theorem ext_on {t t' : F.Hom G} (h : ∀ X, t.on X = t'.on X) : t = t' :=
  ext (LexMod.Hom.ext_on fun X => congrArg AC.Bundle.Hom.obj (h X))

@[simp] theorem id_comp (t : F.Hom G) : G.id.comp t = t := rfl
@[simp] theorem comp_id (t : F.Hom G) : t.comp F.id = t := rfl

theorem assoc {I : BLex S A} (r : H.Hom I) (s : G.Hom H) (t : F.Hom G) :
    (r.comp s).comp t = r.comp (s.comp t) := rfl

@[simp] theorem zero_comp (t : F.Hom G) : (0 : G.Hom H).comp t = 0 := rfl

@[simp] theorem comp_zero (s : G.Hom H) : s.comp (0 : F.Hom G) = 0 :=
  ext s.over.comp_zero

instance : Add (F.Hom G) where
  add s t := ⟨s.over + t.over, s.gen + t.gen, fun U => (s.app U + t.app U).comm⟩

@[simp] theorem add_over (s t : F.Hom G) : (s + t).over = s.over + t.over := rfl
@[simp] theorem add_gen (s t : F.Hom G) : (s + t).gen = s.gen + t.gen := rfl
@[simp] theorem add_app (s t : F.Hom G) (U : S.Obj) :
    (s + t).app U = s.app U + t.app U := rfl

instance : Neg (F.Hom G) where
  neg s := ⟨-s.over, -s.gen, fun U => (-s.app U).comm⟩

@[simp] theorem neg_over (s : F.Hom G) : (-s).over = -s.over := rfl
@[simp] theorem neg_gen (s : F.Hom G) : (-s).gen = -s.gen := rfl
@[simp] theorem neg_app (s : F.Hom G) (U : S.Obj) :
    (-s).app U = -s.app U := rfl

instance : Sub (F.Hom G) where
  sub s t := ⟨s.over - t.over, s.gen - t.gen, fun U => (s.app U - t.app U).comm⟩

@[simp] theorem sub_over (s t : F.Hom G) : (s - t).over = s.over - t.over := rfl
@[simp] theorem sub_gen (s t : F.Hom G) : (s - t).gen = s.gen - t.gen := rfl
@[simp] theorem sub_app (s t : F.Hom G) (U : S.Obj) :
    (s - t).app U = s.app U - t.app U := rfl

instance : AddCommGroup (F.Hom G) where
  add_assoc a b c := ext (add_assoc a.over b.over c.over)
  zero_add a := ext (zero_add a.over)
  add_zero a := ext (add_zero a.over)
  add_comm a b := ext (add_comm a.over b.over)
  neg_add_cancel a := ext (neg_add_cancel a.over)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.over b.over)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sum_over {ι : Type*} (s : Finset ι) (t : ι → F.Hom G) :
    (∑ i ∈ s, t i).over = ∑ i ∈ s, (t i).over :=
  _root_.map_sum
    (⟨⟨over, rfl⟩, fun _ _ => rfl⟩ : F.Hom G →+ F.over.Hom G.over) t s

@[simp] theorem sum_gen {ι : Type*} (s : Finset ι) (t : ι → F.Hom G) :
    (∑ i ∈ s, t i).gen = ∑ i ∈ s, (t i).gen :=
  _root_.map_sum
    (⟨⟨gen, rfl⟩, fun _ _ => rfl⟩ : F.Hom G →+ F.gen.Hom G.gen) t s

@[simp] theorem sum_app {ι : Type*} (s : Finset ι) (t : ι → F.Hom G) (U : S.Obj) :
    (∑ i ∈ s, t i).app U = ∑ i ∈ s, (t i).app U :=
  _root_.map_sum
    (⟨⟨(·.app U), rfl⟩, fun _ _ => rfl⟩ : F.Hom G →+ (F.obj U ⟶ᵦ G.obj U)) t s

theorem add_comp (s s' : G.Hom H) (t : F.Hom G) :
    (s + s').comp t = s.comp t + s'.comp t := rfl

theorem comp_add (s : G.Hom H) (t t' : F.Hom G) :
    s.comp (t + t') = s.comp t + s.comp t' :=
  ext (s.over.comp_add t.over t'.over)

theorem sub_comp (s s' : G.Hom H) (t : F.Hom G) :
    (s - s').comp t = s.comp t - s'.comp t := rfl

theorem comp_sub (s : G.Hom H) (t t' : F.Hom G) :
    s.comp (t - t') = s.comp t - s.comp t' :=
  ext (s.over.comp_sub t.over t'.over)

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

@[simp] theorem one_over : (1 : F.Hom F).over = 1 := rfl
@[simp] theorem one_gen : (1 : F.Hom F).gen = 1 := rfl
@[simp] theorem one_app (U : S.Obj) : (1 : F.Hom F).app U = (F.obj U).id := rfl

@[simp] theorem mul_over (s t : F.Hom F) : (s * t).over = s.over * t.over := rfl
@[simp] theorem mul_gen (s t : F.Hom F) : (s * t).gen = s.gen * t.gen := rfl
@[simp] theorem mul_app (s t : F.Hom F) (U : S.Obj) :
    (s * t).app U = s.app U ∘ᵦ t.app U := rfl

end Hom

abbrev End (F : BLex S A) := F.Hom F

def overEnd (F : BLex S A) : F.End ≃+* F.over.End where
  toFun := Hom.over
  invFun := F.ofHom F
  left_inv t := t.ofHom_over
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def genEnd (F : BLex S A) : F.End →+* F.gen.End where
  toFun := Hom.gen
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

@[simp] theorem overEnd_apply (t : F.End) : F.overEnd t = t.over := rfl
@[simp] theorem genEnd_apply (t : F.End) : F.genEnd t = t.gen := rfl

namespace Integral

variable {t t' : F.gen.Hom G.gen}

theorem add (h : F.Integral G t) (h' : F.Integral G t') :
    F.Integral G (t + t') := (h.lift + h'.lift).integral

theorem neg (h : F.Integral G t) : F.Integral G (-t) := (-h.lift).integral

theorem sub (h : F.Integral G t) (h' : F.Integral G t') :
    F.Integral G (t - t') := (h.lift - h'.lift).integral

end Integral

namespace Iso

@[simp] theorem refl_trans (e : F.Iso G) : (refl F).trans e = e := rfl
@[simp] theorem trans_refl (e : F.Iso G) : e.trans (refl G) = e := rfl

@[simp] theorem refl_hom (F : BLex S A) : (refl F).hom = F.id := rfl

@[simp] theorem trans_hom (e : F.Iso G) (e' : G.Iso H) :
    (e.trans e').hom = e'.hom.comp e.hom := rfl

@[simp] theorem symm_trans (e : F.Iso G) : e.symm.trans e = refl G := ext e.over.symm_trans
@[simp] theorem trans_symm (e : F.Iso G) : e.trans e.symm = refl F := ext e.over.trans_symm
@[simp] theorem symm_symm (e : F.Iso G) : e.symm.symm = e := ext e.over.symm_symm

@[simp] theorem hom_comp_symm_hom (e : F.Iso G) :
    e.hom.comp e.symm.hom = G.id := Hom.ext e.over.hom_comp_symm_hom

@[simp] theorem symm_hom_comp_hom (e : F.Iso G) :
    e.symm.hom.comp e.hom = F.id := Hom.ext e.over.symm_hom_comp_hom

theorem hom_injective : Function.Injective (hom (F := F) (G := G)) :=
  fun _ _ h => ext (LexMod.Iso.hom_injective (congrArg Hom.over h))

theorem ext_on {e e' : F.Iso G} (h : ∀ X, e.on X = e'.on X) : e = e' :=
  ext (LexMod.Iso.ext_on fun X => congrArg AC.Bundle.Iso.obj (h X))

end Iso

section exact

theorem map_ses (F : BLex S A) (U V W : S.Obj)
    {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (F.map U V f).obj.LExact (F.map V W g).obj :=
  F.over.map_ses U V W s

theorem hom_ses (F : BLex S A) {f : X ⟶ᵥ Y} {g : Y ⟶ᵥ Z} (s : VB.SES f g) :
    (F.hom f).obj.LExact (F.hom g).obj :=
  F.over.hom_ses s

theorem acyclic_of_surj (h :
    ∀ ⦃Y Z : VB S.X⦄ ⦃f : X ⟶ᵥ Y⦄ ⦃g : Y ⟶ᵥ Z⦄, VB.SES f g →
      Function.Surjective (F.hom g).obj) :
    F.Acyclic X := LexMod.acyclic_of_surj h

theorem Acyclic.map_ses (U V W : S.Obj) (h : F.Acyclic U.vb)
    {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (F.map U V f).obj.Short (F.map V W g).obj :=
  h.over.map_ses U V W s

theorem Acyclic.hom_ses (h : F.Acyclic X) {f : X ⟶ᵥ Y} {g : Y ⟶ᵥ Z} (s : VB.SES f g) :
    (F.hom f).obj.Short (F.hom g).obj :=
  h.over.short s

theorem Exact.map_ses (h : F.Exact) (U V W : S.Obj)
    {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb} (s : VB.SES f g) :
    (F.map U V f).obj.Short (F.map V W g).obj :=
  h.over.map_ses U V W s

theorem Exact.hom_ses (h : F.Exact) {f : X ⟶ᵥ Y} {g : Y ⟶ᵥ Z} (s : VB.SES f g) :
    (F.hom f).obj.Short (F.hom g).obj :=
  h.over.hom_ses s

theorem Acyclic.gen (h : F.Acyclic X) : F.gen.Acyclic X :=
  LexMod.acyclic_of_surj fun _ _ _ g s =>
    (F.hom g).surjective_fiber (h.hom_ses s).2.2

theorem Exact.gen (h : F.Exact) : F.gen.Exact := fun X => (h.acyclic X).gen

theorem Acyclic.of_surjective (t : G.Hom F) (ht : ∀ Y, Function.Surjective (t.on Y).obj)
    (h : G.Acyclic X) : F.Acyclic X :=
  h.over.of_surjective t.over ht

theorem Acyclic.retract_functor (i : F.Hom G) (p : G.Hom F)
    (hp : p.comp i = F.id) (h : G.Acyclic X) :
    F.Acyclic X :=
  h.over.retract_functor i.over p.over (congrArg Hom.over hp)

theorem Iso.acyclic (e : F.Iso G) (h : F.Acyclic X) : G.Acyclic X := e.over.acyclic h
theorem Iso.acyclic_iff (e : F.Iso G) : F.Acyclic X ↔ G.Acyclic X := e.over.acyclic_iff

theorem Iso.exact (e : F.Iso G) (h : F.Exact) : G.Exact := e.over.exact h
theorem Iso.exact_iff (e : F.Iso G) : F.Exact ↔ G.Exact := e.over.exact_iff

theorem zero_exact : (0 : BLex S A).Exact := LexMod.zero_exact

theorem Exact.retract_functor (i : F.Hom G) (p : G.Hom F)
    (hp : p.comp i = F.id) (h : G.Exact) :
    F.Exact :=
  h.over.retract_functor i.over p.over (congrArg Hom.over hp)

theorem Acyclic.iso (h : F.Acyclic X) (e : X ≃ᵥ Y) : F.Acyclic Y :=
  h.over.iso e

theorem acyclic_iff (F : BLex S A) (e : X ≃ᵥ Y) :
    F.Acyclic X ↔ F.Acyclic Y :=
  F.over.acyclic_iff e

end exact
end OAI.NumberTheory.BSD.BLex

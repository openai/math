module
public import OAI.NumberTheory.BSD.Cat.External.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
public import OAI.NumberTheory.BSD.Cat.Compose

/-!
# Basic operations on Externals

See `OAI.NumberTheory.BSD.Cat.External.Defs`. Scope for notation:
`open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : P.External}

@[implicit_reducible] def ofAdm {x : ∀ i, (C i).Obj} (h : P.adm x) : P.External :=
  ⟨fun i => x i, P.obj h, P.root h⟩

@[simp, extproj] theorem ofAdm_fin {x : ∀ i, (C i).Obj} (h : P.adm x) (i : ι) :
    (ofAdm h).fin i = x i := rfl
@[simp, extproj] theorem ofAdm_lim {x : ∀ i, (C i).Obj} (h : P.adm x) :
    (ofAdm h).lim = P.obj h := rfl

@[implicit_reducible] def id (X : P.External) : X ⟶ₓ X :=
  ⟨fun i => (X.fin i).id, X.lim.id, X.link.map_id⟩

@[simp, extproj] theorem id_fin (X : P.External) (i : ι) :
    (id X).fin i = (X.fin i).id := rfl
@[simp, extproj] theorem id_lim (X : P.External) :
    (id X).lim = X.lim.id := rfl

@[implicit_reducible] def Hom.ofFin (f : ∀ i, X.fin i ⟶ₒ Y.fin i) : X ⟶ₓ Y :=
  ⟨fun i => f i, X.link.map Y.link f, rfl⟩

@[simp, extproj] theorem Hom.ofFin_fin (f : ∀ i, X.fin i ⟶ₒ Y.fin i) (i : ι) :
    (Hom.ofFin (X := X) (Y := Y) f).fin i = f i := rfl
@[simp, extproj] theorem Hom.ofFin_lim (f : ∀ i, X.fin i ⟶ₒ Y.fin i) :
    (Hom.ofFin (X := X) (Y := Y) f).lim = X.link.map Y.link f := rfl

@[implicit_reducible] def Hom.comp (g : Y ⟶ₓ Z) (f : X ⟶ₓ Y) : X ⟶ₓ Z :=
  ⟨fun i => (g.fin i) ∘ₒ (f.fin i), g.lim ∘ₒ f.lim, g.link.comp f.link⟩

@[simp, extproj] theorem Hom.comp_fin (g : Y ⟶ₓ Z) (f : X ⟶ₓ Y) (i : ι) :
    (Hom.comp g f).fin i = (g.fin i) ∘ₒ (f.fin i) := rfl
@[simp, extproj] theorem Hom.comp_lim (g : Y ⟶ₓ Z) (f : X ⟶ₓ Y) :
    (Hom.comp g f).lim = g.lim ∘ₒ f.lim := rfl

scoped infixr:70 " ∘ₓ " => Hom.comp

@[implicit_reducible] def Iso.hom (e : X ≅ₓ Y) : X ⟶ₓ Y :=
  ⟨fun i => (e.fin i).hom, e.lim.hom, e.link⟩

@[simp, extproj] theorem Iso.hom_fin (e : X ≅ₓ Y) (i : ι) :
    (Iso.hom e).fin i = (e.fin i).hom := rfl
@[simp, extproj] theorem Iso.hom_lim (e : X ≅ₓ Y) :
    (Iso.hom e).lim = e.lim.hom := rfl

@[implicit_reducible] def Iso.refl (X : P.External) : X ≅ₓ X :=
  ⟨fun i => Obj.Iso.refl (X.fin i), Obj.Iso.refl X.lim, X.link.map_id⟩

@[simp, extproj] theorem Iso.refl_fin (X : P.External) (i : ι) :
    (Iso.refl X).fin i = Obj.Iso.refl (X.fin i) := rfl
@[simp, extproj] theorem Iso.refl_lim (X : P.External) :
    (Iso.refl X).lim = Obj.Iso.refl X.lim := rfl

@[implicit_reducible] def Iso.trans (e : X ≅ₓ Y) (f : Y ≅ₓ Z) : X ≅ₓ Z :=
  ⟨fun i => (e.fin i).trans (f.fin i), e.lim.trans f.lim, e.link.trans f.link⟩

@[simp, extproj] theorem Iso.trans_fin (e : X ≅ₓ Y) (f : Y ≅ₓ Z) (i : ι) :
    (Iso.trans e f).fin i = (e.fin i).trans (f.fin i) := rfl
@[simp, extproj] theorem Iso.trans_lim (e : X ≅ₓ Y) (f : Y ≅ₓ Z) :
    (Iso.trans e f).lim = e.lim.trans f.lim := rfl

@[implicit_reducible] def Iso.symm (e : X ≅ₓ Y) : Y ≅ₓ X :=
  ⟨fun i => (e.fin i).symm, e.lim.symm, e.link.symm⟩

@[simp, extproj] theorem Iso.symm_fin (e : X ≅ₓ Y) (i : ι) :
    (Iso.symm e).fin i = (e.fin i).symm := rfl
@[simp, extproj] theorem Iso.symm_lim (e : X ≅ₓ Y) :
    (Iso.symm e).lim = e.lim.symm := rfl

@[implicit_reducible] def Iso.ofFin (e : ∀ i, X.fin i ≅ₒ Y.fin i) : X ≅ₓ Y :=
  ⟨fun i => e i, X.link.mapIso Y.link e, rfl⟩

@[simp, extproj] theorem Iso.ofFin_fin (e : ∀ i, X.fin i ≅ₒ Y.fin i) (i : ι) :
    (Iso.ofFin (X := X) (Y := Y) e).fin i = e i := rfl
@[simp, extproj] theorem Iso.ofFin_lim (e : ∀ i, X.fin i ≅ₒ Y.fin i) :
    (Iso.ofFin (X := X) (Y := Y) e).lim = X.link.mapIso Y.link e := rfl

@[implicit_reducible] def Cut.ofFin [P.Exact] (U : ∀ i, (X.fin i).Cut) : X.Cut :=
  ⟨fun i => U i, X.link.cut U, rfl⟩

@[simp, extproj] theorem Cut.ofFin_fin [P.Exact] (U : ∀ i, (X.fin i).Cut) (i : ι) :
    (Cut.ofFin (X := X) U).fin i = U i := rfl
@[simp, extproj] theorem Cut.ofFin_lim [P.Exact] (U : ∀ i, (X.fin i).Cut) :
    (Cut.ofFin (X := X) U).lim = X.link.cut U := rfl

instance : Zero (X ⟶ₓ Y) :=
  ⟨⟨fun _ => 0, 0, X.link.map_zero Y.link⟩⟩

@[simp, extproj] theorem Hom.zero_fin (i : ι) :
    (0 : X ⟶ₓ Y).fin i = 0 := rfl
@[simp, extproj] theorem Hom.zero_lim :
    (0 : X ⟶ₓ Y).lim = 0 := rfl

instance : Add (X ⟶ₓ Y) :=
  ⟨fun f g => ⟨fun i => (f.fin i) + (g.fin i), f.lim + g.lim, f.link.add g.link⟩⟩

@[simp, extproj] theorem Hom.add_fin (f g : X ⟶ₓ Y) (i : ι) :
    (f + g).fin i = (f.fin i) + (g.fin i) := rfl
@[simp, extproj] theorem Hom.add_lim (f g : X ⟶ₓ Y) :
    (f + g).lim = f.lim + g.lim := rfl

instance : Neg (X ⟶ₓ Y) :=
  ⟨fun f => ⟨fun i => -(f.fin i), -f.lim, f.link.neg⟩⟩

@[simp, extproj] theorem Hom.neg_fin (f : X ⟶ₓ Y) (i : ι) :
    (-f).fin i = -(f.fin i) := rfl
@[simp, extproj] theorem Hom.neg_lim (f : X ⟶ₓ Y) :
    (-f).lim = -f.lim := rfl

instance : Sub (X ⟶ₓ Y) :=
  ⟨fun f g => ⟨fun i => (f.fin i) - (g.fin i), f.lim - g.lim, f.link.sub g.link⟩⟩

@[simp, extproj] theorem Hom.sub_fin (f g : X ⟶ₓ Y) (i : ι) :
    (f - g).fin i = (f.fin i) - (g.fin i) := rfl
@[simp, extproj] theorem Hom.sub_lim (f g : X ⟶ₓ Y) :
    (f - g).lim = f.lim - g.lim := rfl

instance : AddCommGroup (X ⟶ₓ Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := Hom.ext fun _ => add_assoc _ _ _
  zero_add f := Hom.ext fun _ => zero_add _
  add_zero f := Hom.ext fun _ => add_zero _
  neg_add_cancel f := Hom.ext fun _ => neg_add_cancel _
  add_comm f g := Hom.ext fun _ => add_comm _ _
  sub_eq_add_neg f g := Hom.ext fun _ => sub_eq_add_neg _ _

@[simp, extproj] theorem Hom.sum_fin {κ : Type*} (s : Finset κ) (f : κ → X ⟶ₓ Y) (i : ι) :
    (∑ j ∈ s, f j).fin i = ∑ j ∈ s, (f j).fin i :=
  map_sum (⟨⟨fun g => g.fin i, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ₓ Y) →+ _) f s

@[simp, extproj] theorem Hom.sum_lim {κ : Type*} (s : Finset κ) (f : κ → X ⟶ₓ Y) :
    (∑ j ∈ s, f j).lim = ∑ j ∈ s, (f j).lim :=
  map_sum (⟨⟨fun g => g.lim, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ₓ Y) →+ _) f s

@[simp] theorem Hom.id_comp (f : X ⟶ₓ Y) : Y.id ∘ₓ f = f := rfl
@[simp] theorem Hom.comp_id (f : X ⟶ₓ Y) : f ∘ₓ X.id = f := rfl
theorem Hom.comp_assoc {W : P.External} (h : Y ⟶ₓ Z) (g : X ⟶ₓ Y) (f : W ⟶ₓ X) :
    (h ∘ₓ g) ∘ₓ f = h ∘ₓ (g ∘ₓ f) := rfl

@[simp] theorem Iso.refl_hom (X : P.External) : (Iso.refl X).hom = X.id := rfl
theorem Iso.trans_hom (e : X ≅ₓ Y) (f : Y ≅ₓ Z) : (e.trans f).hom = f.hom ∘ₓ e.hom := rfl
@[simp] theorem Iso.symm_comp (e : X ≅ₓ Y) : e.symm.hom ∘ₓ e.hom = X.id :=
  Hom.ext fun i => Obj.Hom.ext (e.fin i).symm_apply_apply
@[simp] theorem Iso.comp_symm (e : X ≅ₓ Y) : e.hom ∘ₓ e.symm.hom = Y.id :=
  Hom.ext fun i => Obj.Hom.ext (e.fin i).apply_symm_apply

section Lift
variable [P.Exact] {u : Ultrafilter ι} {s : ι → ℝ}

@[implicit_reducible] def ofLim (h : P.Ultra u s) (x : D.Obj) : P.External :=
  ⟨(h.lift x).choose, x, (h.lift x).choose_spec.some⟩

@[simp, extproj] theorem ofLim_lim (h : P.Ultra u s) (x : D.Obj) : (ofLim h x).lim = x := rfl

@[implicit_reducible] def Cut.ofLim (h : P.Ultra u s) (U : X.lim.Cut) : X.Cut :=
  ⟨(h.cut_surj X.link U).choose, U, (h.cut_surj X.link U).choose_spec⟩

@[simp, extproj] theorem Cut.ofLim_lim (h : P.Ultra u s) (U : X.lim.Cut) :
    (Cut.ofLim (X := X) h U).lim = U := rfl

end Lift

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

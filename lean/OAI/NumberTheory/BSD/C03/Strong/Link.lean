module

public import OAI.NumberTheory.BSD.C03.Strong.Map
public import OAI.NumberTheory.BSD.C03.Faithful

/-!
# Bundle links for arithmetic maps: algebra of maps
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Map.Link

variable {A A' : AC} {F : Map A A'}
variable {X Y Z : A.Bundle} {x y z : A'.Bundle}
variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

theorem relHom_iff {f : X ⟶ᵦ Y} {f' : x ⟶ᵦ y} : l.relHom m f f' ↔ l.map m f = f' :=
  ⟨relHom.eq, by rintro rfl; rfl⟩

theorem relIso_iff {e : X ≅ᵦ Y} {e' : x ≅ᵦ y} : l.relIso m e e' ↔ l.mapIso m e = e' :=
  ⟨relIso.eq, by rintro rfl; rfl⟩

theorem relHom_iff_fiber {f : X ⟶ᵦ Y} {f' : x ⟶ᵦ y} :
    l.relHom m f f' ↔ l.fiber.relHom m.fiber f.fiber f'.fiber :=
  ⟨relHom.fiber, fun h => (l.relHom_iff m).mpr (Bundle.Hom.ext_fiber h.eq)⟩

theorem relIso_iff_fiber {e : X ≅ᵦ Y} {e' : x ≅ᵦ y} :
    l.relIso m e e' ↔ l.fiber.relIso m.fiber e.fiber e'.fiber :=
  l.relHom_iff_fiber m (f := e.hom) (f' := e'.hom)

theorem ext_fiber {l l' : F.Link X x} (h : l.fiber = l'.fiber) : l = l' := by
  have e : l.relHom l' X.id x.id :=
    (l.relHom_iff_fiber l').mpr (by rw [h]; exact l'.fiber.rel_id)
  exact ext (AddFun.Link.eq_of_rel_id e.obj)

theorem integral {f f'} (h : l.fiber.relHom m.fiber f f') (hf : X.Integral Y f) :
    x.Integral y f' := by
  rw [← h.eq]
  exact (l.map m hf.lift).integral

@[xfer] theorem rel_id : l.relHom l X.id x.id := l.obj.rel_id
@[xfer] theorem rel_zero : l.relHom m 0 0 := l.obj.rel_zero m.obj
@[xfer] theorem rel_refl : l.relIso l (.refl _) (.refl _) := l.rel_id

@[simp] theorem map_id : l.map l X.id = x.id := l.rel_id.eq
@[simp] theorem map_zero : l.map m 0 = 0 := (l.rel_zero m).eq
@[simp] theorem mapIso_refl : l.mapIso l (.refl _) = .refl _ := l.rel_refl.eq

@[simp] theorem map_add (f g : X ⟶ᵦ Y) :
    l.map m (f + g) = l.map m f + l.map m g :=
  Bundle.Hom.ext (l.obj.map_add m.obj f.obj g.obj)

def mapAdd : (X ⟶ᵦ Y) →+ (x ⟶ᵦ y) :=
  ⟨⟨l.map m, l.map_zero m⟩, l.map_add m⟩

namespace relHom

variable {l m n} {f g : X ⟶ᵦ Y} {f' g' : x ⟶ᵦ y}

theorem unique (h : l.relHom m f f') (k : l.relHom m f g') : f' = g' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relHom m f f') (k : l.relHom m g g') (e : f = g) : f' = g' := by
  subst g
  exact h.unique k

@[xfer] theorem comp {g : Y ⟶ᵦ Z} {g' : y ⟶ᵦ z}
    (k : m.relHom n g g') (h : l.relHom m f f') :
    l.relHom n (g ∘ᵦ f) (g' ∘ᵦ f') :=
  k.obj.comp h.obj

@[xfer] theorem add (h : l.relHom m f f') (k : l.relHom m g g') :
    l.relHom m (f + g) (f' + g') := by
  rw [← h.eq, ← k.eq, l.relHom_iff m, map_add]

@[xfer] theorem neg (h : l.relHom m f f') : l.relHom m (-f) (-f') := by
  rw [← h.eq, l.relHom_iff]
  exact map_neg (l.mapAdd m) f

@[xfer] theorem sub (h : l.relHom m f f') (k : l.relHom m g g') :
    l.relHom m (f - g) (f' - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

@[xfer] theorem sum {ι : Type*} {s : Finset ι} {f : ι → (X ⟶ᵦ Y)} {f' : ι → (x ⟶ᵦ y)}
    (h : ∀ i ∈ s, l.relHom m (f i) (f' i)) :
    l.relHom m (∑ i ∈ s, f i) (∑ i ∈ s, f' i) :=
  (l.relHom_iff m).mpr ((map_sum (l.mapAdd m) f s).trans
    (Finset.sum_congr rfl fun i hi => (h i hi).eq))

end relHom

namespace relIso

variable {l m n} {e f : X ≅ᵦ Y} {e' f' : x ≅ᵦ y}

theorem unique (h : l.relIso m e e') (k : l.relIso m e f') : e' = f' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relIso m e e') (k : l.relIso m f f') (g : e = f) : e' = f' := by
  subst f
  exact h.unique k

@[xfer] theorem trans (h : l.relIso m e e') {f : Y ≅ᵦ Z} {f' : y ≅ᵦ z} (k : m.relIso n f f') :
    l.relIso n (e.trans f) (e'.trans f') := h.obj.trans k.obj

@[xfer] theorem symm (h : l.relIso m e e') : m.relIso l e.symm e'.symm := h.obj.symm

attribute [xfer] hom

end relIso

theorem map_comp (g : Y ⟶ᵦ Z) (f : X ⟶ᵦ Y) :
    l.map n (g ∘ᵦ f) = m.map n g ∘ᵦ l.map m f :=
  ((m.rel_map n g).comp (l.rel_map m f)).eq

theorem mapIso_trans (e : X ≅ᵦ Y) (f : Y ≅ᵦ Z) :
    l.mapIso n (e.trans f) = (l.mapIso m e).trans (m.mapIso n f) :=
  ((l.rel_mapIso m e).trans (m.rel_mapIso n f)).eq

@[simp] theorem mapIso_symm (e : X ≅ᵦ Y) :
    m.mapIso l e.symm = (l.mapIso m e).symm := (l.rel_mapIso m e).symm.eq

section

variable (l' : F.Link X y) (l'' : F.Link X z)

@[simp] theorem change_self : l.change l = .refl _ :=
  Bundle.Iso.ext l.obj.change_self

@[simp] theorem symm_change : (l.change l').symm = l'.change l :=
  Bundle.Iso.ext (l.obj.symm_change l'.obj)

@[simp] theorem change_trans : (l.change l').trans (l'.change l'') = l.change l'' :=
  Bundle.Iso.ext (l.obj.change_trans l'.obj l''.obj)

@[simp] theorem relink_change : l.relink (l.change l') = l' :=
  ext (l.obj.relink_change l'.obj)

@[simp] theorem change_relink (e : x ≅ᵦ y) : l.change (l.relink e) = e :=
  Bundle.Iso.ext (l.obj.change_relink e.obj)

theorem eq_of_rel_id {l l' : F.Link X x} (h : l.relHom l' X.id x.id) : l = l' :=
  ext (AddFun.Link.eq_of_rel_id h.obj)

end

variable {A'' : AC} {H : Map A' A''} {a b : A''.Bundle}
variable {l m} {k : H.Link x a} {k' : H.Link y b}

theorem relHom.trans {f f' f''} (h : l.relHom m f f') (g : k.relHom k' f' f'') :
    (k.comp l).relHom (k'.comp m) f f'' := h.obj.trans g.obj

theorem relIso.trans_link {f f' f''} (h : l.relIso m f f') (g : k.relIso k' f' f'') :
    (k.comp l).relIso (k'.comp m) f f'' := h.obj.trans_link g.obj

@[simp] theorem comp_map (f : X ⟶ᵦ Y) :
    (k.comp l).map (k'.comp m) f = k.map k' (l.map m f) :=
  ((l.rel_map m f).trans (k.rel_map k' _)).eq

@[simp] theorem comp_mapIso (e : X ≅ᵦ Y) :
    (k.comp l).mapIso (k'.comp m) e = k.mapIso k' (l.mapIso m e) :=
  ((l.rel_mapIso m e).trans_link (k.rel_mapIso k' _)).eq

@[simp] theorem id_map (f : X ⟶ᵦ Y) : (id X).map (id Y) f = f :=
  Bundle.Hom.ext (AddFun.Link.id_map _)

end OAI.NumberTheory.BSD.AC.Map.Link

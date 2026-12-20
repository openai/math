module
public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.BSD.Cat.XferAttr

/-!
# Tensor: binary calculus

Basic identities, monoidal functor and Link algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]
variable {X X' X'' Y Y' Y'' Z Z' : C.Obj}
variable {ι : Type*}

namespace Obj

theorem pentagon (W X Y Z : C.Obj) :
    W.id ⊗ₕ (assoc X Y Z).hom ∘ₒ (assoc W (X ⊗ₒ Y) Z).hom ∘ₒ (assoc W X Y).hom ⊗ₕ Z.id =
      (assoc W X (Y ⊗ₒ Z)).hom ∘ₒ (assoc (W ⊗ₒ X) Y Z).hom :=
  Tensor.pentagon W X Y Z

theorem triangle (X Y : C.Obj) :
    X.id ⊗ₕ (unitLeft Y).hom ∘ₒ (assoc X C.unit Y).hom =
      (unitRight X).hom ⊗ₕ Y.id :=
  Tensor.triangle X Y

@[simp] theorem braid_braid (X Y : C.Obj) :
    (braid Y X).hom ∘ₒ (braid X Y).hom = (X ⊗ₒ Y).id :=
  Tensor.symmetry X Y

theorem hexagon (X Y Z : C.Obj) :
    (assoc Y Z X).hom ∘ₒ (braid X (Y ⊗ₒ Z)).hom ∘ₒ (assoc X Y Z).hom =
      Y.id ⊗ₕ (braid X Z).hom ∘ₒ (assoc Y X Z).hom ∘ₒ (braid X Y).hom ⊗ₕ Z.id :=
  Tensor.hexagon X Y Z

namespace Hom

@[simp] theorem zero_tens (g : Y ⟶ₒ Y') :
    (0 : X ⟶ₒ X') ⊗ₕ g = 0 := by
  simpa using (add_tens (0 : X ⟶ₒ X') 0 g).symm

@[simp] theorem tens_zero (f : X ⟶ₒ X') :
    f ⊗ₕ (0 : Y ⟶ₒ Y') = 0 := by
  simpa using (tens_add f (0 : Y ⟶ₒ Y') 0).symm

/-- Bilinear version of `⊗ₕ`. -/
def tensAdd :
    (X ⟶ₒ X') →+ (Y ⟶ₒ Y') →+ (X ⊗ₒ Y ⟶ₒ X' ⊗ₒ Y') where
  toFun f := ⟨⟨fun g => f ⊗ₕ g, tens_zero f⟩, tens_add f⟩
  map_zero' := AddMonoidHom.ext (fun g => zero_tens g)
  map_add' f f' := AddMonoidHom.ext (fun g => add_tens f f' g)

@[simp] theorem tensAdd_apply (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    tensAdd f g = f ⊗ₕ g := rfl

@[simp] theorem neg_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (-f) ⊗ₕ g = -(f ⊗ₕ g) :=
  map_neg (tensAdd.flip g) f

@[simp] theorem tens_neg (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    f ⊗ₕ (-g) = -(f ⊗ₕ g) :=
  map_neg (tensAdd f) g

theorem sub_tens (f f' : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (f - f') ⊗ₕ g = (f ⊗ₕ g) - (f' ⊗ₕ g) :=
  map_sub (tensAdd.flip g) f f'

theorem tens_sub (f : X ⟶ₒ X') (g g' : Y ⟶ₒ Y') :
    f ⊗ₕ (g - g') = (f ⊗ₕ g) - (f ⊗ₕ g') :=
  map_sub (tensAdd f) g g'

theorem sum_tens (s : Finset ι) (f : ι → X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (∑ i ∈ s, f i) ⊗ₕ g = ∑ i ∈ s, f i ⊗ₕ g :=
  map_sum (tensAdd.flip g) f s

theorem tens_sum (f : X ⟶ₒ X') (s : Finset ι) (g : ι → Y ⟶ₒ Y') :
    f ⊗ₕ (∑ i ∈ s, g i) = ∑ i ∈ s, f ⊗ₕ g i :=
  map_sum (tensAdd f) g s

@[simp] theorem tens_comp_tens (f' : X' ⟶ₒ X'') (g' : Y' ⟶ₒ Y'')
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    f' ⊗ₕ g' ∘ₒ f ⊗ₕ g = (f' ∘ₒ f) ⊗ₕ (g' ∘ₒ g) :=
  (tens_comp f' f g' g).symm

theorem tens_comp_tens_assoc {W : C.Obj} (f' : X' ⟶ₒ X'') (g' : Y' ⟶ₒ Y'')
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : W ⟶ₒ X ⊗ₒ Y) :
    f' ⊗ₕ g' ∘ₒ f ⊗ₕ g ∘ₒ h = (f' ∘ₒ f) ⊗ₕ (g' ∘ₒ g) ∘ₒ h := by
  rw [← assoc, tens_comp_tens]

/-- Apply first f then g. -/
theorem tens_fg (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    f ⊗ₕ g = X'.id ⊗ₕ g ∘ₒ f ⊗ₕ Y.id := by simp

/-- Apply first g then f. -/
theorem tens_gf (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    f ⊗ₕ g = f ⊗ₕ Y'.id ∘ₒ X.id ⊗ₕ g := by simp

@[simp] theorem tens_tens_apply (f' : X' ⟶ₒ X'') (g' : Y' ⟶ₒ Y'')
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (x : X ⊗ₒ Y) :
    (f' ⊗ₕ g') ((f ⊗ₕ g) x) = ((f' ∘ₒ f) ⊗ₕ (g' ∘ₒ g)) x :=
  DFunLike.congr_fun (tens_comp_tens f' g' f g) x

end Hom

@[simp] theorem Iso.tens_hom (a : X ≅ₒ X') (b : Y ≅ₒ Y') :
    (a.tens b).hom = a.hom ⊗ₕ b.hom := rfl

@[simp] theorem Iso.tens_apply (a : X ≅ₒ X') (b : Y ≅ₒ Y') (x : X ⊗ₒ Y) :
    (a.tens b) x = (a.hom ⊗ₕ b.hom) x := rfl

@[simp] theorem Iso.refl_tens_refl (X Y : C.Obj) :
    (Iso.refl X).tens (Iso.refl Y) = Iso.refl (X ⊗ₒ Y) :=
  Iso.ext (without_expected_type DFunLike.congr_fun (id_tens_id X Y))

theorem Iso.trans_tens (a : X ≅ₒ X') (a' : X' ≅ₒ X'') (b : Y ≅ₒ Y') (b' : Y' ≅ₒ Y'') :
    (a.trans a').tens (b.trans b') = (a.tens b).trans (a'.tens b') :=
  Iso.ext (without_expected_type DFunLike.congr_fun (Hom.tens_comp a'.hom a.hom b'.hom b.hom))

@[simp] theorem Iso.tens_symm (a : X ≅ₒ X') (b : Y ≅ₒ Y') :
    (a.tens b).symm = a.symm.tens b.symm := by
  ext x
  apply (a.tens b).injective
  rw [apply_symm_apply]
  have ha : a.hom ∘ₒ a.symm.hom = _ := Hom.ext (g := X'.id) a.apply_symm_apply
  have hb : b.hom ∘ₒ b.symm.hom = _ := Hom.ext (g := Y'.id) b.apply_symm_apply
  simp [ha, hb]

@[simp] theorem braid_symm (X Y : C.Obj) : (braid X Y).symm = braid Y X := by
  ext x
  apply (braid X Y).injective
  rw [Iso.apply_symm_apply]
  exact (DFunLike.congr_fun (braid_braid Y X) x).symm

@[simp] theorem braid_braid_apply (x : X ⊗ₒ Y) : braid Y X (braid X Y x) = x :=
  DFunLike.congr_fun (braid_braid X Y) x

theorem assoc_nat_apply (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z')
    (x : (X ⊗ₒ Y) ⊗ₒ Z) :
    assoc X' Y' Z' (((f ⊗ₕ g) ⊗ₕ h) x) = (f ⊗ₕ g ⊗ₕ h) (assoc X Y Z x) :=
  DFunLike.congr_fun (assoc_nat f g h) x

theorem braid_nat_apply (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (x : X ⊗ₒ Y) :
    braid X' Y' ((f ⊗ₕ g) x) = (g ⊗ₕ f) (braid X Y x) :=
  DFunLike.congr_fun (braid_nat f g) x

theorem unitLeft_nat_apply (f : X ⟶ₒ X') (x : C.unit ⊗ₒ X) :
    unitLeft X' ((C.unit.id ⊗ₕ f) x) = f (unitLeft X x) :=
  DFunLike.congr_fun (unitLeft_nat f) x

theorem unitRight_nat_apply (f : X ⟶ₒ X') (x : X ⊗ₒ C.unit) :
    unitRight X' ((f ⊗ₕ C.unit.id) x) = f (unitRight X x) :=
  DFunLike.congr_fun (unitRight_nat f) x

theorem tensLeft_obj (X Y : C.Obj) : X.tensLeft.obj Y = X ⊗ₒ Y := rfl
theorem tensRight_obj (X Y : C.Obj) : Y.tensRight.obj X = X ⊗ₒ Y := rfl

theorem tensLeft_map (X : C.Obj) (g : Y ⟶ₒ Y') :
    X.tensLeft.map g = X.id ⊗ₕ g := rfl
theorem tensRight_map (f : X ⟶ₒ X') (Y : C.Obj) :
    Y.tensRight.map f = f ⊗ₕ Y.id := rfl

end Obj

theorem Sq.tens {A A' B B' : C.Obj}
    {l : A ⟶ₒ X} {r : B ⟶ₒ Y} {t : A ⟶ₒ B} {b : X ⟶ₒ Y}
    {l' : A' ⟶ₒ X'} {r' : B' ⟶ₒ Y'} {t' : A' ⟶ₒ B'} {b' : X' ⟶ₒ Y'}
    (h : Sq l r t b) (h' : Sq l' r' t' b') :
    Sq (l ⊗ₕ l') (r ⊗ₕ r') (t ⊗ₕ t') (b ⊗ₕ b') :=
  ⟨by rw [Hom.tens_comp_tens, h.w, h'.w, Hom.tens_comp]⟩

namespace Obj

theorem assoc_sq (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    Sq (assoc X Y Z).hom (assoc X' Y' Z').hom
      ((f ⊗ₕ g) ⊗ₕ h) (f ⊗ₕ g ⊗ₕ h) :=
  ⟨assoc_nat f g h⟩

theorem braid_sq (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    Sq (braid X Y).hom (braid X' Y').hom (f ⊗ₕ g) (g ⊗ₕ f) :=
  ⟨braid_nat f g⟩

theorem unitLeft_sq (f : X ⟶ₒ X') :
    Sq (unitLeft X).hom (unitLeft X').hom (C.unit.id ⊗ₕ f) f :=
  ⟨unitLeft_nat f⟩

theorem unitRight_sq (f : X ⟶ₒ X') :
    Sq (unitRight X).hom (unitRight X').hom (f ⊗ₕ C.unit.id) f :=
  ⟨unitRight_nat f⟩

end Obj

namespace AddFun

variable (F : AddFun C D) [F.Monoidal]

theorem tensIso_sq (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    Sq (F.tensIso X Y).hom (F.tensIso X' Y').hom
      (F.map (f ⊗ₕ g)) (F.map f ⊗ₕ F.map g) :=
  ⟨F.tensIso_nat f g⟩

theorem tensIso_assoc (X Y Z : C.Obj) :
    Sq (((F.tensIso X Y).hom ⊗ₕ (F.obj Z).id) ∘ₒ (F.tensIso _ _).hom)
      (((F.obj X).id ⊗ₕ (F.tensIso Y Z).hom) ∘ₒ (F.tensIso _ _).hom)
      (F.map (assoc X Y Z).hom) (assoc (F.obj X) (F.obj Y) (F.obj Z)).hom :=
  ⟨Monoidal.assoc X Y Z⟩

theorem tensIso_braid (X Y : C.Obj) :
    Sq (F.tensIso X Y).hom (F.tensIso Y X).hom
      (F.map (braid X Y).hom) (braid (F.obj X) (F.obj Y)).hom :=
  ⟨Monoidal.braid X Y⟩

theorem tensIso_unitLeft (X : C.Obj) :
    Sq ((F.unitIso.hom ⊗ₕ (F.obj X).id) ∘ₒ (F.tensIso _ _).hom)
      (F.obj X).id
      (F.map X.unitLeft.hom) (F.obj X).unitLeft.hom :=
  ⟨Monoidal.unitLeft X⟩

theorem tensIso_unitRight (X : C.Obj) :
    Sq (((F.obj X).id ⊗ₕ F.unitIso.hom) ∘ₒ (F.tensIso _ _).hom)
      (F.obj X).id
      (F.map X.unitRight.hom) (F.obj X).unitRight.hom :=
  ⟨Monoidal.unitRight X⟩

namespace Link

variable {F} {x y z x' y' : D.Obj}

theorem tens_iso_hom (l : F.Link X x) (m : F.Link Y y) :
    (l.tens m).iso.hom = l.iso.hom ⊗ₕ m.iso.hom ∘ₒ (F.tensIso X Y).hom := rfl

theorem relHom.tens {l : F.Link X x} {l' : F.Link X' x'}
    {m : F.Link Y y} {m' : F.Link Y' y'}
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {f' : x ⟶ₒ x'} {g' : y ⟶ₒ y'}
    (hf : l.relHom l' f f') (hg : m.relHom m' g g') :
    (l.tens m).relHom (l'.tens m') (f ⊗ₕ g) (f' ⊗ₕ g') :=
  (relHom_iff_sq ..).mpr ((F.tensIso_sq f g).vert (hf.sq.tens hg.sq))

theorem relIso.tens {l : F.Link X x} {l' : F.Link X' x'}
    {m : F.Link Y y} {m' : F.Link Y' y'}
    {f : X ≅ₒ X'} {g : Y ≅ₒ Y'} {f' : x ≅ₒ x'} {g' : y ≅ₒ y'}
    (hf : l.relIso l' f f') (hg : m.relIso m' g g') :
    (l.tens m).relIso (l'.tens m') (f.tens g) (f'.tens g') :=
  relHom.tens hf hg

@[simp] theorem map_tens (l : F.Link X x) (l' : F.Link X' x')
    (m : F.Link Y y) (m' : F.Link Y' y')
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (l.tens m).map (l'.tens m') (f ⊗ₕ g) = l.map l' f ⊗ₕ m.map m' g :=
  (relHom.tens (show l.relHom l' f _ from rfl) (show m.relHom m' g _ from rfl))

variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

theorem rel_assoc :
    ((l.tens m).tens n).relIso (l.tens (m.tens n)) (assoc X Y Z) (assoc x y z) := by
  apply (relHom_iff_sq ..).mpr
  simpa only [Hom.tens_comp_tens_assoc, Hom.comp_id, tens_iso_hom] using
    (F.tensIso_assoc X Y Z).vert (assoc_sq l.iso.hom m.iso.hom n.iso.hom).flip

theorem rel_braid : (l.tens m).relIso (m.tens l) (braid X Y) (braid x y) :=
  (relHom_iff_sq ..).mpr ((F.tensIso_braid X Y).vert (braid_sq l.iso.hom m.iso.hom).flip)

theorem rel_unitLeft : (F.unitLink.tens l).relIso l X.unitLeft x.unitLeft := by
  apply (relHom_iff_sq ..).mpr
  have h := (F.tensIso_unitLeft X).vert (unitLeft_sq l.iso.hom).flip
  rw [Hom.tens_comp_tens_assoc, Hom.id_comp, Hom.comp_id] at h
  exact h

theorem rel_unitRight : (l.tens F.unitLink).relIso l X.unitRight x.unitRight := by
  apply (relHom_iff_sq ..).mpr
  have h := (F.tensIso_unitRight X).vert (unitRight_sq l.iso.hom).flip
  rw [Hom.tens_comp_tens_assoc, Hom.id_comp, Hom.comp_id] at h
  exact h

attribute [xfer] relHom.tens relIso.tens rel_assoc rel_braid rel_unitLeft rel_unitRight tens unitLink

end Link

theorem tensIso_nat_assoc (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') {W : D.Obj}
    (h : W ⟶ₒ F.obj (X ⊗ₒ Y)) :
    (F.tensIso X' Y').hom ∘ₒ F.map (f ⊗ₕ g) ∘ₒ h =
      (F.map f ⊗ₕ F.map g) ∘ₒ (F.tensIso X Y).hom ∘ₒ h :=
  (F.tensIso_sq f g).w_assoc h

instance compMonoidal (G : AddFun D E) [G.Monoidal] : (G.comp F).Monoidal where
  tens X Y := (G.forTensorIso (F.tensIso X Y)).trans (G.tensIso _ _)
  unit := (G.forTensorIso F.unitIso).trans G.unitIso
  naturality f g := (((F.tensIso_sq f g).map G).vert (G.tensIso_sq _ _)).w
  assoc X Y Z := by
    have h := ((F.tensIso_assoc X Y Z).map G).vert (G.tensIso_assoc _ _ _)
    simp only [G.map_comp, Hom.assoc, tensIso_nat_assoc, G.map_id,
      Hom.tens_comp_tens_assoc, Hom.comp_id] at h
    exact h.w
  braid X Y := (((F.tensIso_braid X Y).map G).vert (G.tensIso_braid _ _)).w
  unitLeft X := by
    have h := ((F.tensIso_unitLeft X).map G).vert (G.tensIso_unitLeft _)
    simp only [G.map_comp, Hom.assoc, tensIso_nat_assoc, G.map_id,
      Hom.tens_comp_tens_assoc, Hom.comp_id] at h
    exact h.w
  unitRight X := by
    have h := ((F.tensIso_unitRight X).map G).vert (G.tensIso_unitRight _)
    simp only [G.map_comp, Hom.assoc, tensIso_nat_assoc, G.map_id,
      Hom.tens_comp_tens_assoc, Hom.comp_id] at h
    exact h.w

instance : (id C).Monoidal where
  tens _ _ := .refl _
  unit := .refl _
  naturality _ _ := rfl
  assoc X Y Z := by
    change X.id ⊗ₕ (Y ⊗ₒ Z).id ∘ₒ (assoc X Y Z).hom =
      (assoc X Y Z).hom ∘ₒ (X ⊗ₒ Y).id ⊗ₕ Z.id
    simp
  braid _ _ := rfl
  unitLeft X := by
    change X.unitLeft.hom = X.unitLeft.hom ∘ₒ C.unit.id ⊗ₕ X.id
    simp
  unitRight X := by
    change X.unitRight.hom = X.unitRight.hom ∘ₒ X.id ⊗ₕ C.unit.id
    simp

theorem comp_tensIso_hom (G : AddFun D E) [G.Monoidal] (X Y : C.Obj) :
    ((G.comp F).tensIso X Y).hom =
      (G.tensIso (F.obj X) (F.obj Y)).hom ∘ₒ G.map (F.tensIso X Y).hom := rfl

theorem comp_unitIso_hom (G : AddFun D E) [G.Monoidal] :
    (G.comp F).unitIso.hom = G.unitIso.hom ∘ₒ G.map F.unitIso.hom := rfl

variable {F} {G H : AddFun C D} [G.Monoidal] [H.Monoidal]

/-- Tensor compatibility of components (does not include naturality).

Caution: differently bracketed composites of monoidal functors are definitionally
equal as functors, but in general their tensor isos agree only propositionally.
Keep bracketings consistent or use `compMonoidal_assoc`. -/
structure TCompatible (F G : AddFun C D) [F.Monoidal] [G.Monoidal]
    (u : ∀ X, F.obj X ⟶ₒ G.obj X) : Prop where
  tens (X Y : C.Obj) : Sq (u (X ⊗ₒ Y)) (u X ⊗ₕ u Y) (F.tensIso X Y).hom (G.tensIso X Y).hom
  unit : Sq (u C.unit) D.unit.id F.unitIso.hom G.unitIso.hom

abbrev NatTrans.IsMonoidal (u : F.NatTrans G) : Prop := TCompatible F G u.app
abbrev NatIso.IsMonoidal (u : F.NatIso G) : Prop := TCompatible F G fun X => (u.app X).hom

namespace TCompatible

theorem refl (F : AddFun C D) [F.Monoidal] :
    TCompatible F F (fun X => (F.obj X).id) where
  tens X Y := by rw [id_tens_id]; exact .vid _
  unit := .vid _

theorem trans {u : ∀ X, F.obj X ⟶ₒ G.obj X} {v : ∀ X, G.obj X ⟶ₒ H.obj X}
    (hu : TCompatible F G u) (hv : TCompatible G H v) :
    TCompatible F H (fun X => v X ∘ₒ u X) where
  tens X Y := by rw [Hom.tens_comp]; exact (hu.tens X Y).vert (hv.tens X Y)
  unit := hu.unit.vert hv.unit

theorem symm {u : ∀ X, F.obj X ≅ₒ G.obj X}
    (hu : TCompatible F G fun X => (u X).hom) :
    TCompatible G F (fun X => (u X).symm.hom) where
  tens X Y := by
    rw [← Iso.tens_hom, ← Iso.tens_symm]
    exact Sq.vinv (hu.tens X Y)
  unit := by
    apply Sq.of_apply
    intro x
    simpa only [id_apply, Iso.hom_apply, Iso.apply_symm_apply] using
      (hu.unit.w_apply ((u C.unit).symm x)).symm

theorem post (H : AddFun D E) [H.Monoidal] {u : ∀ X, F.obj X ⟶ₒ G.obj X}
    (hu : TCompatible F G u) :
    TCompatible (H.comp F) (H.comp G) (fun X => H.map (u X)) where
  tens X Y := ((hu.tens X Y).map H).horiz (H.tensIso_sq _ _).flip
  unit := by
    have hs := hu.unit.map H
    rw [H.map_id] at hs
    exact hs.horiz (.vid _)

theorem pre (H : AddFun E C) [H.Monoidal] {u : ∀ X, F.obj X ⟶ₒ G.obj X}
    (hu : TCompatible F G u)
    (hnat : ∀ ⦃X Y⦄ (f : X ⟶ₒ Y), Sq (u X) (u Y) (F.map f) (G.map f)) :
    TCompatible (F.comp H) (G.comp H) (fun X => u (H.obj X)) where
  tens X Y := (hnat (H.tensIso X Y).hom).horiz (hu.tens _ _)
  unit := (hnat H.unitIso.hom).horiz hu.unit

end TCompatible

section Monoidal

theorem Monoidal_hom_ext {F : AddFun C D} {m n : F.Monoidal}
    (h : ∀ X Y, (@tensIso _ _ _ _ F m X Y).hom = (@tensIso _ _ _ _ F n X Y).hom)
    (hu : (@unitIso _ _ _ _ F m).hom = (@unitIso _ _ _ _ F n).hom) : m = n := by
  cases m
  cases n
  simp only [tensIso, unitIso] at h hu
  congr
  · funext X Y; exact Iso.ext (without_expected_type DFunLike.congr_fun (h X Y))
  · exact Iso.ext (without_expected_type DFunLike.congr_fun hu)

theorem compMonoidal_assoc {L : Stage} [L.Tensor] (H : AddFun E L) [H.Monoidal]
    (G : AddFun D E) [G.Monoidal] (F : AddFun C D) [F.Monoidal] :
    compMonoidal F (H.comp G) = compMonoidal (G.comp F) H := by
  apply Monoidal_hom_ext
  · intro X Y
    change (((H.comp G).comp F).tensIso X Y).hom =
      ((H.comp (G.comp F)).tensIso X Y).hom
    simp only [comp_tensIso_hom, H.map_comp]
    rfl
  · change ((H.comp G).comp F).unitIso.hom =
      (H.comp (G.comp F)).unitIso.hom
    simp only [comp_unitIso_hom, H.map_comp]
    rfl


theorem id_compMonoidal (F : AddFun C D) [m : F.Monoidal] :
    compMonoidal F (id D) = m :=
  Monoidal_hom_ext (fun _ _ => rfl) rfl

theorem comp_idMonoidal (F : AddFun C D) [m : F.Monoidal] :
    compMonoidal (id C) F = m := by
  apply Monoidal_hom_ext
  · intro X Y
    change (F.tensIso X Y).hom ∘ₒ F.map (X ⊗ₒ Y).id = (F.tensIso X Y).hom
    rw [F.map_id, Hom.comp_id]
  · change F.unitIso.hom ∘ₒ F.map C.unit.id = F.unitIso.hom
    rw [F.map_id, Hom.comp_id]

end Monoidal

end AddFun


namespace Obj

variable {f : X ⟶ₒ X'} {f' : X' ⟶ₒ X''} {g : Y ⟶ₒ Y'} {g' : Y' ⟶ₒ Y''}

theorem Hom.RExact.id_tens (h : g.RExact g') (X : C.Obj) :
    (X.id ⊗ₕ g).RExact (X.id ⊗ₕ g') :=
  Tensor.rexact X h

theorem Hom.RExact.tens_id (h : f.RExact f') (Y : C.Obj) :
    (f ⊗ₕ Y.id).RExact (f' ⊗ₕ Y.id) :=
  (braid_sq Y.id f).flip.rexact (braid_sq Y.id f').flip (h.id_tens Y)

instance (Y : C.Obj) : Y.tensRight.RExact where
  map_rexact h := h.tens_id Y

theorem Hom.id_tens_surjective (hg : Function.Surjective g) (X : C.Obj) :
    Function.Surjective (X.id ⊗ₕ g) :=
  ((show g.ker.incl.RExact g from ⟨g.ker.range_incl, hg⟩).id_tens X).2

theorem Hom.tens_id_surjective (hf : Function.Surjective f) (Y : C.Obj) :
    Function.Surjective (f ⊗ₕ Y.id) :=
  ((show f.ker.incl.RExact f from ⟨f.ker.range_incl, hf⟩).tens_id Y).2

theorem Hom.tens_surjective (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (f ⊗ₕ g) := by
  rw [Hom.tens_fg]
  exact (Hom.id_tens_surjective hg _).comp (Hom.tens_id_surjective hf _)

theorem Hom.LExact.id_tens (h : g.LExact g') (hX : X.Flat) :
    (X.id ⊗ₕ g).LExact (X.id ⊗ₕ g') := by
  let : X.tensLeft.Exact := hX
  exact X.tensLeft.map_lexact h

theorem Hom.LExact.tens_id (h : f.LExact f') (hY : Y.Flat) :
    (f ⊗ₕ Y.id).LExact (f' ⊗ₕ Y.id) :=
  (braid_sq Y.id f).flip.lexact (braid_sq Y.id f').flip (h.id_tens hY)

theorem Hom.Short.id_tens (h : g.Short g') (hX : X.Flat) :
    (X.id ⊗ₕ g).Short (X.id ⊗ₕ g') :=
  ⟨((show g.LExact g' from ⟨h.1,h.2.1⟩).id_tens hX).1, Hom.RExact.id_tens h.2 X⟩

theorem Hom.Short.tens_id (h : f.Short f') (hY : Y.Flat) :
    (f ⊗ₕ Y.id).Short (f' ⊗ₕ Y.id) :=
  (braid_sq Y.id f).flip.short (braid_sq Y.id f').flip (h.id_tens hY)

theorem Hom.id_tens_injective (hg : Function.Injective g) (hX : X.Flat) :
    Function.Injective (X.id ⊗ₕ g) :=
  ((show g.LExact g.range.proj from ⟨hg,g.range.ker_proj.symm⟩).id_tens hX).1

theorem Hom.tens_id_injective (hf : Function.Injective f) (hY : Y.Flat) :
    Function.Injective (f ⊗ₕ Y.id) :=
  ((show f.LExact f.range.proj from ⟨hf,f.range.ker_proj.symm⟩).tens_id hY).1

theorem Hom.tens_injective_fg (hf : Function.Injective f) (hg : Function.Injective g)
    (hX' : X'.Flat) (hY : Y.Flat) :
    Function.Injective (f ⊗ₕ g) := by
  rw [Hom.tens_fg]
  exact (Hom.id_tens_injective hg hX').comp (Hom.tens_id_injective hf hY)

theorem Hom.tens_injective_gf (hf : Function.Injective f) (hg : Function.Injective g)
    (hX : X.Flat) (hY' : Y'.Flat) :
    Function.Injective (f ⊗ₕ g) := by
  rw [Hom.tens_gf]
  exact (Hom.tens_id_injective hf hY').comp (Hom.id_tens_injective hg hX)

theorem Hom.tens_injective [C.TensorFlat] (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (f ⊗ₕ g) :=
  Hom.tens_injective_fg hf hg X'.flat Y.flat

theorem Flat.leftExact (hX : X.Flat) : X.tensLeft.Exact := hX
theorem Flat.rightExact (hY : Y.Flat) : Y.tensRight.Exact where
  map_lexact h := h.tens_id hY

instance [C.TensorFlat] (Y : C.Obj) : Y.tensRight.Exact := Y.flat.rightExact

theorem flat_unit (C : Stage) [C.Tensor] : C.unit.Flat where
  map_lexact {_X _Y _Z f g} h :=
    (unitLeft_sq f).flip.hinv.lexact (unitLeft_sq g).flip.hinv h

theorem Flat.tens (hX : X.Flat) (hY : Y.Flat) : (X ⊗ₒ Y).Flat := by
  suffices hh : ∀ {A B : C.Obj} (f : A ⟶ₒ B),
      Sq (X.id ⊗ₕ Y.id ⊗ₕ f) ((X ⊗ₒ Y).id ⊗ₕ f)
        (assoc X Y A).symm.hom (assoc X Y B).symm.hom from
    { map_lexact := fun {A B C f g} h => (hh f).lexact (hh g) ((h.id_tens hY).id_tens hX) }
  intro A B f
  rw [← id_tens_id X Y]
  exact (assoc_sq X.id Y.id f).flip.hinv

theorem Flat.of_iso (hX : X.Flat) (e : X ≅ₒ Y) : Y.Flat := by
  suffices hh : ∀ {A B : C.Obj} (f : A ⟶ₒ B),
      Sq (X.id ⊗ₕ f) (Y.id ⊗ₕ f)
        (e.tens (Iso.refl A)).hom (e.tens (Iso.refl B)).hom from
    { map_lexact := fun {A B C f g} h => (hh f).lexact (hh g) (h.id_tens hX) }
  intro A B f
  exact (Sq.vid e.hom).tens (Sq.hid f)

theorem Iso.flat_iff (e : X ≅ₒ Y) : X.Flat ↔ Y.Flat :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

end Obj
end OAI.NumberTheory.ShaFiniteness.Stage

module
public import OAI.NumberTheory.BSD.Cat.ExactCriteria
public import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Fully faithful, essentially surjective functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj
variable {C D E : Stage} {F : AddFun C D}
variable {X Y : C.Obj} {x y : D.Obj}

theorem Link.injective_comp {G : AddFun D E} [G.Faithful] {Z : E.Obj}
    (k : G.Link x Z) : Function.Injective (fun l : F.Link X x => k.comp l) := by
  intro a b h
  apply Link.ext
  apply Iso.ext_hom
  apply G.injective_map
  exact (Hom.cancel_left k.iso.injective).mp (congrArg (fun l => l.iso.hom) h)

namespace Link
variable [F.Full] (l : F.Link X x) (m : F.Link Y y)

theorem surjective_map : Function.Surjective (l.map m) := by
  intro f
  obtain ⟨g,h⟩ := F.surjective_map (m.iso.symm.hom ∘ₒ f ∘ₒ l.iso.hom)
  refine ⟨g, ?_⟩
  ext
  simp [map,h]

def preimage (f : x ⟶ₒ y) : X ⟶ₒ Y := (l.surjective_map m f).choose

theorem rel_preimage (f : x ⟶ₒ y) : l.relHom m (l.preimage m f) f :=
  (l.surjective_map m f).choose_spec

@[simp] theorem map_preimage (f : x ⟶ₒ y) : l.map m (l.preimage m f) = f :=
  l.rel_preimage m f

variable [F.Faithful]

@[simp] theorem preimage_map (f : X ⟶ₒ Y) : l.preimage m (l.map m f) = f :=
  l.injective_map m (l.map_preimage m _)

def preimageIso (e : x ≅ₒ y) : X ≅ₒ Y where
  hom := l.preimage m e.hom
  bijective := ⟨(l.rel_preimage m _).reflect_injective e.injective,
    (l.rel_preimage m _).reflect_surjective e.surjective⟩

theorem rel_preimageIso (e : x ≅ₒ y) : l.relIso m (l.preimageIso m e) e :=
  l.rel_preimage m e.hom

end Link

variable (F)

theorem exists_link [F.EssSurj] (x : D.Obj) : ∃ X, Nonempty (F.Link X x) := by
  obtain ⟨X, ⟨e⟩⟩ := F.essSurj x
  exact ⟨X, ⟨⟨e⟩⟩⟩

def essObj [F.EssSurj] (x : D.Obj) : C.Obj := (F.exists_link x).choose

def essLink [F.EssSurj] (x : D.Obj) : F.Link (essObj F x) x :=
  (F.exists_link x).choose_spec.some

variable [F.Full] [F.Faithful] [F.EssSurj]

def inverse : AddFun D C where
  obj := essObj F
  map := (essLink F _).preimage (essLink F _)
  map_id X := (essLink F X).injective_map (essLink F X) (by simp)
  map_comp g f := by
    apply (essLink F _).injective_map (essLink F _)
    rw [Link.map_comp _ (essLink F _)]
    simp
  map_add f g := (essLink F _).injective_map (essLink F _) (by simp)

def counitLink (x : D.Obj) : F.Link (F.inverse.obj x) x := F.essLink x

theorem rel_inverse (f : x ⟶ₒ y) :
    (F.counitLink x).relHom (F.counitLink y) (F.inverse.map f) f :=
  (F.essLink x).rel_preimage (F.essLink y) f

def counitInv : (F.comp F.inverse).NatIso (id D) where
  app x := (F.counitLink x).iso
  naturality f := (F.rel_inverse f).comm

instance : F.inverse.Full where
  surjective_map {x y} f := by
    use (F.counitLink x).map (F.counitLink y) f
    exact (F.counitLink x).preimage_map (F.counitLink y) _

instance : F.inverse.Faithful :=
  Faithful.of_comp F F.counitInv.symm.faithful

instance : F.inverse.Exact :=
  Exact.of_comp F F.counitInv.symm.exact

instance [F.Vol] : F.inverse.Vol where
  vol_obj x := (F.counitLink x).vol.symm

namespace Link
variable {F}

def invert (l : F.Link X x) : F.inverse.Link x X where
  iso := (F.counitLink x).preimageIso l (.refl _)

theorem rel_invert (l : F.Link X x) :
    (F.counitLink x).relIso l l.invert.iso (.refl x) :=
  (F.counitLink x).rel_preimageIso l _

variable {l : F.Link X x} {m : F.Link Y y}
variable {f : X ⟶ₒ Y} {f' : x ⟶ₒ y}

theorem relHom.invert (h : l.relHom m f f') :
    l.invert.relHom m.invert f' f :=
  (relHom_iff _ _).mpr <|
    (((m.rel_invert.hom).comp (F.rel_inverse f')).eq_iff
      (h.comp l.rel_invert.hom)).mp (by simp)

theorem relIso.invert {e : X ≅ₒ Y} {e' : x ≅ₒ y} (h : l.relIso m e e') :
    l.invert.relIso m.invert e' e := h.hom.invert

@[simp] theorem invert_relHom :
    l.invert.relHom m.invert f' f ↔ l.relHom m f f' :=
  ⟨fun h => (h.eq_iff (l.rel_map m f).invert).mp rfl |>.symm,relHom.invert⟩

end Link

def unitInv : (id C).NatIso (F.inverse.comp F) :=
  NatIso.symm {
    app X := (F.root X).invert.iso
    naturality f := (F.root_rel_map f).invert.comm }

instance : F.inverse.EssSurj where
  essSurj X := ⟨_, ⟨(F.unitInv.app X).symm⟩⟩

theorem exact_of_equivalence : F.Exact :=
  Exact.of_comp F.inverse F.unitInv.exact

theorem rel_unitInv (X : C.Obj) :
    (F.root X).relIso (F.counitLink _) (F.unitInv.app X) (.refl _) :=
  by simpa [unitInv] using (F.root X).rel_invert.symm

theorem triangle (X : C.Obj) :
    (F.counitInv.app _).hom ∘ₒ F.map (F.unitInv.app X).hom = (F.obj X).id :=
  (F.rel_unitInv X).hom.comm

theorem triangle' (x : D.Obj) :
    F.inverse.map (F.counitInv.app x).hom ∘ₒ (F.unitInv.app _).hom =
      (F.inverse.obj x).id :=
  have t := (F.rel_inverse (F.counitInv.app x).hom).comp (F.rel_unitInv _).hom
  (t.eq_iff ((F.root _).rel_change (F.counitLink x)).hom).mp (by simp [counitInv])

namespace Link
variable {F}

theorem comp_invert (l : F.Link X x) :
    l.comp l.invert = (id x).pull F.counitInv := by
  apply Link.ext
  apply Iso.ext_hom
  exact l.rel_invert.hom.comm

@[simp] theorem cut_invert_cut (l : F.Link X x) (u : x.Cut) :
    l.cut (l.invert.cut u) = u := by
  rw [← comp_cut,comp_invert,pull_cut,id_cut]

theorem surjective_cut (l : F.Link X x) : Function.Surjective l.cut :=
  fun u => ⟨_,l.cut_invert_cut u⟩

@[simp] theorem invert_cut_cut (l : F.Link X x) (U : X.Cut) :
    l.invert.cut (l.cut U) = U := l.injective_cut (l.cut_invert_cut _)

@[simp] theorem invert_relCut (l : F.Link X x) (u : x.Cut) (U : X.Cut) :
    l.invert.relCut u U ↔ l.relCut U u := by
  rw [relCut,← l.injective_cut.eq_iff,cut_invert_cut,eq_comm]
  rfl

theorem relCut.invert {l : F.Link X x} {u : x.Cut} {U : X.Cut} (h : l.relCut U u) :
    l.invert.relCut u U := (invert_relCut ..).mpr h

theorem invert_comp (l : F.Link X x) :
    l.invert.comp l = (id X).pull F.unitInv.symm := by
  apply Link.ext
  apply Iso.ext_hom
  change l.invert.iso.hom ∘ₒ F.inverse.map l.iso.hom = X.id ∘ₒ (F.unitInv.symm.app _).hom
  simpa [unitInv] using ((F.root X).rel_change l).invert.hom.comm

end Link

theorem surjective_cut : Function.Surjective (F.cut (X := X)) := by
  intro u
  obtain ⟨U,h⟩ := (F.root X).surjective_cut u
  exact ⟨U,by rwa [← root_cut]⟩

/-! ## Monoidal structure -/

variable [C.Tensor] [D.Tensor] [F.Monoidal]

def inverseTens (x y : D.Obj) :
    F.inverse.obj (x ⊗ₒ y) ≅ₒ F.inverse.obj x ⊗ₒ F.inverse.obj y :=
  (F.counitLink _).preimageIso ((F.counitLink x).tens (F.counitLink y)) (.refl _)

def inverseUnit : F.inverse.obj D.unit ≅ₒ C.unit :=
  (F.counitLink _).preimageIso F.unitLink (.refl _)

open Link

theorem rel_inverseTens (x y : D.Obj) :
    (F.counitLink _).relHom ((F.counitLink x).tens (F.counitLink y))
      (F.inverseTens x y).hom (x ⊗ₒ y).id :=
  (F.counitLink _).rel_preimage _ _

theorem rel_inverseUnit :
    (F.counitLink _).relHom F.unitLink F.inverseUnit.hom D.unit.id :=
  (F.counitLink _).rel_preimage _ _

instance : F.inverse.Monoidal where
  tens := F.inverseTens
  unit := F.inverseUnit
  naturality f g :=
    (((F.rel_inverseTens _ _).comp (F.rel_inverse (f ⊗ₕ g))).eq_iff
      (((F.rel_inverse f).tens (F.rel_inverse g)).comp (F.rel_inverseTens _ _))).mp (by simp)
  assoc x y z :=
    let k := F.counitLink x
    let l := F.counitLink y
    let m := F.counitLink z
    have h := (k.rel_id.tens (F.rel_inverseTens y z)).comp
      ((F.rel_inverseTens _ _).comp (F.rel_inverse (x.assoc y z).hom))
    have g := (rel_assoc k l m).hom.comp
      (((F.rel_inverseTens x y).tens m.rel_id).comp (F.rel_inverseTens _ _))
    (h.eq_iff g).mp (by simp)
  braid x y :=
    have h := (F.rel_inverseTens _ _).comp (F.rel_inverse (x.braid y).hom)
    have g := (rel_braid _ _).hom.comp (F.rel_inverseTens x y)
    (h.eq_iff g).mp (by simp)
  unitLeft x :=
    let k := F.counitLink x
    have g := (rel_unitLeft k).hom.comp
      ((F.rel_inverseUnit.tens k.rel_id).comp (F.rel_inverseTens _ _))
    ((F.rel_inverse x.unitLeft.hom).eq_iff g).mp (by simp)
  unitRight x :=
    let k := F.counitLink x
    have g := (rel_unitRight k).hom.comp
      ((k.rel_id.tens F.rel_inverseUnit).comp (F.rel_inverseTens _ _))
    ((F.rel_inverse x.unitRight.hom).eq_iff g).mp (by simp)

theorem counitInv_monoidal : F.counitInv.IsMonoidal where
  tens x y := ⟨(F.rel_inverseTens x y).comm⟩
  unit := ⟨F.rel_inverseUnit.comm⟩

variable {F} in
theorem Link.invert_tens (l : F.Link X x) (m : F.Link Y y) :
    (l.tens m).invert = l.invert.tens m.invert := by
  apply (l.tens m).injective_comp
  dsimp only
  rw [comp_invert,tens_comp,comp_invert,comp_invert,← tens_pull _ _ F.counitInv_monoidal,
    tens_id]

theorem invert_unit : F.unitLink.invert = F.inverse.unitLink := by
  apply F.unitLink.injective_comp
  dsimp only
  rw [comp_invert,← unit_id,unit_pull F.counitInv_monoidal,unit_comp]

theorem unitInv_monoidal : F.unitInv.IsMonoidal where
  tens X Y := by
    have p {X x} (l : F.Link X x) : (l.invert.comp l).pull F.unitInv = Link.id X := by
      rw [invert_comp,symm_pull]
    let l := F.root X
    let m := F.root Y
    rw [← tens_pull_iff (l.invert.comp l) (m.invert.comp m)]
    rw [p,p,← tens_comp,← invert_tens,p,tens_id]
  unit := by
    rw [← unit_pull_iff,← unit_comp,← invert_unit,invert_comp,symm_pull,unit_id]

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

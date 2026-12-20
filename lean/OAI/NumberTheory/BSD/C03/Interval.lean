module

public import OAI.NumberTheory.BSD.C03.Strict
public import OAI.NumberTheory.BSD.Cat.LinkCut
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval

/-!
# Bundle intervals
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC} {B D E : A.Bundle}

section interval
variable (B) (X Y : B.Cut) (hX : B.Good X) (hY : B.Good Y)

/-- Bundle interval: quotient of (the saturation of) Y
by (the saturation of) Y ⊓ X. The map to the quotient by X
is injective, and if X ≤ Y it is strict. -/
@[implicit_reducible] def interval (X Y : B.Cut) (hX : B.Good X) (hY : B.Good Y) :
    A.Bundle :=
  (B.quot X hX).rawSub ((B.sat X).proj.map (B.sat Y)) (X.proj.map Y)
    ((B.proj X hX).comm.map hY.generic_sat)

def intervalIncl : (B.interval X Y hX hY) ⟶ᵦ B.quot X hX :=
  (B.quot X hX).rawIncl _ _ _

def cls : B.sub Y hY ⟶ᵦ B.interval X Y hX hY where
  obj := (B.sat X).cls (B.sat Y)
  fiber := X.cls Y
  comm := B.link.rel_cls hX.generic_sat hY.generic_sat

@[acproj] theorem interval_obj :
    (B.interval X Y hX hY).obj = (B.sat X).interval (B.sat Y) := rfl
@[acproj] theorem interval_fiber :
    (B.interval X Y hX hY).fiber = X.interval Y := rfl
@[acproj] theorem interval_link :
    (B.interval X Y hX hY).link = B.link.interval hX.generic_sat hY.generic_sat := rfl

@[simp] theorem intervalIncl_obj :
    (B.intervalIncl X Y hX hY).obj = ((B.sat X).proj.map (B.sat Y)).incl := rfl
@[simp] theorem intervalIncl_fiber :
    (B.intervalIncl X Y hX hY).fiber = (X.proj.map Y).incl := rfl

@[simp] theorem cls_obj : (B.cls X Y hX hY).obj = (B.sat X).cls (B.sat Y) := rfl
@[simp] theorem cls_fiber : (B.cls X Y hX hY).fiber = X.cls Y := rfl

@[simp] theorem intervalIncl_cls :
    B.intervalIncl X Y hX hY ∘ᵦ B.cls X Y hX hY = B.proj X hX ∘ᵦ B.incl Y hY := rfl

theorem intervalIncl_injective : Injective (B.intervalIncl X Y hX hY).obj :=
  ((B.sat X).proj.map (B.sat Y)).incl_injective

theorem cls_surjective : Surjective (B.cls X Y hX hY).obj :=
  (B.sat X).cls_surjective _

@[simp] theorem isStrict_cls : (B.cls X Y hX hY).IsStrict :=
  (B.cls X Y hX hY).isStrict_of_surjective (B.cls_surjective X Y hX hY)

@[simp] theorem rank_interval : (B.interval X Y hX hY).rank = gap Y X :=
  X.vol_interval Y

theorem mass_interval :
    (B.interval X Y hX hY).mass = B.price Y - B.price (Y ⊓ X) := by
  rw [price_def, price_def, B.sat_inf hY hX]
  exact A.degree_interval _ _

variable {X Y}

theorem mass_interval_of_le (h : X ≤ Y) :
    (B.interval X Y hX hY).mass = B.price Y - B.price X := by
  rw [mass_interval, inf_eq_right.mpr h]

theorem isStrict_intervalIncl (h : X ≤ Y) : (B.intervalIncl X Y hX hY).IsStrict := by
  rw [Hom.IsStrict, intervalIncl_obj, Obj.Cut.range_incl, ← B.sat_proj_map hX h]
  exact (B.quot X hX).free_quot_sat _

private theorem rawSub_eq (U : B.obj.Cut) (e : B.generic U = X)
    (h : B.sat X = U) :
    B.rawSub U X e = B.sub X hX := by subst U; rfl

theorem interval_eq (h : X ≤ Y) :
    B.interval X Y hX hY =
      (B.quot X hX).sub (X.proj.map Y) (hY.map (B.proj X hX)) :=
  rawSub_eq _ _ _ _ (B.sat_proj_map hX h)

variable (X Y)

theorem generic_pre (U : ((B.sat X).interval (B.sat Y)).Cut) :
    B.generic ((B.sat X).pre (B.sat Y) U) =
      X.pre Y ((B.interval X Y hX hY).generic U) := by
  rw [Obj.Cut.pre, Obj.Cut.pre, ← incl_obj B Y hY, ← cls_obj B X Y hX hY,
      Hom.generic_map, Hom.generic_comap, incl_fiber, cls_fiber]

theorem generic_part (U : B.obj.Cut) :
    (B.interval X Y hX hY).generic ((B.sat X).part (B.sat Y) U) =
      X.part Y (B.generic U) := by
  rw [Obj.Cut.part, Obj.Cut.part, ← incl_obj B Y hY, ← cls_obj B X Y hX hY,
      Hom.generic_map, Hom.generic_comap, incl_fiber, cls_fiber]

variable {X Y}

theorem good_pre (Z : (X.interval Y).Cut) :
    B.Good (X.pre Y Z) ↔ (B.interval X Y hX hY).Good Z := by
  rw [Obj.Cut.pre, B.good_incl_map hY]
  exact (B.cls X Y hX hY).good_comap_iff (X.cls_surjective Y)

theorem good_part {Z : B.Cut} (h : B.Good Z) :
    (B.interval X Y hX hY).Good (X.part Y Z) := by
  rw [← good_pre, Obj.Cut.pre_part]
  exact (hY.inf hX).sup (hY.inf h)

theorem sat_pre {Z : (X.interval Y).Cut} (hZ : (B.interval X Y hX hY).Good Z) :
    B.sat (X.pre Y Z) =
      (B.sat X).pre (B.sat Y) ((B.interval X Y hX hY).sat Z) := by
  rw [Obj.Cut.pre, Obj.Cut.pre, B.sat_incl_map hY, ← cls_fiber B X Y hX hY,
      Hom.sat_comap _ hZ, cls_obj]

theorem sat_interval (Z : (X.interval Y).Cut) :
    (B.interval X Y hX hY).sat Z = (B.sat X).part (B.sat Y) (B.sat (X.pre Y Z)) := by
  by_cases hZ : (B.interval X Y hX hY).Good Z
  · rw [B.sat_pre hX hY hZ, Obj.Cut.part_pre]
  · rw [sat_of_not_good _ hZ,
        B.sat_of_not_good ((B.good_pre hX hY Z).not.mpr hZ)]
    simp [Obj.Cut.part]

private theorem incl_map_ker_cls :
    Y.incl.map (X.cls Y).ker = Y ⊓ X := by
  simpa [Obj.Cut.pre] using X.pre_bot Y

theorem price_pre {Z : (X.interval Y).Cut} (hZ : (B.interval X Y hX hY).Good Z) :
    B.price (X.pre Y Z) = B.price (Y ⊓ X) + (B.interval X Y hX hY).price Z := by
  rw [Obj.Cut.pre, B.price_incl_map hY, ← cls_fiber B X Y hX hY,
      Hom.price_comap _ (B.cls_surjective X Y hX hY) hZ, ← price_incl_map,
      cls_fiber, incl_map_ker_cls]

theorem deg_pre (Z : (X.interval Y).Cut) :
    B.deg (X.pre Y Z) = B.deg (Y ⊓ X) + (B.interval X Y hX hY).deg Z := by
  rw [Obj.Cut.pre, B.deg_incl_map hY, ← cls_fiber B X Y hX hY,
      Hom.deg_comap _ (B.cls_surjective X Y hX hY), ← deg_incl_map,
      cls_fiber, incl_map_ker_cls]

theorem price_pre_of_le (h : X ≤ Y) {Z : (X.interval Y).Cut}
    (hZ : (B.interval X Y hX hY).Good Z) :
    B.price (X.pre Y Z) = B.price X + (B.interval X Y hX hY).price Z := by
  rw [B.price_pre hX hY hZ, inf_eq_right.mpr h]

theorem deg_pre_of_le (h : X ≤ Y) (Z : (X.interval Y).Cut) :
    B.deg (X.pre Y Z) = B.deg X + (B.interval X Y hX hY).deg Z := by
  rw [B.deg_pre hX hY, inf_eq_right.mpr h]

theorem price_part {Z : B.Cut} (hZ : B.Good Z) :
    (B.interval X Y hX hY).price (X.part Y Z) =
      B.price (Y ⊓ X ⊔ (Y ⊓ Z)) - B.price (Y ⊓ X) := by
  rw [← Obj.Cut.pre_part, B.price_pre hX hY (B.good_part hX hY hZ),
      add_sub_cancel_left]

end interval

/-! ## Maps of subbundles and intervals -/

namespace Hom

variable (f : B ⟶ᵦ D)

section sub
variable {X : B.Cut} {Y : D.Cut} (hX : B.Good X) (hY : D.Good Y)

include hY in
theorem range_le_sat_iff :
    f.obj.range ≤ D.sat Y ↔ f.fiber.range ≤ Y := by
  rw [D.le_sat_iff hY, f.generic_range]

include hX in
theorem sat_le_ker_iff :
    B.sat X ≤ f.obj.ker ↔ X ≤ f.fiber.ker := by
  rw [← f.sat_ker, B.sat_le_sat hX f.good_ker]

def restrict (h : f.fiber.range ≤ Y) : B ⟶ᵦ D.sub Y hY where
  obj := f.obj.restrict _ ((f.range_le_sat_iff hY).mpr h)
  fiber := f.fiber.restrict Y h
  comm := f.comm.restrict hY.generic_sat _

def descend (h : X ≤ f.fiber.ker) : B.quot X hX ⟶ᵦ D where
  obj := f.obj.descend _ ((f.sat_le_ker_iff hX).mpr h)
  fiber := f.fiber.descend X h
  comm := f.comm.descend hX.generic_sat _

def subMap (h : f.fiber.map X ≤ Y) : B.sub X hX ⟶ᵦ D.sub Y hY where
  obj := f.obj.subMap _ _ ((f.map_le_sat_iff hX hY).mpr h)
  fiber := f.fiber.subMap X Y h
  comm := f.comm.subMap hX.generic_sat hY.generic_sat _

def quotMap (h : f.fiber.map X ≤ Y) : B.quot X hX ⟶ᵦ D.quot Y hY where
  obj := f.obj.quotMap _ _ ((f.map_le_sat_iff hX hY).mpr h)
  fiber := f.fiber.quotMap X Y h
  comm := f.comm.quotMap hX.generic_sat hY.generic_sat _

@[simp] theorem restrict_obj (h : f.fiber.range ≤ Y) :
    (f.restrict hY h).obj = f.obj.restrict _ ((f.range_le_sat_iff hY).mpr h) := rfl

@[simp] theorem restrict_fiber (h : f.fiber.range ≤ Y) :
    (f.restrict hY h).fiber = f.fiber.restrict Y h := rfl

@[simp] theorem descend_obj (h : X ≤ f.fiber.ker) :
    (f.descend hX h).obj = f.obj.descend _ ((f.sat_le_ker_iff hX).mpr h) := rfl

@[simp] theorem descend_fiber (h : X ≤ f.fiber.ker) :
    (f.descend hX h).fiber = f.fiber.descend X h := rfl

@[simp] theorem subMap_obj (h : f.fiber.map X ≤ Y) :
    (f.subMap hX hY h).obj = f.obj.subMap _ _ ((f.map_le_sat_iff hX hY).mpr h) := rfl

@[simp] theorem subMap_fiber (h : f.fiber.map X ≤ Y) :
    (f.subMap hX hY h).fiber = f.fiber.subMap X Y h := rfl

@[simp] theorem quotMap_obj (h : f.fiber.map X ≤ Y) :
    (f.quotMap hX hY h).obj = f.obj.quotMap _ _ ((f.map_le_sat_iff hX hY).mpr h) := rfl

@[simp] theorem quotMap_fiber (h : f.fiber.map X ≤ Y) :
    (f.quotMap hX hY h).fiber = f.fiber.quotMap X Y h := rfl

@[simp] theorem incl_restrict (h : f.fiber.range ≤ Y) :
    D.incl Y hY ∘ᵦ f.restrict hY h = f := Hom.ext (by ext; rfl)

@[simp] theorem descend_proj (h : X ≤ f.fiber.ker) :
    f.descend hX h ∘ᵦ B.proj X hX = f := Hom.ext (by ext; rfl)

@[simp] theorem incl_subMap (h : f.fiber.map X ≤ Y) :
    D.incl Y hY ∘ᵦ f.subMap hX hY h = f ∘ᵦ B.incl X hX := rfl

@[simp] theorem quotMap_proj (h : f.fiber.map X ≤ Y) :
    f.quotMap hX hY h ∘ᵦ B.proj X hX = D.proj Y hY ∘ᵦ f := rfl

@[simp] theorem isStrict_restrict (h : f.fiber.range ≤ Y) :
    (f.restrict hY h).IsStrict ↔ f.IsStrict := by
  conv => rhs; rw [← f.incl_restrict hY h]
  exact ⟨fun h => (D.isStrict_incl hY).comp_mono h (D.sat Y).incl_injective,
         fun h => h.of_comp_mono (D.sat Y).incl_injective⟩

@[simp] theorem isStrict_descend (h : X ≤ f.fiber.ker) :
    (f.descend hX h).IsStrict ↔ f.IsStrict := by
  rw [← (B.proj X hX).isStrict_comp_of_surjective (B.sat X).proj_surjective, descend_proj]

include hY in
theorem range_eq_sat_iff :
    f.obj.range = D.sat Y ↔ f.IsStrict ∧ f.fiber.range = Y := by
  refine ⟨fun h => ⟨?_,?_⟩, fun ⟨hs,e⟩ => by rw [← e, hs.sat_range]⟩
  · rw [IsStrict, h]
    exact D.free_quot_sat _
  · rw [← f.generic_range, h, hY.generic_sat]

include hX in
theorem ker_eq_sat_iff :
    f.obj.ker = B.sat X ↔ f.fiber.ker = X := by
  rw [← f.sat_ker, B.sat_inj f.good_ker hX]

section
variable (hi : Injective f.obj) (hs : f.IsStrict) (e : f.fiber.range = Y)

def subIso (hi : Injective f.obj) (hs : f.IsStrict) (e : f.fiber.range = Y) :
    B ≅ᵦ D.sub Y hY where
  obj := f.obj.subIso hi ((f.range_eq_sat_iff hY).mpr ⟨hs,e⟩)
  fiber := f.fiber.subIso (f.injective_iff.mpr hi) e
  comm := f.comm.subIso hY.generic_sat hi _

@[simp] theorem subIso_obj :
    (f.subIso hY hi hs e).obj = f.obj.subIso hi ((f.range_eq_sat_iff hY).mpr ⟨hs,e⟩) := rfl

@[simp] theorem subIso_fiber :
    (f.subIso hY hi hs e).fiber = f.fiber.subIso (f.injective_iff.mpr hi) e := rfl

theorem subIso_hom :
    (f.subIso hY hi hs e).hom = f.restrict hY e.le := rfl

end

section
variable (hp : Surjective f.obj) (e : f.fiber.ker = X)

def quotIso (hp : Surjective f.obj) (e : f.fiber.ker = X) :
    B.quot X hX ≅ᵦ D where
  obj := f.obj.quotIso hp ((f.ker_eq_sat_iff hX).mpr e)
  fiber := f.fiber.quotIso (f.surjective_fiber hp) e
  comm := f.comm.quotIso hX.generic_sat hp _

@[simp] theorem quotIso_obj :
    (f.quotIso hX hp e).obj = f.obj.quotIso hp ((f.ker_eq_sat_iff hX).mpr e) := rfl

@[simp] theorem quotIso_fiber :
    (f.quotIso hX hp e).fiber = f.fiber.quotIso (f.surjective_fiber hp) e := rfl

theorem quotIso_hom :
    (f.quotIso hX hp e).hom = f.descend hX e.ge := rfl

end

end sub

section interval
variable {X Y : B.Cut} {U V : D.Cut}
    (hX : B.Good X) (hY : B.Good Y) (hU : D.Good U) (hV : D.Good V)
    (hd : f.fiber.map X ≤ U) (hn : f.fiber.map Y ≤ V)

def intervalMap (hd : f.fiber.map X ≤ U) (hn : f.fiber.map Y ≤ V) :
    B.interval X Y hX hY ⟶ᵦ D.interval U V hU hV where
  obj := f.obj.intervalMap _ _ _ _
    ((f.map_le_sat_iff hX hU).mpr hd) ((f.map_le_sat_iff hY hV).mpr hn)
  fiber := f.fiber.intervalMap X Y U V hd hn
  comm := f.comm.intervalMap hX.generic_sat hY.generic_sat hU.generic_sat hV.generic_sat _ _

@[simp] theorem intervalMap_obj :
    (f.intervalMap hX hY hU hV hd hn).obj = f.obj.intervalMap _ _ _ _
      ((f.map_le_sat_iff hX hU).mpr hd) ((f.map_le_sat_iff hY hV).mpr hn) := rfl

@[simp] theorem intervalMap_fiber :
    (f.intervalMap hX hY hU hV hd hn).fiber = f.fiber.intervalMap X Y U V hd hn := rfl

@[simp] theorem intervalIncl_intervalMap :
    D.intervalIncl U V hU hV ∘ᵦ f.intervalMap hX hY hU hV hd hn =
      f.quotMap hX hU hd ∘ᵦ B.intervalIncl X Y hX hY := rfl

@[simp] theorem intervalMap_cls :
    f.intervalMap hX hY hU hV hd hn ∘ᵦ B.cls X Y hX hY =
      D.cls U V hU hV ∘ᵦ f.subMap hY hV hn := rfl

end interval

/-! ## Cancellation -/

theorem cancel_left (hi : Injective f.obj) {g g' : E ⟶ᵦ B} :
    f ∘ᵦ g = f ∘ᵦ g' ↔ g = g' :=
  ⟨fun h => Hom.ext (Obj.Hom.ext fun x => hi (congrArg (fun i => i.obj x) h)), congrArg _⟩

theorem cancel_right_fiber (hp : Surjective f.fiber) {g g' : D ⟶ᵦ E} :
    g ∘ᵦ f = g' ∘ᵦ f ↔ g = g' := by
  constructor
  · intro h
    apply Hom.ext_fiber
    ext y
    obtain ⟨x,rfl⟩ := hp y
    exact congrArg (fun i => i.fiber x) h
  · rintro rfl
    rfl

theorem cancel_right (hp : Surjective f.obj) {g g' : D ⟶ᵦ E} :
    g ∘ᵦ f = g' ∘ᵦ f ↔ g = g' :=
  f.cancel_right_fiber (f.surjective_fiber hp)

theorem exists_desc (hp : Surjective f.obj) (g : B ⟶ᵦ E) (h : f.fiber.ker ≤ g.fiber.ker) :
    ∃ t, t ∘ᵦ f = g := by
  let e := f.quotIso f.good_ker hp rfl
  have he : e.hom ∘ᵦ B.proj _ f.good_ker = f := f.descend_proj _ le_rfl
  have he' : e.symm.hom ∘ᵦ f = B.proj _ f.good_ker :=
    (congrArg (e.symm.hom ∘ᵦ ·) he.symm).trans (e.symm_hom_hom_assoc _)
  exact ⟨g.descend f.good_ker h ∘ᵦ e.symm.hom, by rw [comp_assoc, he', descend_proj]⟩

theorem exists_factor (hi : Injective f.obj) (hs : f.IsStrict)
    (g : E ⟶ᵦ D) (h : g.fiber.range ≤ f.fiber.range) :
    ∃ t, f ∘ᵦ t = g := by
  let e := f.subIso f.good_range hi hs rfl
  have he : D.incl _ f.good_range ∘ᵦ e.hom = f := f.incl_restrict _ le_rfl
  have he' : f ∘ᵦ e.symm.hom = D.incl _ f.good_range := by
    simpa only [comp_assoc, Iso.hom_symm_hom, comp_id] using
      congrArg (· ∘ᵦ e.symm.hom) he.symm
  exact ⟨e.symm.hom ∘ᵦ g.restrict f.good_range h,
         by rw [← comp_assoc, he', incl_restrict]⟩

/-! ## Image bundles -/

/-- Image bundle (raw, not saturated). -/
@[implicit_reducible] def image : A.Bundle :=
  D.rawSub f.obj.range f.fiber.range f.generic_range

def toRange : B ⟶ᵦ f.image :=
  ⟨f.obj.toRange, f.fiber.toRange, f.comm.toRange⟩

def imageIncl : f.image ⟶ᵦ D :=
  D.rawIncl f.obj.range f.fiber.range _

@[acproj] theorem image_obj : f.image.obj = f.obj.range.sub := rfl
@[acproj] theorem image_fiber : f.image.fiber = f.fiber.range.sub := rfl
@[acproj] theorem image_link : f.image.link = D.link.sub f.comm.range := rfl

@[simp] theorem toRange_obj : f.toRange.obj = f.obj.toRange := rfl
@[simp] theorem toRange_fiber : f.toRange.fiber = f.fiber.toRange := rfl
@[simp] theorem imageIncl_obj : f.imageIncl.obj = f.obj.range.incl := rfl
@[simp] theorem imageIncl_fiber : f.imageIncl.fiber = f.fiber.range.incl := rfl

@[simp] theorem imageIncl_toRange : f.imageIncl ∘ᵦ f.toRange = f :=
  Hom.ext (by ext; rfl)

theorem toRange_surjective : Surjective f.toRange.obj :=
  f.obj.toRange_surjective

theorem imageIncl_injective : Injective f.imageIncl.obj :=
  f.obj.range.incl_injective

@[simp] theorem isStrict_toRange : f.toRange.IsStrict :=
  f.toRange.isStrict_of_surjective f.toRange_surjective

@[simp] theorem isStrict_imageIncl : f.imageIncl.IsStrict ↔ f.IsStrict := by
  rw [IsStrict, imageIncl_obj, Obj.Cut.range_incl]
  rfl

def isoRange : B.quot f.fiber.ker f.good_ker ≅ᵦ f.image :=
  f.toRange.quotIso f.good_ker f.toRange_surjective f.fiber.ker_toRange

@[simp] theorem isoRange_fiber : f.isoRange.fiber = f.fiber.isoRange := rfl

@[simp] theorem isoRange_proj :
    f.isoRange.hom ∘ᵦ B.proj _ f.good_ker = f.toRange :=
  f.toRange.descend_proj _ _

theorem mass_image :
    f.image.mass = B.mass - B.price f.fiber.ker := by
  rw [← f.isoRange.mass_eq, mass_quot]

theorem image_eq (h : f.IsStrict) :
    f.image = D.sub f.fiber.range f.good_range :=
  rawSub_eq _ _ _ _ h.sat_range

/-- Remove kernel then take saturated image; this comparison
is an iso on generic fibers and is an iso iff the arrow is strict. -/
def contrast :
    (B.quot f.fiber.ker f.good_ker) ⟶ᵦ D.sub f.fiber.range f.good_range :=
  (f.imageIncl.restrict f.good_range (by simp)) ∘ᵦ f.isoRange.hom

theorem contrast_fiber :
    f.contrast.fiber = f.fiber.isoRange.hom := by ext; rfl

@[simp] theorem isStrict_contrast : f.contrast.IsStrict ↔ f.IsStrict := by
  simp [contrast]

@[simp] theorem contrast_bijective :
    Bijective f.contrast.obj ↔ f.IsStrict := by
  rw [bijective_iff, contrast_fiber, and_iff_left f.fiber.isoRange.bijective,
      isStrict_contrast]

theorem incl_contrast_proj :
    D.incl _ f.good_range ∘ᵦ f.contrast ∘ᵦ B.proj _ f.good_ker = f := by
  rw [contrast, comp_assoc, isoRange_proj, ← comp_assoc, incl_restrict, imageIncl_toRange]

end Hom

section

variable (B) {X Y : B.Cut} (hX : B.Good X) (hY : B.Good Y) (h : X ≤ Y)

def inclusion (h : X ≤ Y) : B.sub X hX ⟶ᵦ B.sub Y hY :=
  B.id.subMap hX hY (by simpa using h)

def projection (h : X ≤ Y) : B.quot X hX ⟶ᵦ B.quot Y hY :=
  B.id.quotMap hX hY (by simpa using h)

@[simp] theorem inclusion_obj :
    (B.inclusion hX hY h).obj =
      B.obj.id.subMap (B.sat X) (B.sat Y) (by simpa using B.sat_mono hY h) := rfl
@[simp] theorem inclusion_fiber :
    (B.inclusion hX hY h).fiber = B.fiber.id.subMap X Y (by simpa using h) := rfl

@[simp] theorem projection_obj :
    (B.projection hX hY h).obj =
      B.obj.id.quotMap (B.sat X) (B.sat Y) (by simpa using B.sat_mono hY h) := rfl
@[simp] theorem projection_fiber :
    (B.projection hX hY h).fiber = B.fiber.id.quotMap X Y (by simpa using h) := rfl

@[simp] theorem incl_inclusion : B.incl Y hY ∘ᵦ B.inclusion hX hY h = B.incl X hX := rfl

@[simp] theorem projection_proj : B.projection hX hY h ∘ᵦ B.proj X hX = B.proj Y hY := rfl

theorem inclusion_injective : Injective (B.inclusion hX hY h).obj :=
  fun _ _ e => (B.sat X).incl_injective (congrArg (B.sat Y).incl e)

theorem projection_surjective : Surjective (B.projection hX hY h).obj := by
  intro y
  obtain ⟨x, hx⟩ := (B.sat Y).proj_surjective y
  exact ⟨(B.sat X).proj x,hx⟩

theorem inclusion_short :
    (B.inclusion hX hY h).obj.Short (B.cls X Y hX hY).obj := by
  refine ⟨B.inclusion_injective hX hY h, ?_, B.cls_surjective X Y hX hY⟩
  rw [Obj.Hom.exact_iff, cls_obj]
  intro y
  rw [Obj.Cut.cls_eq_zero]
  exact ⟨by rintro ⟨x,rfl⟩; exact x.2, fun hy => ⟨⟨_,hy⟩,rfl⟩⟩

theorem projection_short :
    (B.intervalIncl X Y hX hY).obj.Short (B.projection hX hY h).obj := by
  refine ⟨B.intervalIncl_injective X Y hX hY, ?_, B.projection_surjective hX hY h⟩
  rw [Obj.Hom.Exact, intervalIncl_obj, Obj.Cut.range_incl]
  have e : (B.sat X).proj.comap (B.projection hX hY h).obj.ker = B.sat Y := by
    ext x
    exact (B.sat Y).proj_eq_zero x
  exact (congrArg (B.sat X).proj.map e.symm).trans
    (Obj.Hom.map_comap_of_surjective (B.sat X).proj_surjective _)

@[simp] theorem isStrict_inclusion : (B.inclusion hX hY h).IsStrict :=
  (B.inclusion hX hY h).isStrict_of_exact (B.inclusion_short hX hY h).exact

@[simp] theorem isStrict_projection : (B.projection hX hY h).IsStrict :=
  (B.projection hX hY h).isStrict_of_surjective (B.projection_surjective hX hY h)

def subTop : B.sub ⊤ B.good_top ≅ᵦ B :=
  (B.incl ⊤ B.good_top).toIso ⟨(B.sat _).incl_injective, by
    rw [← Obj.Hom.range_eq_top]
    simp⟩

def quotBot : B ≅ᵦ B.quot ⊥ B.good_bot :=
  (B.proj ⊥ B.good_bot).toIso ⟨by
    rw [← Obj.Hom.ker_eq_bot]
    simp, (B.sat _).proj_surjective⟩

theorem subTop_hom : B.subTop.hom = B.incl ⊤ B.good_top := rfl
theorem quotBot_hom : B.quotBot.hom = B.proj ⊥ B.good_bot := rfl

def intervalBot : B.sub Y hY ≅ᵦ B.interval ⊥ Y B.good_bot hY :=
  (B.cls ⊥ Y B.good_bot hY).toIso ⟨by
    apply (B.cls ⊥ Y B.good_bot hY).injective_iff.mp
    rw [cls_fiber, ← Obj.Hom.ker_eq_bot]
    ext y
    rw [Obj.Hom.mem_ker, Obj.Cut.cls_eq_zero,
        Obj.Cut.mem_bot, Obj.Cut.mem_bot, ← map_zero Y.incl, Y.incl_injective.eq_iff],
    B.cls_surjective _ _ _ _⟩

def intervalTop : B.interval X ⊤ hX B.good_top ≅ᵦ B.quot X hX :=
  (B.intervalIncl X ⊤ hX B.good_top).toIso
    ⟨B.intervalIncl_injective _ _ _ _, by
      rw [← Obj.Hom.range_eq_top]
      simp⟩

theorem intervalBot_hom :
    (B.intervalBot hY).hom = B.cls ⊥ Y B.good_bot hY := rfl

theorem intervalTop_hom :
    (B.intervalTop hX).hom = B.intervalIncl X ⊤ hX B.good_top := rfl

end

end Bundle
end OAI.NumberTheory.BSD.AC

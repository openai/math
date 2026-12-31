module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

/-! # Universal site of decorated rings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory Opposite Sites

variable (k : Type) [Field k]

/-- A display whose objects are affines with decorations. -/
def display : Display k where
  Obj R := Deco R.unop
  Arr {S T} X Y := ULift { f : S ⟶ T // Y.Hom X f.unop }
  id X := ⟨⟨𝟙 _, X.hom_id⟩⟩
  comp f g := ⟨⟨f.down.val ≫ g.down.val, g.down.property.comp f.down.property⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  proj f := f.down.val
  proj_id _ := rfl
  proj_comp _ _ := rfl

variable {k}
variable {X Y Z : (display k).Test}

/-- Decoration of a test of the universal display. -/
abbrev obj (X : (display k).Test) : Deco X.base.unop := X.data

/-- Decorated ring as a test. -/
abbrev test {R : CommAlgCat k} (d : Deco R) : (display k).Test := ⟨op R, d⟩

/-- Arrow given a decoration compatibility. -/
def arrow {f : Y.base.unop ⟶ X.base.unop} (h : (obj Y).Hom (obj X) f) : X ⟶ Y :=
  ⟨⟨f.op, h⟩⟩

theorem arrow_hom (f : X ⟶ Y) : (obj Y).Hom (obj X) (baseMap f).unop :=
  f.down.property

theorem arrow_ext {f g : X ⟶ Y} (h : baseMap f = baseMap g) : f = g :=
  ULift.ext _ _ (Subtype.ext h)

theorem cartesian_iff (f : X ⟶ Y) :
    Cartesian f ↔ (obj Y).push (baseMap f).unop = obj X := by
  let d := (obj Y).push (baseMap f).unop
  constructor
  · intro h
    let g : d.test ⟶ Y := arrow ((obj Y).hom_push _)
    obtain ⟨p, ⟨-, hp⟩, -⟩ := h g (𝟙 _) rfl
    exact Hom.antisymm (Hom.of_comp (arrow_hom f))
      (show (obj X).Hom d (𝟙 X.base).unop from hp ▸ arrow_hom p)
  · intro h Z g u he
    have hg := arrow_hom g
    rw [he, unop_comp] at hg
    have hu : (obj X).Hom (obj Z) u.unop := h ▸ hg.of_comp
    exact ⟨arrow hu, ⟨arrow_ext he.symm, rfl⟩, fun _ hk => arrow_ext hk.2⟩

instance : IsSite (display k) where
  hasLift Y _ f _ :=
    ⟨(obj Y).push f.unop, arrow ((obj Y).hom_push f.unop), (cartesian_iff _).mpr rfl, rfl⟩

variable {R S T : CommAlgCat k} {d : Deco R} {d' : Deco S} {d'' : Deco T}
  {f : R ⟶ S} {g : S ⟶ T}

/-- Decoration-preserving arrow as an arrow of tests. -/
def Hom.arrow (h : d.Hom d' f) : d'.test ⟶ d.test := Deco.arrow h

theorem Hom.arrow_baseMap (h : d.Hom d' f) : baseMap h.arrow = f.op := rfl

theorem Hom.arrow_comp (hf : d.Hom d' f) (hg : d'.Hom d'' g) :
    (hf.comp hg).arrow = hg.arrow ≫ hf.arrow := rfl

theorem arrow_id (d : Deco R) : d.hom_id.arrow = 𝟙 _ := rfl

theorem cartesian_push (d : Deco R) (f : R ⟶ S) :
    Cartesian (d.hom_push f).arrow := (cartesian_iff _).mpr rfl

/-- Decorations on a display, preserved by all arrows. -/
structure Family (D : Display k) where
  dec : ∀ X : D.Test, Deco X.base.unop
  hom {X Y : D.Test} (f : X ⟶ Y) : (dec Y).Hom (dec X) (baseMap f).unop

variable {D E : Display k}

/-- Exactness of decorations on all arrows. -/
def Family.Exact (F : Family D) : Prop :=
  ∀ {X Y} (f : X ⟶ Y), (F.dec Y).push (baseMap f).unop = F.dec X

/-- The associated map of displays. -/
def Family.displayMap (F : Family D) : DisplayMap D (display k) where
  data := F.dec
  map' f := (F.hom f).arrow
  map_id' X := arrow_ext (baseMap_id X)
  map_comp' f g := arrow_ext (baseMap_comp f g)
  base_map' _ := rfl

theorem Family.Exact.isSiteMap {F : Family D} (h : F.Exact) : IsSiteMap F.displayMap where
  cartesian _ _ := (cartesian_iff _).mpr (h _)

/-- A simultaneous decoration compatibility on tests over a map of displays. -/
def Family.Mapping (F : Family E) (G : Family D) (p : DisplayMap D E) : Prop :=
  ∀ X, (F.dec (p.obj X)).Hom (G.dec X) (𝟙 _)

/-- Restrict decorations. -/
def Family.restrict (F : Family E) (p : DisplayMap D E) : Family D where
  dec X := F.dec (p.obj X)
  hom f := by
    have h := F.hom (p.map f)
    rw [p.base_map] at h
    exact h

theorem Family.mapping_restrict (F : Family E) (p : DisplayMap D E) :
    F.Mapping (F.restrict p) p := fun X => (F.dec (p.obj X)).hom_id

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

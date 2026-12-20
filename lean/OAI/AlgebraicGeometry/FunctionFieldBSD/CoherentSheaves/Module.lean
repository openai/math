module
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Push

/-!
# Module aliases

* `X.Mod`: sheaves of O_X-modules (stalks in Type)
* `M.pb f`, `M.unit f`, `M.isBC_unit f`: canonical pullback
* `N.fwd f`, `N.counit f`, `N.isPush_counit f`: canonical direct image

Notation aliases only; use the seed API e.g. RingSh.Map.pullMod.
-/

@[expose] public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

/-- Sheaves of modules with stalks in Type. -/
abbrev AlgebraicGeometry.Scheme.Mod (X : Scheme.{0}) :=
  OAI.NumberTheory.Transcendence.ModSh.{0,0,0} X.𝒪

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} (M : Y.Mod) (N : X.Mod)

abbrev pb (f : X ⟶ Y) : X.Mod := f.map𝒪.pullMod M

abbrev unit (f : X ⟶ Y) : Map f.map𝒪 M (M.pb f) := f.map𝒪.unitMod M

lemma isBC_unit (f : X ⟶ Y) : (M.unit f).IsBC := f.map𝒪.isBC_unitMod M

abbrev fwd (f : X ⟶ Y) : Y.Mod := f.map𝒪.pushMod N

abbrev counit (f : X ⟶ Y) : Map f.map𝒪 (N.fwd f) N := f.map𝒪.counitMod N

lemma isPush_counit (f : X ⟶ Y) : (N.counit f).IsPush := f.map𝒪.isPush_counitMod N

variable {M N} {M' : Y.Mod} {N' : X.Mod}

abbrev Hom.pb (u : M.Hom M') (f : X ⟶ Y) : (M.pb f).Hom (M'.pb f) :=
  f.map𝒪.pullHom u

lemma Hom.pb_unit (u : M.Hom M') (f : X ⟶ Y) (x : X) (v : M (f x)) :
    u.pb f x (M.unit f x v) = M'.unit f x (u (f x) v) :=
  f.map𝒪.pullHom_unitMod u x v

abbrev Hom.fwd (u : N.Hom N') (f : X ⟶ Y) : (N.fwd f).Hom (N'.fwd f) :=
  f.map𝒪.pushHom u

lemma Hom.counit_fwd (u : N.Hom N') (f : X ⟶ Y) (x : X) (v : N.fwd f (f x)) :
    N'.counit f x (u.fwd f (f x) v) = u x (N.counit f x v) :=
  f.map𝒪.counitMod_pushHom u x v

end OAI.NumberTheory.Transcendence.ModSh

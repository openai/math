module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

/-- Integral forms, as a property of arrows. -/
def formProp (P : Probe.{u}) : ObjectProperty (ComposableArrows P.RAb 1) :=
  fun L => IsForm L.hom

abbrev Form (P : Probe.{u}) := (formProp P).FullSubcategory

namespace Form

abbrev src (L : Form P) : P.RAb := L.obj.obj 0
abbrev tgt (L : Form P) : P.RAb := L.obj.obj 1
abbrev hom (L : Form P) : L.src ⟶ L.tgt := L.obj.hom

theorem isForm (L : Form P) : IsForm L.hom := L.property

variable {X Y : P.RAb} {L M N : Form P}

@[instance_reducible]
def of (f : X ⟶ Y) (hf : IsForm f) : Form P :=
  ⟨ComposableArrows.mk₁ f, hf⟩

@[simp] theorem of_src (f : X ⟶ Y) (hf) : (of f hf).src = X := rfl
@[simp] theorem of_tgt (f : X ⟶ Y) (hf) : (of f hf).tgt = Y := rfl
@[simp] theorem of_hom (f : X ⟶ Y) (hf) : (of f hf).hom = f := rfl

theorem of_self (L : Form P) : of L.hom L.isForm = L := by
  exact ObjectProperty.FullSubcategory.ext (ComposableArrows.mk₁_hom _)

abbrev srcMap (f : L ⟶ M) : L.src ⟶ M.src := f.hom.app 0
abbrev tgtMap (f : L ⟶ M) : L.tgt ⟶ M.tgt := f.hom.app 1

@[reassoc] theorem comm (f : L ⟶ M) :
    L.hom ≫ tgtMap f = srcMap f ≫ M.hom :=
  f.hom.naturality _

theorem hom_ext {f g : L ⟶ M} (hs : srcMap f = srcMap g) (ht : tgtMap f = tgtMap g) : f = g :=
  ObjectProperty.hom_ext _ (ComposableArrows.hom_ext₁ hs ht)

def homMk (a : L.src ⟶ M.src) (b : L.tgt ⟶ M.tgt)
    (h : L.hom ≫ b = a ≫ M.hom) : L ⟶ M :=
  ObjectProperty.homMk (ComposableArrows.homMk₁ a b h)

def isoMk (a : L.src ≅ M.src) (b : L.tgt ≅ M.tgt)
    (h : L.hom ≫ b.hom = a.hom ≫ M.hom) : L ≅ M :=
  ObjectProperty.isoMk _ (ComposableArrows.isoMk₁ a b h)

theorem isIso_iff (f : L ⟶ M) : IsIso f ↔ IsIso (srcMap f) ∧ IsIso (tgtMap f) := by
  rw [← isIso_iff_of_reflects_iso f (formProp P).ι]
  exact ComposableArrows.isIso_iff₁ _

@[instance_reducible]
def srcFunctor (P : Probe.{u}) : Form P ⥤ P.RAb :=
  (formProp P).ι ⋙ (evaluation _ _).obj 0

@[instance_reducible]
def tgtFunctor (P : Probe.{u}) : Form P ⥤ P.RAb :=
  (formProp P).ι ⋙ (evaluation _ _).obj 1

instance : (srcFunctor P).Additive where
  map_add := rfl

@[simp] theorem srcFunctor_obj : (srcFunctor P).obj L = L.src := rfl
@[simp] theorem srcFunctor_map (f : L ⟶ M) : (srcFunctor P).map f = srcMap f := rfl

@[simp] theorem srcMap_homMk (a : L.src ⟶ M.src) (b : L.tgt ⟶ M.tgt) (h) :
    srcMap (homMk a b h) = a := rfl

@[simp] theorem srcMap_isoMk_hom (a : L.src ≅ M.src) (b : L.tgt ≅ M.tgt) (h) :
    srcMap (isoMk a b h).hom = a.hom := rfl

@[simp] theorem srcMap_isoMk_inv (a : L.src ≅ M.src) (b : L.tgt ≅ M.tgt) (h) :
    srcMap (isoMk a b h).inv = a.inv := rfl

@[simp] theorem srcMap_id : srcMap (𝟙 L) = 𝟙 L.src := rfl
@[simp] theorem srcMap_comp (f : L ⟶ M) (g : M ⟶ N) :
    srcMap (f ≫ g) = srcMap f ≫ srcMap g := rfl
@[simp] theorem srcMap_zero : srcMap (0 : L ⟶ M) = 0 := rfl
@[simp] theorem srcMap_add (f g : L ⟶ M) : srcMap (f + g) = srcMap f + srcMap g := rfl
@[simp] theorem srcMap_neg (f : L ⟶ M) : srcMap (-f) = -srcMap f := rfl
@[simp] theorem srcMap_sub (f g : L ⟶ M) : srcMap (f - g) = srcMap f - srcMap g := rfl

@[simp] theorem srcMap_nsmul (f : L ⟶ M) (n : ℕ) :
    srcMap (n • f) = n • srcMap f := (srcFunctor P).map_nsmul ..
@[simp] theorem srcMap_zsmul (f : L ⟶ M) (n : ℤ) :
    srcMap (n • f) = n • srcMap f := (srcFunctor P).map_zsmul ..
@[simp] theorem srcMap_sum {ι : Type*} (s : Finset ι) (f : ι → (L ⟶ M)) :
    srcMap (∑ i ∈ s, f i) = ∑ i ∈ s, srcMap (f i) :=
  (srcFunctor P).map_sum f s

instance (f : L ⟶ M) [IsIso f] : IsIso (srcMap f) :=
  inferInstanceAs (IsIso ((srcFunctor P).map f))

@[simp] theorem srcMap_inv (f : L ⟶ M) [IsIso f] : srcMap (inv f) = inv (srcMap f) :=
  (srcFunctor P).map_inv f

def srcIso (e : L ≅ M) : L.src ≅ M.src := (srcFunctor P).mapIso e

@[simp] theorem srcIso_hom (e : L ≅ M) : (srcIso e).hom = srcMap e.hom := rfl
@[simp] theorem srcIso_inv (e : L ≅ M) : (srcIso e).inv = srcMap e.inv := rfl

instance : (tgtFunctor P).Additive where
  map_add := rfl

@[simp] theorem tgtFunctor_obj : (tgtFunctor P).obj L = L.tgt := rfl
@[simp] theorem tgtFunctor_map (f : L ⟶ M) : (tgtFunctor P).map f = tgtMap f := rfl

@[simp] theorem tgtMap_homMk (a : L.src ⟶ M.src) (b : L.tgt ⟶ M.tgt) (h) :
    tgtMap (homMk a b h) = b := rfl

@[simp] theorem tgtMap_isoMk_hom (a : L.src ≅ M.src) (b : L.tgt ≅ M.tgt) (h) :
    tgtMap (isoMk a b h).hom = b.hom := rfl

@[simp] theorem tgtMap_isoMk_inv (a : L.src ≅ M.src) (b : L.tgt ≅ M.tgt) (h) :
    tgtMap (isoMk a b h).inv = b.inv := rfl

@[simp] theorem tgtMap_id : tgtMap (𝟙 L) = 𝟙 L.tgt := rfl
@[simp] theorem tgtMap_comp (f : L ⟶ M) (g : M ⟶ N) :
    tgtMap (f ≫ g) = tgtMap f ≫ tgtMap g := rfl
@[simp] theorem tgtMap_zero : tgtMap (0 : L ⟶ M) = 0 := rfl
@[simp] theorem tgtMap_add (f g : L ⟶ M) : tgtMap (f + g) = tgtMap f + tgtMap g := rfl
@[simp] theorem tgtMap_neg (f : L ⟶ M) : tgtMap (-f) = -tgtMap f := rfl
@[simp] theorem tgtMap_sub (f g : L ⟶ M) : tgtMap (f - g) = tgtMap f - tgtMap g := rfl

@[simp] theorem tgtMap_nsmul (f : L ⟶ M) (n : ℕ) :
    tgtMap (n • f) = n • tgtMap f := (tgtFunctor P).map_nsmul ..
@[simp] theorem tgtMap_zsmul (f : L ⟶ M) (n : ℤ) :
    tgtMap (n • f) = n • tgtMap f := (tgtFunctor P).map_zsmul ..
@[simp] theorem tgtMap_sum {ι : Type*} (s : Finset ι) (f : ι → (L ⟶ M)) :
    tgtMap (∑ i ∈ s, f i) = ∑ i ∈ s, tgtMap (f i) :=
  (tgtFunctor P).map_sum f s

instance (f : L ⟶ M) [IsIso f] : IsIso (tgtMap f) :=
  inferInstanceAs (IsIso ((tgtFunctor P).map f))

@[simp] theorem tgtMap_inv (f : L ⟶ M) [IsIso f] : tgtMap (inv f) = inv (tgtMap f) :=
  (tgtFunctor P).map_inv f

def tgtIso (e : L ≅ M) : L.tgt ≅ M.tgt := (tgtFunctor P).mapIso e

@[simp] theorem tgtIso_hom (e : L ≅ M) : (tgtIso e).hom = tgtMap e.hom := rfl
@[simp] theorem tgtIso_inv (e : L ≅ M) : (tgtIso e).inv = tgtMap e.inv := rfl

def natTrans (P : Probe.{u}) : srcFunctor P ⟶ tgtFunctor P where
  app L := L.hom
  naturality _ _ f := (comm f).symm

@[simp] theorem natTrans_app : (natTrans P).app L = L.hom := rfl

section Lift
variable {D : Type*} [Category* D] {F G : D ⥤ P.RAb}
variable (f : F ⟶ G) (hf : ∀ X, IsForm (f.app X))

/-- A diagram of forms can be constructed from a natural transformation. -/
@[instance_reducible]
def lift : D ⥤ Form P where
  obj X := of (f.app X) (hf X)
  map a := homMk (F.map a) (G.map a) (f.naturality a).symm
  map_id _ := hom_ext (F.map_id _) (G.map_id _)
  map_comp _ _ := hom_ext (F.map_comp _ _) (G.map_comp _ _)

@[simp] theorem lift_obj (x : D) : (lift f hf).obj x = of (f.app x) (hf x) := rfl
@[simp] theorem srcMap_lift_map {x y : D} (a : x ⟶ y) :
    srcMap ((lift f hf).map a) = F.map a := rfl
@[simp] theorem tgtMap_lift_map {x y : D} (a : x ⟶ y) :
    tgtMap ((lift f hf).map a) = G.map a := rfl

@[simp] theorem lift_src : lift f hf ⋙ srcFunctor P = F := rfl
@[simp] theorem lift_tgt : lift f hf ⋙ tgtFunctor P = G := rfl

instance [Preadditive D] [F.Additive] [G.Additive] : (lift f hf).Additive where
  map_add := hom_ext (F.map_add ..) (G.map_add ..)

end Lift
end Form
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer

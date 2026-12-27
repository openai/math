module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Homomorphisms after base change

We provide an explicit Galois action (not an instance: depends on descent data).

* `u : X.HomOver Y S` abbreviates `X.bc (algebraMap R S) ⟶ Y.bc (algebraMap R S)`.
* `u.onBase` is its map on S-points. `u.mapOver i` is its extension along
  `i : S →ₐ[R] T`. These satisfy `u.mapOver_naturality`.
* `u.extendOver T` when T is itself an S-algebra. `u.gal σ` when σ is a
  Galois automorphism.
* `v.baseChange S` for an R-map v.
* `u.bcMap i h` is the ring-hom version of `u.mapOver`, taking a commuting triangle.

We give parallel APIs in `Sch` and `GS`. For groups we also bundle some operations
as additive maps; `GS.homOverGalAction` can be used as a local instance.
As usual with these functors of points, equality of the types of S-points alone
doesn't imply equality of actions: use explicit maps to avoid ambiguity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {f : R →+* S} {g : R →+* T} {k : R →+* U}

namespace Sch

/-- Morphisms after base change. -/
abbrev HomOver (X Y : Sch R) (S : Type) [CommRing S] [Algebra R S] :=
  X.bc (algebraMap R S) ⟶ Y.bc (algebraMap R S)

variable {X Y Z : Sch R}

namespace NatHom

abbrev onBase (u : X.bc f ⟶ Y.bc f) : X.pt f → Y.pt f :=
  u.app (.id _)

@[simp] lemma id_onBase (x : X.pt f) : (𝟙 _ : X.bc f ⟶ X.bc f).onBase x = x := rfl

@[simp] lemma comp_onBase (u : X.bc f ⟶ Y.bc f) (v : Y.bc f ⟶ Z.bc f) (x : X.pt f) :
    (u ≫ v).onBase x = v.onBase (u.onBase x) := rfl

@[simp] lemma bc_onBase (u : X ⟶ Y) (f : R →+* S) :
    (u.bc f).onBase = u.app f := rfl

/-- Base change along a triangle. -/
def bcMap (u : X.bc f ⟶ Y.bc f) (i : S →+* T) (h : i.comp f = g) :
    X.bc g ⟶ Y.bc g :=
  h ▸ (u.bc i : X.bc (i.comp f) ⟶ Y.bc (i.comp f))

lemma bcMap_congr (u : X.bc f ⟶ Y.bc f) {i j : S →+* T}
    {hi : i.comp f = g} {hj : j.comp f = g} (e : i = j) :
    u.bcMap i hi = u.bcMap j hj := by cases e; rfl

lemma bcMap_rfl (u : X.bc f ⟶ Y.bc f) (i : S →+* T) :
    u.bcMap (g := i.comp f) i rfl = u.bc i := rfl

lemma bcMap_rfl_onBase (u : X.bc f ⟶ Y.bc f) (i : S →+* T) :
    (u.bcMap (g := i.comp f) i rfl).onBase = u.app i := rfl

@[simp] lemma id_bcMap (i : S →+* T) (h : i.comp f = g) :
    (𝟙 _ : X.bc f ⟶ X.bc f).bcMap i h = 𝟙 _ := by subst g; rfl

@[simp] lemma comp_bcMap (u : X.bc f ⟶ Y.bc f) (v : Y.bc f ⟶ Z.bc f)
    (i : S →+* T) (h : i.comp f = g) :
    (u ≫ v).bcMap i h = u.bcMap i h ≫ v.bcMap i h := by subst g; rfl

@[simp] lemma bc_bcMap (u : X ⟶ Y) (i : S →+* T) (h : i.comp f = g) :
    (u.bc f).bcMap i h = u.bc g := by subst g; rfl

@[simp] lemma bcMap_id (u : X.bc f ⟶ Y.bc f) :
    u.bcMap (g := f) (.id S) rfl = u := rfl

lemma bcMap_bcMap (u : X.bc f ⟶ Y.bc f) (i : S →+* T) (hi : i.comp f = g)
    (j : T →+* U) (hj : j.comp g = k) :
    (u.bcMap i hi).bcMap j hj = u.bcMap (j.comp i) (ringHom_triangle hi hj) := by
  subst g k; rfl

lemma bcMap_naturality (u : X.bc f ⟶ Y.bc f) (i : S →+* T)
    (h : i.comp f = g) (x : X.pt f) :
    (u.bcMap i h).onBase (X.map i h x) = Y.map i h (u.onBase x) := by
  subst g
  exact u.naturality (f := .id S) (g := i) i rfl x

lemma bcMap_onBase (u : X.bc f ⟶ Y.bc f) (i : S →+* T)
    (h : i.comp f = g) (x : X.pt g) :
    (u.bcMap i h).onBase x = Y.transport h (u.app i (X.transport h.symm x)) := by
  subst g
  simp only [bcMap_rfl_onBase, transport_rfl]

abbrev baseChange (u : X ⟶ Y) (S : Type) [CommRing S] [Algebra R S] :
    X.HomOver Y S :=
  u.bc (algebraMap R S)

variable [Algebra R S] [Algebra R T] [Algebra R U]

@[simp] lemma id_baseChange :
    (𝟙 X : X ⟶ X).baseChange S = 𝟙 _ := rfl

@[simp] lemma comp_baseChange (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).baseChange S = u.baseChange S ≫ v.baseChange S := rfl

@[simp] lemma baseChange_onBase (u : X ⟶ Y) :
    (u.baseChange S).onBase = u.onPts S := rfl

/-- Change coefficients along an algebra homomorphism. -/
@[instance_reducible]
def mapOver (u : X.HomOver Y S) (i : S →ₐ[R] T) : X.HomOver Y T :=
  u.bcMap _ i.comp_algebraMap

@[simp] lemma id_mapOver (i : S →ₐ[R] T) :
    (𝟙 _ : X.HomOver X S).mapOver i = 𝟙 _ := id_bcMap ..

@[simp] lemma comp_mapOver (u : X.HomOver Y S) (v : Y.HomOver Z S) (i : S →ₐ[R] T) :
    (u ≫ v).mapOver i = u.mapOver i ≫ v.mapOver i :=
  comp_bcMap _ _ _ i.comp_algebraMap

@[simp] lemma baseChange_mapOver (u : X ⟶ Y) (i : S →ₐ[R] T) :
    (u.baseChange S).mapOver i = u.baseChange T :=
  bc_bcMap _ _ i.comp_algebraMap

@[simp] lemma mapOver_id (u : X.HomOver Y S) : u.mapOver (.id _ _) = u := rfl

lemma mapOver_mapOver (u : X.HomOver Y S) (i : S →ₐ[R] T) (j : T →ₐ[R] U) :
    (u.mapOver i).mapOver j = u.mapOver (j.comp i) :=
  bcMap_bcMap u _ i.comp_algebraMap _ j.comp_algebraMap

lemma mapOver_naturality (u : X.HomOver Y S) (i : S →ₐ[R] T) (x : X.pts S) :
    (u.mapOver i).onBase (X.mapPts i x) = Y.mapPts i (u.onBase x) :=
  u.bcMap_naturality _ i.comp_algebraMap x

abbrev extendOver (u : X.HomOver Y S) (T : Type) [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : X.HomOver Y T :=
  u.mapOver (IsScalarTower.toAlgHom R S T)

@[simp] lemma extendOver_self (u : X.HomOver Y S) : u.extendOver S = u := rfl

section
variable [Algebra S T] [IsScalarTower R S T]

@[simp] lemma id_extendOver :
    (𝟙 _ : X.HomOver X S).extendOver T = 𝟙 _ := id_mapOver _

@[simp] lemma comp_extendOver (u : X.HomOver Y S) (v : Y.HomOver Z S) :
    (u ≫ v).extendOver T = u.extendOver T ≫ v.extendOver T :=
  comp_mapOver _ _ _

@[simp] lemma baseChange_extendOver (u : X ⟶ Y) :
    (u.baseChange S).extendOver T = u.baseChange T :=
  baseChange_mapOver _ _

lemma extendOver_naturality (u : X.HomOver Y S) (x : X.pts S) :
    (u.extendOver T).onBase (X.extend S T x) = Y.extend S T (u.onBase x) :=
  u.mapOver_naturality _ x

lemma extendOver_extendOver [Algebra T U] [Algebra S U] [IsScalarTower R S U]
    [IsScalarTower R T U] [IsScalarTower S T U] (u : X.HomOver Y S) :
    (u.extendOver T).extendOver U = u.extendOver U := by
  rw [extendOver, extendOver, mapOver_mapOver, extendOver]
  apply congrArg
  ext s
  exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq S T U).symm s

end

/-- Galois action. -/
abbrev gal (u : X.HomOver Y S) (σ : S ≃ₐ[R] S) : X.HomOver Y S :=
  u.mapOver σ.toAlgHom

@[simp] lemma gal_one (u : X.HomOver Y S) : u.gal 1 = u := rfl

lemma gal_mul (u : X.HomOver Y S) (σ τ : S ≃ₐ[R] S) :
    u.gal (σ * τ) = (u.gal τ).gal σ :=
  (mapOver_mapOver _ τ.toAlgHom σ.toAlgHom).symm

@[simp] lemma id_gal (σ : S ≃ₐ[R] S) :
    (𝟙 _ : X.HomOver X S).gal σ = 𝟙 _ := id_mapOver _

@[simp] lemma comp_gal (u : X.HomOver Y S) (v : Y.HomOver Z S) (σ : S ≃ₐ[R] S) :
    (u ≫ v).gal σ = u.gal σ ≫ v.gal σ :=
  comp_mapOver _ _ _

@[simp] lemma baseChange_gal (u : X ⟶ Y) (σ : S ≃ₐ[R] S) :
    (u.baseChange S).gal σ = u.baseChange S :=
  baseChange_mapOver _ _

lemma gal_naturality (u : X.HomOver Y S) (σ : S ≃ₐ[R] S) (x : X.pts S) :
    (u.gal σ).onBase (σ • x) = σ • (u.onBase x) :=
  u.mapOver_naturality σ.toAlgHom x

lemma gal_onBase (u : X.HomOver Y S) (σ : S ≃ₐ[R] S) (x : X.pts S) :
    (u.gal σ).onBase x = σ • u.onBase (σ⁻¹ • x) := by
  rw [← gal_naturality, smul_inv_smul]

end NatHom

@[instance_reducible]
def bcMapIso (e : X.bc f ≅ Y.bc f) (i : S →+* T) (h : i.comp f = g) :
    X.bc g ≅ Y.bc g where
  hom := e.hom.bcMap i h
  inv := e.inv.bcMap i h
  hom_inv_id := by rw [← NatHom.comp_bcMap]; simp
  inv_hom_id := by rw [← NatHom.comp_bcMap]; simp

abbrev mapIsoOver [Algebra R S] [Algebra R T]
    (e : X.bc (algebraMap R S) ≅ Y.bc (algebraMap R S)) (i : S →ₐ[R] T) :
    X.bc (algebraMap R T) ≅ Y.bc (algebraMap R T) :=
  bcMapIso e _ i.comp_algebraMap

end Sch

namespace GS

/-- Morphisms after base change. -/
abbrev HomOver (X Y : GS R) (S : Type) [CommRing S] [Algebra R S] :=
  X.bc (algebraMap R S) ⟶ Y.bc (algebraMap R S)

variable {X Y Z : GS R}

namespace NatHom

abbrev onBase (u : X.bc f ⟶ Y.bc f) : X.pt f →+ Y.pt f :=
  u.app (.id _)

@[simp] lemma id_onBase (x : X.pt f) : (𝟙 _ : X.bc f ⟶ X.bc f).onBase x = x := rfl

@[simp] lemma comp_onBase (u : X.bc f ⟶ Y.bc f) (v : Y.bc f ⟶ Z.bc f) (x : X.pt f) :
    (u ≫ v).onBase x = v.onBase (u.onBase x) := rfl

@[simp] lemma bc_onBase (u : X ⟶ Y) (f : R →+* S) :
    (u.bc f).onBase = u.app f := rfl

/-- Base change along a triangle. -/
def bcMap (u : X.bc f ⟶ Y.bc f) (i : S →+* T) (h : i.comp f = g) :
    X.bc g ⟶ Y.bc g :=
  h ▸ (u.bc i : X.bc (i.comp f) ⟶ Y.bc (i.comp f))

lemma bcMap_congr (u : X.bc f ⟶ Y.bc f) {i j : S →+* T}
    {hi : i.comp f = g} {hj : j.comp f = g} (e : i = j) :
    u.bcMap i hi = u.bcMap j hj := by cases e; rfl

lemma bcMap_rfl (u : X.bc f ⟶ Y.bc f) (i : S →+* T) :
    u.bcMap (g := i.comp f) i rfl = u.bc i := rfl

lemma bcMap_rfl_onBase (u : X.bc f ⟶ Y.bc f) (i : S →+* T) :
    (u.bcMap (g := i.comp f) i rfl).onBase = u.app i := rfl

@[simp] lemma id_bcMap (i : S →+* T) (h : i.comp f = g) :
    (𝟙 _ : X.bc f ⟶ X.bc f).bcMap i h = 𝟙 _ := by subst g; rfl

@[simp] lemma comp_bcMap (u : X.bc f ⟶ Y.bc f) (v : Y.bc f ⟶ Z.bc f)
    (i : S →+* T) (h : i.comp f = g) :
    (u ≫ v).bcMap i h = u.bcMap i h ≫ v.bcMap i h := by subst g; rfl

@[simp] lemma bc_bcMap (u : X ⟶ Y) (i : S →+* T) (h : i.comp f = g) :
    (u.bc f).bcMap i h = u.bc g := by subst g; rfl

@[simp] lemma bcMap_id (u : X.bc f ⟶ Y.bc f) :
    u.bcMap (g := f) (.id S) rfl = u := rfl

lemma bcMap_bcMap (u : X.bc f ⟶ Y.bc f) (i : S →+* T) (hi : i.comp f = g)
    (j : T →+* U) (hj : j.comp g = k) :
    (u.bcMap i hi).bcMap j hj = u.bcMap (j.comp i) (ringHom_triangle hi hj) := by
  subst g k; rfl

lemma bcMap_naturality (u : X.bc f ⟶ Y.bc f) (i : S →+* T)
    (h : i.comp f = g) (x : X.pt f) :
    (u.bcMap i h).onBase (X.map i h x) = Y.map i h (u.onBase x) := by
  subst g
  exact u.naturality (f := .id S) (g := i) i rfl x

lemma bcMap_onBase (u : X.bc f ⟶ Y.bc f) (i : S →+* T)
    (h : i.comp f = g) (x : X.pt g) :
    (u.bcMap i h).onBase x = Y.transport h (u.app i (X.transport h.symm x)) := by
  subst g
  rw [Y.transport_rfl, X.transport_rfl]
  rfl

abbrev baseChange (u : X ⟶ Y) (S : Type) [CommRing S] [Algebra R S] :
    X.HomOver Y S :=
  u.bc (algebraMap R S)

variable [Algebra R S] [Algebra R T] [Algebra R U]

@[simp] lemma id_baseChange :
    (𝟙 X : X ⟶ X).baseChange S = 𝟙 _ := rfl

@[simp] lemma comp_baseChange (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).baseChange S = u.baseChange S ≫ v.baseChange S := rfl

@[simp] lemma baseChange_onBase (u : X ⟶ Y) :
    (u.baseChange S).onBase = u.onPts S := rfl

/-- Change coefficients along an algebra homomorphism. -/
@[instance_reducible]
def mapOver (u : X.HomOver Y S) (i : S →ₐ[R] T) : X.HomOver Y T :=
  u.bcMap _ i.comp_algebraMap

@[simp] lemma id_mapOver (i : S →ₐ[R] T) :
    (𝟙 _ : X.HomOver X S).mapOver i = 𝟙 _ := id_bcMap ..

@[simp] lemma comp_mapOver (u : X.HomOver Y S) (v : Y.HomOver Z S) (i : S →ₐ[R] T) :
    (u ≫ v).mapOver i = u.mapOver i ≫ v.mapOver i :=
  comp_bcMap _ _ _ i.comp_algebraMap

@[simp] lemma baseChange_mapOver (u : X ⟶ Y) (i : S →ₐ[R] T) :
    (u.baseChange S).mapOver i = u.baseChange T :=
  bc_bcMap _ _ i.comp_algebraMap

@[simp] lemma mapOver_id (u : X.HomOver Y S) : u.mapOver (.id _ _) = u := rfl

lemma mapOver_mapOver (u : X.HomOver Y S) (i : S →ₐ[R] T) (j : T →ₐ[R] U) :
    (u.mapOver i).mapOver j = u.mapOver (j.comp i) :=
  bcMap_bcMap u _ i.comp_algebraMap _ j.comp_algebraMap

lemma mapOver_naturality (u : X.HomOver Y S) (i : S →ₐ[R] T) (x : X.pts S) :
    (u.mapOver i).onBase (X.mapPts i x) = Y.mapPts i (u.onBase x) :=
  u.bcMap_naturality _ i.comp_algebraMap x

abbrev extendOver (u : X.HomOver Y S) (T : Type) [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : X.HomOver Y T :=
  u.mapOver (IsScalarTower.toAlgHom R S T)

@[simp] lemma extendOver_self (u : X.HomOver Y S) : u.extendOver S = u := rfl

section
variable [Algebra S T] [IsScalarTower R S T]

@[simp] lemma id_extendOver :
    (𝟙 _ : X.HomOver X S).extendOver T = 𝟙 _ := id_mapOver _

@[simp] lemma comp_extendOver (u : X.HomOver Y S) (v : Y.HomOver Z S) :
    (u ≫ v).extendOver T = u.extendOver T ≫ v.extendOver T :=
  comp_mapOver _ _ _

@[simp] lemma baseChange_extendOver (u : X ⟶ Y) :
    (u.baseChange S).extendOver T = u.baseChange T :=
  baseChange_mapOver _ _

lemma extendOver_naturality (u : X.HomOver Y S) (x : X.pts S) :
    (u.extendOver T).onBase (X.extend S T x) = Y.extend S T (u.onBase x) :=
  u.mapOver_naturality _ x

lemma extendOver_extendOver [Algebra T U] [Algebra S U] [IsScalarTower R S U]
    [IsScalarTower R T U] [IsScalarTower S T U] (u : X.HomOver Y S) :
    (u.extendOver T).extendOver U = u.extendOver U := by
  rw [extendOver, extendOver, mapOver_mapOver, extendOver]
  apply congrArg
  ext s
  exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq S T U).symm s

end

/-- Galois action. -/
abbrev gal (u : X.HomOver Y S) (σ : S ≃ₐ[R] S) : X.HomOver Y S :=
  u.mapOver σ.toAlgHom

@[simp] lemma gal_one (u : X.HomOver Y S) : u.gal 1 = u := rfl

lemma gal_mul (u : X.HomOver Y S) (σ τ : S ≃ₐ[R] S) :
    u.gal (σ * τ) = (u.gal τ).gal σ :=
  (mapOver_mapOver _ τ.toAlgHom σ.toAlgHom).symm

@[simp] lemma id_gal (σ : S ≃ₐ[R] S) :
    (𝟙 _ : X.HomOver X S).gal σ = 𝟙 _ := id_mapOver _

@[simp] lemma comp_gal (u : X.HomOver Y S) (v : Y.HomOver Z S) (σ : S ≃ₐ[R] S) :
    (u ≫ v).gal σ = u.gal σ ≫ v.gal σ :=
  comp_mapOver _ _ _

@[simp] lemma baseChange_gal (u : X ⟶ Y) (σ : S ≃ₐ[R] S) :
    (u.baseChange S).gal σ = u.baseChange S :=
  baseChange_mapOver _ _

lemma gal_naturality (u : X.HomOver Y S) (σ : S ≃ₐ[R] S) (x : X.pts S) :
    (u.gal σ).onBase (σ • x) = σ • (u.onBase x) :=
  u.mapOver_naturality σ.toAlgHom x

lemma gal_onBase (u : X.HomOver Y S) (σ : S ≃ₐ[R] S) (x : X.pts S) :
    (u.gal σ).onBase x = σ • u.onBase (σ⁻¹ • x) := by
  rw [← gal_naturality, smul_inv_smul]

end NatHom

@[instance_reducible]
def bcMapIso (e : X.bc f ≅ Y.bc f) (i : S →+* T) (h : i.comp f = g) :
    X.bc g ≅ Y.bc g where
  hom := e.hom.bcMap i h
  inv := e.inv.bcMap i h
  hom_inv_id := by rw [← NatHom.comp_bcMap]; simp
  inv_hom_id := by rw [← NatHom.comp_bcMap]; simp

abbrev mapIsoOver [Algebra R S] [Algebra R T]
    (e : X.bc (algebraMap R S) ≅ Y.bc (algebraMap R S)) (i : S →ₐ[R] T) :
    X.bc (algebraMap R T) ≅ Y.bc (algebraMap R T) :=
  bcMapIso e _ i.comp_algebraMap

end GS

namespace GS

variable {X Y : GS R}

@[instance_reducible]
def bcMapAddHom (X Y : GS R) (i : S →+* T) (h : i.comp f = g) :
    (X.bc f ⟶ Y.bc f) →+ (X.bc g ⟶ Y.bc g) where
  toFun u := u.bcMap i h
  map_zero' := by subst g; rfl
  map_add' _ _ := by subst g; rfl

@[instance_reducible]
def baseChangeAddHom (X Y : GS R) (S : Type) [CommRing S] [Algebra R S] :
    (X ⟶ Y) →+ X.HomOver Y S where
  toFun u := u.baseChange S
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev onBaseAddHom (X Y : GS R) (f : R →+* S) :
    (X.bc f ⟶ Y.bc f) →+ (X.pt f →+ Y.pt f) :=
  evalHom _ _ (.id S)

abbrev mapOverAddHom [Algebra R S] [Algebra R T] (X Y : GS R) (i : S →ₐ[R] T) :
    X.HomOver Y S →+ X.HomOver Y T :=
  bcMapAddHom X Y _ i.comp_algebraMap

@[instance_reducible]
def homOverGalAction (X Y : GS R) (S : Type) [CommRing S] [Algebra R S] :
    DistribMulAction (S ≃ₐ[R] S) (X.HomOver Y S) where
  smul σ u := u.gal σ
  one_smul _ := rfl
  mul_smul _ _ u := u.gal_mul _ _
  smul_zero σ := (mapOverAddHom X Y σ.toAlgHom).map_zero
  smul_add σ := (mapOverAddHom X Y σ.toAlgHom).map_add

namespace NatHom

@[simp] lemma zero_onBase :
    (0 : X.bc f ⟶ Y.bc f).onBase = 0 :=
  map_zero (onBaseAddHom X Y f)

@[simp] lemma add_onBase (u v : X.bc f ⟶ Y.bc f) :
    (u + v).onBase = u.onBase + v.onBase :=
  map_add (onBaseAddHom X Y f) u v

@[simp] lemma neg_onBase (u : X.bc f ⟶ Y.bc f) :
    (-u).onBase = -u.onBase :=
  map_neg (onBaseAddHom X Y f) u

@[simp] lemma sub_onBase (u v : X.bc f ⟶ Y.bc f) :
    (u - v).onBase = u.onBase - v.onBase :=
  map_sub (onBaseAddHom X Y f) u v

@[simp] lemma nsmul_onBase (n : ℕ) (u : X.bc f ⟶ Y.bc f) :
    (n • u).onBase = n • u.onBase :=
  map_nsmul (onBaseAddHom X Y f) n u

@[simp] lemma zsmul_onBase (n : ℤ) (u : X.bc f ⟶ Y.bc f) :
    (n • u).onBase = n • u.onBase :=
  map_zsmul (onBaseAddHom X Y f) n u

@[simp] lemma zero_bcMap (i : S →+* T) (h : i.comp f = g) :
    (0 : X.bc f ⟶ Y.bc f).bcMap i h = 0 :=
  map_zero (bcMapAddHom X Y i h)

@[simp] lemma add_bcMap (i : S →+* T) (h : i.comp f = g) (u v : X.bc f ⟶ Y.bc f) :
    (u + v).bcMap i h = u.bcMap i h + v.bcMap i h :=
  map_add (bcMapAddHom X Y i h) u v

@[simp] lemma neg_bcMap (i : S →+* T) (h : i.comp f = g) (u : X.bc f ⟶ Y.bc f) :
    (-u).bcMap i h = -u.bcMap i h :=
  map_neg (bcMapAddHom X Y i h) u

@[simp] lemma sub_bcMap (i : S →+* T) (h : i.comp f = g) (u v : X.bc f ⟶ Y.bc f) :
    (u - v).bcMap i h = u.bcMap i h - v.bcMap i h :=
  map_sub (bcMapAddHom X Y i h) u v

@[simp] lemma nsmul_bcMap (i : S →+* T) (h : i.comp f = g) (n : ℕ) (u : X.bc f ⟶ Y.bc f) :
    (n • u).bcMap i h = n • u.bcMap i h :=
  map_nsmul (bcMapAddHom X Y i h) n u

@[simp] lemma zsmul_bcMap (i : S →+* T) (h : i.comp f = g) (n : ℤ) (u : X.bc f ⟶ Y.bc f) :
    (n • u).bcMap i h = n • u.bcMap i h :=
  map_zsmul (bcMapAddHom X Y i h) n u

variable [Algebra R S]

@[simp] lemma zero_baseChange :
    (0 : X ⟶ Y).baseChange S = 0 :=
  map_zero (baseChangeAddHom X Y S)

@[simp] lemma add_baseChange (u v : X ⟶ Y) :
    (u + v).baseChange S = u.baseChange S + v.baseChange S :=
  map_add (baseChangeAddHom X Y S) u v

@[simp] lemma neg_baseChange (u : X ⟶ Y) :
    (-u).baseChange S = -u.baseChange S :=
  map_neg (baseChangeAddHom X Y S) u

@[simp] lemma sub_baseChange (u v : X ⟶ Y) :
    (u - v).baseChange S = u.baseChange S - v.baseChange S :=
  map_sub (baseChangeAddHom X Y S) u v

@[simp] lemma nsmul_baseChange (n : ℕ) (u : X ⟶ Y) :
    (n • u).baseChange S = n • u.baseChange S :=
  map_nsmul (baseChangeAddHom X Y S) n u

@[simp] lemma zsmul_baseChange (n : ℤ) (u : X ⟶ Y) :
    (n • u).baseChange S = n • u.baseChange S :=
  map_zsmul (baseChangeAddHom X Y S) n u

@[simp] lemma zero_gal (σ : S ≃ₐ[R] S) :
    (0 : X.HomOver Y S).gal σ = 0 :=
  map_zero (mapOverAddHom X Y σ.toAlgHom)

@[simp] lemma add_gal (σ : S ≃ₐ[R] S) (u v : X.HomOver Y S) :
    (u + v).gal σ = u.gal σ + v.gal σ :=
  map_add (mapOverAddHom X Y σ.toAlgHom) u v

@[simp] lemma neg_gal (σ : S ≃ₐ[R] S) (u : X.HomOver Y S) :
    (-u).gal σ = -u.gal σ :=
  map_neg (mapOverAddHom X Y σ.toAlgHom) u

@[simp] lemma sub_gal (σ : S ≃ₐ[R] S) (u v : X.HomOver Y S) :
    (u - v).gal σ = u.gal σ - v.gal σ :=
  map_sub (mapOverAddHom X Y σ.toAlgHom) u v

@[simp] lemma nsmul_gal (σ : S ≃ₐ[R] S) (n : ℕ) (u : X.HomOver Y S) :
    (n • u).gal σ = n • u.gal σ :=
  map_nsmul (mapOverAddHom X Y σ.toAlgHom) n u

@[simp] lemma zsmul_gal (σ : S ≃ₐ[R] S) (n : ℤ) (u : X.HomOver Y S) :
    (n • u).gal σ = n • u.gal σ :=
  map_zsmul (mapOverAddHom X Y σ.toAlgHom) n u

variable [Algebra R T]

@[simp] lemma zero_mapOver (i : S →ₐ[R] T) :
    (0 : X.HomOver Y S).mapOver i = 0 :=
  map_zero (mapOverAddHom X Y i)

@[simp] lemma add_mapOver (i : S →ₐ[R] T) (u v : X.HomOver Y S) :
    (u + v).mapOver i = u.mapOver i + v.mapOver i :=
  map_add (mapOverAddHom X Y i) u v

@[simp] lemma neg_mapOver (i : S →ₐ[R] T) (u : X.HomOver Y S) :
    (-u).mapOver i = -u.mapOver i :=
  map_neg (mapOverAddHom X Y i) u

@[simp] lemma sub_mapOver (i : S →ₐ[R] T) (u v : X.HomOver Y S) :
    (u - v).mapOver i = u.mapOver i - v.mapOver i :=
  map_sub (mapOverAddHom X Y i) u v

@[simp] lemma nsmul_mapOver (i : S →ₐ[R] T) (n : ℕ) (u : X.HomOver Y S) :
    (n • u).mapOver i = n • u.mapOver i :=
  map_nsmul (mapOverAddHom X Y i) n u

@[simp] lemma zsmul_mapOver (i : S →ₐ[R] T) (n : ℤ) (u : X.HomOver Y S) :
    (n • u).mapOver i = n • u.mapOver i :=
  map_zsmul (mapOverAddHom X Y i) n u

variable [Algebra S T] [IsScalarTower R S T]

@[simp] lemma zero_extendOver :
    (0 : X.HomOver Y S).extendOver T = 0 :=
  map_zero (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T))

@[simp] lemma add_extendOver (u v : X.HomOver Y S) :
    (u + v).extendOver T = u.extendOver T + v.extendOver T :=
  map_add (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) u v

@[simp] lemma neg_extendOver (u : X.HomOver Y S) :
    (-u).extendOver T = -u.extendOver T :=
  map_neg (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) u

@[simp] lemma sub_extendOver (u v : X.HomOver Y S) :
    (u - v).extendOver T = u.extendOver T - v.extendOver T :=
  map_sub (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) u v

@[simp] lemma nsmul_extendOver (n : ℕ) (u : X.HomOver Y S) :
    (n • u).extendOver T = n • u.extendOver T :=
  map_nsmul (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) n u

@[simp] lemma zsmul_extendOver (n : ℤ) (u : X.HomOver Y S) :
    (n • u).extendOver T = n • u.extendOver T :=
  map_zsmul (mapOverAddHom X Y (IsScalarTower.toAlgHom R S T)) n u

end NatHom

namespace NatHom

lemma bcMap_space (u : X.bc f ⟶ Y.bc f) (i : S →+* T) (h : i.comp f = g) :
    (u.bcMap i h).space =
      u.space.bcMap (X := X.space) (Y := Y.space) i h := by
  subst g; rfl

lemma mapOver_space [Algebra R S] [Algebra R T] (u : X.HomOver Y S) (i : S →ₐ[R] T) :
    (u.mapOver i).space =
      u.space.mapOver (X := X.space) (Y := Y.space) i :=
  u.bcMap_space _ i.comp_algebraMap

end NatHom

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

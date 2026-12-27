module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic

/-!
# Operations on points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

variable (X : Sch R) {Y : Sch R}
variable {f : R →+* S} {g : R →+* T} {k : R →+* U}

lemma map_congr {i j : S →+* T} {hi : i.comp f = g} {hj : j.comp f = g}
    (e : i = j) (x : X.pt f) : X.map i hi x = X.map j hj x := by subst i; rfl

lemma map_map_eq {i : S →+* T} {j : T →+* U} {ij : S →+* U}
    {hi : i.comp f = g} {hj : j.comp g = k} {hij : ij.comp f = k}
    (e : j.comp i = ij) (x : X.pt f) :
    X.map j hj (X.map i hi x) = X.map ij hij x := by
  subst ij
  exact X.map_map i hi j hj x

/-- Change marking of a point by equality of the algebra structures. -/
@[instance_reducible]
def transport {f f' : R →+* S} (h : f = f') : X.pt f ≃ X.pt f' where
  toFun := X.map (.id S) h
  invFun := X.map (.id S) h.symm
  left_inv := by subst h; intro; simp
  right_inv := by subst h; intro; simp

@[simp] lemma transport_rfl (x : X.pt f) : X.transport rfl x = x :=
  X.map_id _

/-- Send a point along an algebra homomorphism. -/
@[instance_reducible]
def mapPts [Algebra R S] [Algebra R T] (i : S →ₐ[R] T) : X.pts S → X.pts T :=
  X.map _ i.comp_algebraMap

abbrev extend (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : X.pts S → X.pts T :=
  X.mapPts (IsScalarTower.toAlgHom R S T)

variable [Algebra R S] [Algebra R T] [Algebra R U]

@[simp] lemma mapPts_id (x : X.pts S) : X.mapPts (.id _ _) x = x := X.map_id x

lemma mapPts_mapPts (i : S →ₐ[R] T) (j : T →ₐ[R] U) (x : X.pts S) :
    X.mapPts j (X.mapPts i x) = X.mapPts (j.comp i) x :=
  X.map_map _ i.comp_algebraMap _ j.comp_algebraMap x

@[simp] lemma extend_self (x : X.pts S) : X.extend S S x = x := X.map_id x

lemma extend_extend [Algebra S T] [Algebra T U] [Algebra S U]
    [IsScalarTower R S T] [IsScalarTower R S U]
    [IsScalarTower R T U] [IsScalarTower S T U] (x : X.pts S) :
    X.extend T U (X.extend S T x) = X.extend S U x :=
  X.map_map_eq (IsScalarTower.algebraMap_eq S T U).symm _

@[simp] lemma mapPts_extend (i : S →ₐ[R] T) (x : X.pts R) :
    X.mapPts i (X.extend R S x) = X.extend R T x :=
  X.map_map_eq i.comp_algebraMap _

instance : MulAction (S ≃ₐ[R] S) (X.pts S) where
  smul e := X.mapPts e
  one_smul x := X.map_id x
  mul_smul e e' x := (X.mapPts_mapPts e'.toAlgHom e.toAlgHom x).symm

lemma smul_pts (e : S ≃ₐ[R] S) (x : X.pts S) : e • x = X.mapPts e.toAlgHom x := rfl

@[simp] lemma smul_extend (e : S ≃ₐ[R] S) (x : X.pts R) :
    e • X.extend R S x = X.extend R S x :=
  X.mapPts_extend e.toAlgHom x

variable {X}

abbrev NatHom.onPts (u : X ⟶ Y) (S : Type) [CommRing S] [Algebra R S] :
    X.pts S → Y.pts S := u.app (algebraMap R S)

lemma NatHom.onPts_mapPts (u : X ⟶ Y) (i : S →ₐ[R] T) (x : X.pts S) :
    u.onPts T (X.mapPts i x) = Y.mapPts i (u.onPts S x) :=
  u.naturality _ i.comp_algebraMap x

lemma NatHom.onPts_smul (u : X ⟶ Y) (e : S ≃ₐ[R] S) (x : X.pts S) :
    u.onPts S (e • x) = e • (u.onPts S x) :=
  u.onPts_mapPts e.toAlgHom x

end Sch

namespace GS

variable (X : GS R) {Y : GS R}
variable {f : R →+* S} {g : R →+* T} {k : R →+* U}

lemma map_congr {i j : S →+* T} {hi : i.comp f = g} {hj : j.comp f = g}
    (e : i = j) (x : X.pt f) : X.map i hi x = X.map j hj x := by subst i; rfl

lemma map_map_eq {i : S →+* T} {j : T →+* U} {ij : S →+* U}
    {hi : i.comp f = g} {hj : j.comp g = k} {hij : ij.comp f = k}
    (e : j.comp i = ij) (x : X.pt f) :
    X.map j hj (X.map i hi x) = X.map ij hij x := by
  subst ij
  exact X.map_map i hi j hj x

/-- Change marking of a point by equality of the algebra structures. -/
@[instance_reducible]
def transport {f f' : R →+* S} (h : f = f') : X.pt f ≃+ X.pt f' where
  toFun := X.map (.id S) h
  invFun := X.map (.id S) h.symm
  map_add' := (X.map _ h).map_add
  left_inv := by subst h; intro; simp
  right_inv := by subst h; intro; simp

@[simp] lemma transport_rfl (x : X.pt f) : X.transport rfl x = x :=
  X.map_id _

/-- Send a point along an algebra homomorphism. -/
@[instance_reducible]
def mapPts [Algebra R S] [Algebra R T] (i : S →ₐ[R] T) : X.pts S →+ X.pts T :=
  X.map _ i.comp_algebraMap

abbrev extend (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : X.pts S →+ X.pts T :=
  X.mapPts (IsScalarTower.toAlgHom R S T)

variable [Algebra R S] [Algebra R T] [Algebra R U]

@[simp] lemma mapPts_id (x : X.pts S) : X.mapPts (.id _ _) x = x := X.map_id x

lemma mapPts_mapPts (i : S →ₐ[R] T) (j : T →ₐ[R] U) (x : X.pts S) :
    X.mapPts j (X.mapPts i x) = X.mapPts (j.comp i) x :=
  X.map_map _ i.comp_algebraMap _ j.comp_algebraMap x

@[simp] lemma extend_self (x : X.pts S) : X.extend S S x = x := X.map_id x

lemma extend_extend [Algebra S T] [Algebra T U] [Algebra S U]
    [IsScalarTower R S T] [IsScalarTower R S U]
    [IsScalarTower R T U] [IsScalarTower S T U] (x : X.pts S) :
    X.extend T U (X.extend S T x) = X.extend S U x :=
  X.map_map_eq (IsScalarTower.algebraMap_eq S T U).symm _

@[simp] lemma mapPts_extend (i : S →ₐ[R] T) (x : X.pts R) :
    X.mapPts i (X.extend R S x) = X.extend R T x :=
  X.map_map_eq i.comp_algebraMap _

instance : DistribMulAction (S ≃ₐ[R] S) (X.pts S) where
  toMulAction := inferInstanceAs (MulAction _ (X.space.pts S))
  smul_zero e := (X.mapPts e.toAlgHom).map_zero
  smul_add e := (X.mapPts e.toAlgHom).map_add

lemma smul_pts (e : S ≃ₐ[R] S) (x : X.pts S) : e • x = X.mapPts e.toAlgHom x := rfl

@[simp] lemma smul_extend (e : S ≃ₐ[R] S) (x : X.pts R) :
    e • X.extend R S x = X.extend R S x :=
  X.mapPts_extend e.toAlgHom x

variable {X}

abbrev NatHom.onPts (u : X ⟶ Y) (S : Type) [CommRing S] [Algebra R S] :
    X.pts S →+ Y.pts S := u.app (algebraMap R S)

lemma NatHom.onPts_mapPts (u : X ⟶ Y) (i : S →ₐ[R] T) (x : X.pts S) :
    u.onPts T (X.mapPts i x) = Y.mapPts i (u.onPts S x) :=
  u.naturality _ i.comp_algebraMap x

lemma NatHom.onPts_smul (u : X ⟶ Y) (e : S ≃ₐ[R] S) (x : X.pts S) :
    u.onPts S (e • x) = e • (u.onPts S x) :=
  u.onPts_mapPts e.toAlgHom x

end GS

namespace Sch

variable {X Y : Sch R}

/-- The bijection on points from an isomorphism. -/
@[instance_reducible]
def isoPt (e : X ≅ Y) (f : R →+* S) : X.pt f ≃ Y.pt f where
  toFun := e.hom.app f
  invFun := e.inv.app f
  left_inv x := by rw [← comp_app, e.hom_inv_id, id_app]
  right_inv x := by rw [← comp_app, e.inv_hom_id, id_app]

/-- Build an isomorphism from a morphism bijective on points. -/
@[instance_reducible]
def isoOfBijective (u : X ⟶ Y)
    (h : ∀ {S} [CommRing S] (f : R →+* S), Function.Bijective (u.app f)) : X ≅ Y where
  hom := u
  inv :=
    { app := fun f => (Equiv.ofBijective _ (h f)).symm
      naturality := by
        intro S T _ _ f g i hi x
        apply (h g).injective
        rw [u.naturality]
        simp only [Equiv.ofBijective_apply_symm_apply] }
  hom_inv_id := by
    ext S _ f x
    exact (Equiv.ofBijective _ (h f)).symm_apply_apply _
  inv_hom_id := by
    ext S _ f x
    exact (Equiv.ofBijective _ (h f)).apply_symm_apply _

/-- Transport between equal base changes. -/
def bcEq (X : Sch R) {a b : R →+* S} (e : a = b) : X.bc a ≅ X.bc b :=
  eqToIso (congrArg X.bc e)

end Sch

namespace GS

variable {X Y : GS R}

/-- The additive equivalence on points from an isomorphism. -/
@[instance_reducible]
def isoPt (e : X ≅ Y) (f : R →+* S) : X.pt f ≃+ Y.pt f where
  toFun := e.hom.app f
  invFun := e.inv.app f
  map_add' := (e.hom.app f).map_add
  left_inv x := by rw [← comp_app, e.hom_inv_id, id_app]
  right_inv x := by rw [← comp_app, e.inv_hom_id, id_app]

/-- Build an isomorphism from a morphism bijective on points. -/
@[instance_reducible]
def isoOfBijective (u : X ⟶ Y)
    (h : ∀ {S} [CommRing S] (f : R →+* S), Function.Bijective (u.app f)) : X ≅ Y where
  hom := u
  inv :=
    { app := fun f => (AddEquiv.ofBijective _ (h f)).symm.toAddMonoidHom
      naturality := by
        intro S T _ _ f g i hi x
        apply (h g).injective
        rw [u.naturality]
        change (u.app g) ((AddEquiv.ofBijective _ (h g)).symm _) =
          Y.map i hi (u.app f ((AddEquiv.ofBijective _ (h f)).symm _))
        rw [show ∀ y, u.app g ((AddEquiv.ofBijective _ (h g)).symm y) = y from
          (AddEquiv.ofBijective _ (h g)).apply_symm_apply]
        exact congrArg (Y.map i hi) ((AddEquiv.ofBijective _ (h f)).apply_symm_apply _).symm }
  hom_inv_id := by ext S _ f x; exact (AddEquiv.ofBijective _ (h f)).symm_apply_apply _
  inv_hom_id := by ext S _ f x; exact (AddEquiv.ofBijective _ (h f)).apply_symm_apply _

def bcEq (X : GS R) {a b : R →+* S} (e : a = b) : X.bc a ≅ X.bc b :=
  eqToIso (congrArg X.bc e)

/-- Forget the group structure. -/
@[instance_reducible]
def forgetSpace (R : Type) [CommRing R] : GS R ⥤ Sch R where
  obj G := G.space
  map u := u.space

instance : (forgetSpace R).Faithful where
  map_injective h := by
    ext S _ f x
    exact congr($(h).app f x)

/-- Evaluation of homomorphisms at an algebra. -/
@[instance_reducible]
def evalHom (X Y : GS R) (f : R →+* S) : (X ⟶ Y) →+ (X.pt f →+ Y.pt f) where
  toFun u := u.app f
  map_zero' := rfl
  map_add' _ _ := rfl

lemma sum_app {ι : Type*} (s : Finset ι) (u : ι → (X ⟶ Y)) (f : R →+* S) (x : X.pt f) :
    (∑ i ∈ s, u i).app f x = ∑ i ∈ s, (u i).app f x := by
  change (evalHom X Y f (∑ i ∈ s, u i)) x = _
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  rfl

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

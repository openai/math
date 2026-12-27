module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Functoriality on Lie algebras – more operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  (G : GS R) {H : GS R} {f : R →+* S} {g : R →+* T} {k : R →+* U}

variable {G} in
@[simp] lemma neg_lie (u : G ⟶ H) : (-u).lie = -u.lie := rfl

variable {G} in
@[simp] lemma sub_lie (u v : G ⟶ H) : (u - v).lie = u.lie - v.lie := rfl

variable {G} in
@[simp] lemma nsmul_lie (n : ℕ) (u : G ⟶ H) : (n • u).lie = n • u.lie :=
  map_nsmul (lieAddHom G H) _ _

variable {G} in
@[simp] lemma zsmul_lie (n : ℤ) (u : G ⟶ H) : (n • u).lie = n • u.lie :=
  map_zsmul (lieAddHom G H) _ _

variable {G} in
lemma sum_lie {ι : Type*} (s : Finset ι) (u : ι → (G ⟶ H)) :
    (∑ i ∈ s, u i).lie = ∑ i ∈ s, (u i).lie :=
  map_sum (lieAddHom G H) u s

variable {G} in
@[simp] lemma lieEquiv_apply (e : G ≅ H) (x : G.Lie) : lieEquiv e x = e.hom.lie x := rfl

variable {G} in
@[simp] lemma lieEquiv_symm_apply (e : G ≅ H) (x : H.Lie) :
    (lieEquiv e).symm x = e.inv.lie x := rfl

lemma lieMap_congr {i j : S →+* T} {hi : i.comp f = g} {hj : j.comp f = g}
    (e : i = j) (x : (G.bc f).Lie) : G.lieMap i hi x = G.lieMap j hj x := by subst i; rfl

lemma lieMap_lieMap_eq {i : S →+* T} {j : T →+* U} {ij : S →+* U}
    {hi : i.comp f = g} {hj : j.comp g = k} {hij : ij.comp f = k}
    (e : j.comp i = ij) (x : (G.bc f).Lie) :
    G.lieMap j hj (G.lieMap i hi x) = G.lieMap ij hij x := by
  rw [lieMap_lieMap]
  exact G.lieMap_congr e x

/-- Transport along equality of base maps. -/
@[instance_reducible]
def lieTransport {f f' : R →+* S} (h : f = f') :
    (G.bc f).Lie ≃ₗ[S] (G.bc f').Lie where
  __ := G.lieMap (.id S) h
  invFun := G.lieMap (.id S) h.symm
  left_inv := by subst h; intro; simp
  right_inv := by subst h; intro; simp

@[simp] lemma lieTransport_rfl (x : (G.bc f).Lie) :
    G.lieTransport rfl x = x := G.lieMap_id x

variable {G} in
lemma lieTransport_eq {f f' : R →+* S} (h : f = f') :
    G.lieTransport h = lieEquiv (G.bcEq h) := by
  subst h
  ext1 x
  exact G.lieTransport_rfl x

section

variable {A : Type*} [CommSemiring A] [Algebra A S] [Algebra A T]

/-- Coefficient change over a scalar subring. -/
@[instance_reducible]
def lieMapLinear (i : S →ₐ[A] T) (h : i.toRingHom.comp f = g) :
    (G.bc f).Lie →ₗ[A] (G.bc g).Lie where
  toFun := G.lieMap _ h
  map_add' := map_add _
  map_smul' a x := by
    rw [RingHom.id_apply, ← algebraMap_smul S a x, LinearMap.map_smulₛₗ,
      show i.toRingHom _ = algebraMap A T a from i.commutes a, algebraMap_smul]

lemma lieMapLinear_apply (i : S →ₐ[A] T) (h : i.toRingHom.comp f = g) (x : (G.bc f).Lie) :
    G.lieMapLinear i h x = G.lieMap _ h x := rfl

end

/-- Scalar extension along a triangle. -/
@[instance_reducible]
def lieMapExtend [Algebra S T]
    (h : (algebraMap S T).comp f = g) :
    (G.bc f).Lie →ₗ[S] (G.bc g).Lie :=
  G.lieMapLinear (IsScalarTower.toAlgHom S S T) h

lemma lieMapExtend_apply [Algebra S T]
    (h : (algebraMap S T).comp f = g) (x : (G.bc f).Lie) :
    G.lieMapExtend h x = G.lieMap _ h x := rfl

/-- Lie action of a homomorphism over an extension. -/
abbrev NatHom.lieOver {G : GS R} (u : G ⟶ H)
    (S : Type) [CommRing S] [Algebra R S] : G.LieOver S →ₗ[S] H.LieOver S :=
  (u.bc (algebraMap R S)).lie

/-- Scalar extension over algebras. -/
@[instance_reducible]
def lieExtendOver (S T : Type) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] :
    G.LieOver S →ₗ[S] G.LieOver T :=
  G.lieMapExtend (IsScalarTower.algebraMap_eq R S T).symm

variable [Algebra R S] [Algebra R T] [Algebra R U]

@[instance_reducible]
def lieMapOver (i : S →ₐ[R] T) : G.LieOver S →ₗ[R] G.LieOver T :=
  G.lieMapLinear i i.comp_algebraMap

lemma lieMapOver_apply (i : S →ₐ[R] T) (x : G.LieOver S) :
    G.lieMapOver i x = G.lieMap _ i.comp_algebraMap x := rfl

lemma lieExtendOver_apply [Algebra S T] [IsScalarTower R S T] (x : G.LieOver S) :
    G.lieExtendOver S T x = G.lieMapOver (IsScalarTower.toAlgHom R S T) x := rfl

lemma lieExtendOver_base : G.lieExtendOver R S = G.lieExtend S := rfl

lemma lieMapOver_smul (i : S →ₐ[R] T) (s : S) (x : G.LieOver S) :
    G.lieMapOver i (s • x) = i s • G.lieMapOver i x :=
  (G.lieMap _ i.comp_algebraMap).map_smulₛₗ s x

@[simp] lemma lieMapOver_id (x : G.LieOver S) : G.lieMapOver (.id _ _) x = x :=
  G.lieMap_id x

lemma lieMapOver_lieMapOver (i : S →ₐ[R] T) (j : T →ₐ[R] U) (x : G.LieOver S) :
    G.lieMapOver j (G.lieMapOver i x) = G.lieMapOver (j.comp i) x :=
  G.lieMap_lieMap _ i.comp_algebraMap _ j.comp_algebraMap x

@[simp] lemma lieExtend_self (x : G.Lie) : G.lieExtend R x = x :=
  G.lieMap_id (f := .id R) x

@[simp] lemma lieExtendOver_self (x : G.LieOver S) :
    G.lieExtendOver S S x = x := G.lieMap_id x

@[simp] lemma lieMapOver_lieExtend (i : S →ₐ[R] T) (x : G.Lie) :
    G.lieMapOver i (G.lieExtend S x) = G.lieExtend T x :=
  G.lieMap_lieBaseChange _ i.comp_algebraMap x

@[simp] lemma lieExtendOver_lieExtend [Algebra S T] [IsScalarTower R S T] (x : G.Lie) :
    G.lieExtendOver S T (G.lieExtend S x) = G.lieExtend T x :=
  G.lieMapOver_lieExtend (IsScalarTower.toAlgHom R S T) x

lemma lieExtendOver_lieExtendOver [Algebra S T] [Algebra T U] [Algebra S U]
    [IsScalarTower R S T] [IsScalarTower R T U] [IsScalarTower R S U] [IsScalarTower S T U]
    (x : G.LieOver S) :
    G.lieExtendOver T U (G.lieExtendOver S T x) = G.lieExtendOver S U x := by
  simp only [lieExtendOver_apply, lieMapOver_apply]
  exact G.lieMap_lieMap_eq (IsScalarTower.algebraMap_eq S T U).symm x

instance : DistribMulAction (S ≃ₐ[R] S) (G.LieOver S) where
  smul e := G.lieMapOver e.toAlgHom
  one_smul x := G.lieMapOver_id x
  mul_smul e e' x := (G.lieMapOver_lieMapOver e'.toAlgHom e.toAlgHom x).symm
  smul_zero e := (G.lieMapOver e.toAlgHom).map_zero
  smul_add e := (G.lieMapOver e.toAlgHom).map_add

lemma smul_lie (e : S ≃ₐ[R] S) (x : G.LieOver S) :
    e • x = G.lieMapOver e.toAlgHom x := rfl

@[simp] lemma smul_lieExtend (e : S ≃ₐ[R] S) (x : G.Lie) :
    e • G.lieExtend S x = G.lieExtend S x :=
  G.lieMapOver_lieExtend e.toAlgHom x

lemma smul_smul_lie (e : S ≃ₐ[R] S) (s : S) (x : G.LieOver S) :
    e • s • x = e s • e • x :=
  G.lieMapOver_smul e.toAlgHom s x

instance : SMulCommClass (S ≃ₐ[R] S) R (G.LieOver S) :=
  ⟨fun e r x => (G.lieMapOver e.toAlgHom).map_smul r x⟩

variable {G}

lemma NatHom.lieOver_lieMapOver (u : G ⟶ H) (i : S →ₐ[R] T) (x : G.LieOver S) :
    u.lieOver T (G.lieMapOver i x) = H.lieMapOver i (u.lieOver S x) :=
  u.lieMap_naturality _ i.comp_algebraMap x

lemma NatHom.lieOver_lieExtend (u : G ⟶ H) (x : G.Lie) :
    u.lieOver S (G.lieExtend S x) = H.lieExtend S (u.lie x) :=
  u.lie_extend _ x

lemma NatHom.lieOver_lieExtendOver (u : G ⟶ H)
    [Algebra S T] [IsScalarTower R S T] (x : G.LieOver S) :
    u.lieOver T (G.lieExtendOver S T x) = H.lieExtendOver S T (u.lieOver S x) :=
  u.lieOver_lieMapOver (IsScalarTower.toAlgHom R S T) x

lemma NatHom.lieOver_smul (u : G ⟶ H) (e : S ≃ₐ[R] S) (x : G.LieOver S) :
    u.lieOver S (e • x) = e • u.lieOver S x :=
  u.lieOver_lieMapOver e.toAlgHom x

variable (G)

/-- Lie action, additive in the homomorphism. -/
@[instance_reducible]
def lieOverAddHom (G H : GS R) (S : Type) [CommRing S] [Algebra R S] :
    (G ⟶ H) →+ (G.LieOver S →ₗ[S] H.LieOver S) where
  toFun u := u.lieOver S
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma id_lieOver : (𝟙 G : G ⟶ G).lieOver S = LinearMap.id := rfl

variable {G}

@[simp] lemma comp_lieOver {I : GS R} (u : G ⟶ H) (v : H ⟶ I) :
    (u ≫ v).lieOver S = (v.lieOver S).comp (u.lieOver S) := rfl

@[simp] lemma zero_lieOver : (0 : G ⟶ H).lieOver S = 0 := rfl

@[simp] lemma add_lieOver (u v : G ⟶ H) :
    (u + v).lieOver S = u.lieOver S + v.lieOver S := rfl

@[simp] lemma neg_lieOver (u : G ⟶ H) : (-u).lieOver S = -u.lieOver S := rfl

@[simp] lemma sub_lieOver (u v : G ⟶ H) :
    (u - v).lieOver S = u.lieOver S - v.lieOver S := rfl

@[simp] lemma nsmul_lieOver (n : ℕ) (u : G ⟶ H) :
    (n • u).lieOver S = n • u.lieOver S :=
  map_nsmul (lieOverAddHom G H S) _ _

@[simp] lemma zsmul_lieOver (n : ℤ) (u : G ⟶ H) :
    (n • u).lieOver S = n • u.lieOver S :=
  map_zsmul (lieOverAddHom G H S) _ _

lemma sum_lieOver {ι : Type*} (s : Finset ι) (u : ι → (G ⟶ H)) :
    (∑ i ∈ s, u i).lieOver S = ∑ i ∈ s, (u i).lieOver S :=
  map_sum (lieOverAddHom G H S) u s

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

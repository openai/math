module

public import OAI.Analysis.Nonarchimedean.ContractiveHom

/-!
# Isometric ring equivalences

An isometric ring equivalence `R ≃+*₁ S` determines a pair of mutually inverse
contractive homomorphisms. Conversely, `IsometricRingEquiv.ofHomInv` constructs
the equivalence from such a pair, since contraction in both directions gives
equality of norms.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Isometric ring equivalence. -/
structure IsometricRingEquiv (R S : Type*) [SeminormedRing R] [SeminormedRing S]
    extends R ≃+* S where
  norm_map' : ∀ x : R, ‖toRingEquiv x‖ = ‖x‖

scoped notation:25 R " ≃+*₁ " S => IsometricRingEquiv R S

variable {R S T U : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [SeminormedRing U]

namespace IsometricRingEquiv

instance : EquivLike (R ≃+*₁ S) R S where
  coe e := e.toRingEquiv
  inv e := e.toRingEquiv.symm
  left_inv e := e.toRingEquiv.left_inv
  right_inv e := e.toRingEquiv.right_inv
  coe_injective' := by
    rintro ⟨e, _⟩ ⟨e', _⟩ h _
    obtain rfl : e = e' := DFunLike.coe_injective h
    rfl

instance : RingEquivClass (R ≃+*₁ S) R S where
  map_mul f := map_mul f.toRingEquiv
  map_add f := map_add f.toRingEquiv

@[ext]
theorem ext {f g : R ≃+*₁ S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem coe_toRingEquiv (e : R ≃+*₁ S) : ⇑e.toRingEquiv = e := rfl

@[simp] theorem coe_mk (f : R ≃+* S) (h) : ⇑(⟨f, h⟩ : R ≃+*₁ S) = f := rfl

@[simp] theorem norm_map (e : R ≃+*₁ S) (x : R) : ‖e x‖ = ‖x‖ := e.norm_map' x

theorem isometry (e : R ≃+*₁ S) : Isometry e :=
  (AddMonoidHomClass.isometry_iff_norm e).mpr e.norm_map

@[fun_prop]
protected theorem continuous (e : R ≃+*₁ S) : Continuous e := e.isometry.continuous

instance : ContinuousMapClass (R ≃+*₁ S) R S where
  map_continuous f := f.continuous

protected theorem bijective (e : R ≃+*₁ S) : Function.Bijective e := e.toRingEquiv.bijective

protected theorem injective (e : R ≃+*₁ S) : Function.Injective e := e.bijective.1

protected theorem surjective (e : R ≃+*₁ S) : Function.Surjective e := e.bijective.2

protected theorem map_one (f : R ≃+*₁ S) : f 1 = 1 := map_one f
protected theorem map_mul (f : R ≃+*₁ S) (x y : R) : f (x * y) = f x * f y := map_mul ..
protected theorem map_zero (f : R ≃+*₁ S) : f 0 = 0 := map_zero f
protected theorem map_add (f : R ≃+*₁ S) (x y : R) : f (x + y) = f x + f y := map_add ..
protected theorem map_neg (f : R ≃+*₁ S) (x : R) : f (-x) = - f x := map_neg ..
protected theorem map_sub (f : R ≃+*₁ S) (x y : R) : f (x - y) = f x - f y := map_sub ..
protected theorem map_pow (f : R ≃+*₁ S) (x : R) (n : ℕ) : f (x ^ n) = f x ^ n := map_pow ..

/-- Forward homomorphism. -/
def hom (e : R ≃+*₁ S) : R →+*₁ S :=
  ⟨e.toRingEquiv.toRingHom, fun x => (e.norm_map x).le⟩

@[simp] theorem coe_hom (e : R ≃+*₁ S) : ⇑e.hom = e := rfl

/-- Identity equivalence. -/
protected def refl (R : Type*) [SeminormedRing R] : R ≃+*₁ R :=
  ⟨.refl _, fun _ => rfl⟩

/-- Inverse equivalence. -/
def symm (e : R ≃+*₁ S) : S ≃+*₁ R :=
  ⟨e.toRingEquiv.symm, fun y => by
    rw [← e.norm_map]
    exact congrArg norm (e.toRingEquiv.apply_symm_apply y)⟩

/-- Composition of equivalences. -/
def trans (e : R ≃+*₁ S) (g : S ≃+*₁ T) : R ≃+*₁ T :=
  ⟨e.toRingEquiv.trans g.toRingEquiv, fun x => (g.norm_map _).trans (e.norm_map x)⟩

@[simp] theorem refl_apply (x : R) : (IsometricRingEquiv.refl R) x = x := rfl

@[simp] theorem trans_apply (e : R ≃+*₁ S) (g : S ≃+*₁ T) (x : R) :
    (e.trans g) x = g (e x) := rfl

@[simp] theorem apply_symm_apply (e : R ≃+*₁ S) (y : S) : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem symm_apply_apply (e : R ≃+*₁ S) (x : R) : e.symm (e x) = x :=
  e.left_inv x

@[simp] theorem symm_symm (e : R ≃+*₁ S) : e.symm.symm = e := rfl

@[simp] theorem refl_symm : (IsometricRingEquiv.refl R).symm = .refl R := rfl

@[simp] theorem symm_trans (e : R ≃+*₁ S) (g : S ≃+*₁ T) :
    (e.trans g).symm = g.symm.trans e.symm := rfl

@[simp] theorem hom_refl : (IsometricRingEquiv.refl R).hom = .id R := rfl

@[simp] theorem hom_trans (e : R ≃+*₁ S) (g : S ≃+*₁ T) :
    (e.trans g).hom = g.hom.comp e.hom := rfl

@[simp] theorem symm_comp_self (e : R ≃+*₁ S) : e.symm.hom.comp e.hom = .id R :=
  ContractiveHom.ext e.symm_apply_apply

@[simp] theorem self_comp_symm (e : R ≃+*₁ S) : e.hom.comp e.symm.hom = .id S :=
  ContractiveHom.ext e.apply_symm_apply

/-- The function, for `simps`. -/
def Simps.apply (e : R ≃+*₁ S) : R → S := e

/-- The inverse function, for `simps`. -/
def Simps.symm_apply (e : R ≃+*₁ S) : S → R := e.symm

initialize_simps_projections IsometricRingEquiv (toFun → apply, invFun → symm_apply)

/-- Constructor from inverse contractive homomorphisms. -/
def ofHomInv (f : R →+*₁ S) (g : S →+*₁ R)
    (h : g.comp f = .id R) (h' : f.comp g = .id S) : R ≃+*₁ S where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun h x
  right_inv y := DFunLike.congr_fun h' y
  map_mul' := f.map_mul
  map_add' := f.map_add
  norm_map' x := (f.norm_le x).antisymm
    (calc
      ‖x‖ = ‖(g.comp f) x‖ := by rw [h, ContractiveHom.id_apply]
      _ ≤ ‖f x‖ := g.norm_le (f x))

@[simp] theorem coe_ofHomInv (f : R →+*₁ S) (g : S →+*₁ R) (h h') :
    ⇑(ofHomInv f g h h') = f := rfl

@[simp] theorem ofHomInv_symm (f : R →+*₁ S) (g : S →+*₁ R) (h h') :
    (ofHomInv f g h h').symm = ofHomInv g f h' h := rfl

@[simp] theorem ofHomInv_hom (f : R →+*₁ S) (g : S →+*₁ R) (h h') :
    (ofHomInv f g h h').hom = f := rfl

/-- Constructor from a bijective isometric homomorphism. -/
def ofBijective (f : R →+*₁ S) (hf : Function.Bijective f) (hi : Isometry f) : R ≃+*₁ S :=
  ⟨.ofBijective f hf, (AddMonoidHomClass.isometry_iff_norm f).mp hi⟩

@[simp] theorem coe_ofBijective (f : R →+*₁ S) (hf hi) : ⇑(ofBijective f hf hi) = f := rfl

@[simp] theorem ofBijective_hom (f : R →+*₁ S) (hf hi) : (ofBijective f hf hi).hom = f := rfl

end IsometricRingEquiv

end OAI.Analysis.Nonarchimedean

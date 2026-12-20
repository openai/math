module

public import OAI.Analysis.Nonarchimedean.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Contractive ring homomorphisms

`ContractiveHom R S`, written `R →+*₁ S`, consists of ring homomorphisms of (semi)normed
rings of operator norm ≤ 1 (i.e., satisfying the pointwise bound `f.norm_le`).

Contractive homomorphisms compose, and a contraction from a normed field
to a ring with `‖1‖ = 1` is automatically an isometry. When the target
is commutative, `ContractiveHom.toNormedAlgebra` realizes the map as scalar
multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Contractive ring homomorphism. -/
structure ContractiveHom (R S : Type*) [SeminormedRing R] [SeminormedRing S]
    extends R →+* S where
  norm_le' : ∀ x : R, ‖toRingHom x‖ ≤ ‖x‖

scoped notation:25 R " →+*₁ " S => ContractiveHom R S

variable {R S T U : Type*} [SeminormedRing R] [SeminormedRing S] [SeminormedRing T] [SeminormedRing U]

namespace ContractiveHom

instance : FunLike (R →+*₁ S) R S where
  coe f := f.toRingHom
  coe_injective := by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    obtain rfl : f = g := DFunLike.coe_injective h
    rfl

instance : RingHomClass (R →+*₁ S) R S where
  map_mul f := map_mul f.toRingHom
  map_one f := map_one f.toRingHom
  map_add f := map_add f.toRingHom
  map_zero f := map_zero f.toRingHom

@[ext]
theorem ext {f g : R →+*₁ S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Pointwise norm inequality. -/
theorem norm_le (f : R →+*₁ S) (x : R) : ‖f x‖ ≤ ‖x‖ := f.norm_le' x

theorem dist_le (f : R →+*₁ S) (x y : R) : dist (f x) (f y) ≤ dist x y := by
  simpa only [dist_eq_norm_sub, ← map_sub] using f.norm_le (x - y)

theorem lipschitz (f : R →+*₁ S) : LipschitzWith 1 f :=
  LipschitzWith.mk_one f.dist_le

@[fun_prop]
protected theorem continuous (f : R →+*₁ S) : Continuous f := f.lipschitz.continuous

instance : ContinuousMapClass (R →+*₁ S) R S where
  map_continuous f := f.continuous

/-- The function, for `simps`. -/
def Simps.apply (f : R →+*₁ S) : R → S := f

initialize_simps_projections ContractiveHom (toFun → apply)

@[simp] theorem coe_toRingHom (f : R →+*₁ S) : ⇑f.toRingHom = f := rfl

@[simp] theorem toRingHom_inj (f g : R →+*₁ S) : f.toRingHom = g.toRingHom ↔ f = g :=
  ⟨fun h => ext (DFunLike.congr_fun (F := R →+* S) h), fun h => h ▸ rfl⟩

@[simp] theorem coe_ringHom (f : R →+*₁ S) : (f : R →+* S) = f.toRingHom := rfl

@[simp] theorem coe_mk (f : R →+* S) (h) : ⇑(⟨f, h⟩ : R →+*₁ S) = f := rfl

protected theorem map_one (f : R →+*₁ S) : f 1 = 1 := map_one f
protected theorem map_mul (f : R →+*₁ S) (x y : R) : f (x * y) = f x * f y := map_mul ..
protected theorem map_zero (f : R →+*₁ S) : f 0 = 0 := map_zero f
protected theorem map_add (f : R →+*₁ S) (x y : R) : f (x + y) = f x + f y := map_add ..
protected theorem map_neg (f : R →+*₁ S) (x : R) : f (-x) = - f x := map_neg ..
protected theorem map_sub (f : R →+*₁ S) (x y : R) : f (x - y) = f x - f y := map_sub ..
protected theorem map_pow (f : R →+*₁ S) (x : R) (n : ℕ) : f (x ^ n) = f x ^ n := map_pow ..

/-- Identity homomorphism. -/
protected def id (R : Type*) [SeminormedRing R] : R →+*₁ R :=
  ⟨.id _, fun _ => le_rfl⟩

/-- Composition of contractive ring homomorphisms. -/
def comp (g : S →+*₁ T) (f : R →+*₁ S) : R →+*₁ T :=
  ⟨g.toRingHom.comp f.toRingHom, fun x => (g.norm_le _).trans (f.norm_le x)⟩

@[simp] theorem id_apply (x : R) : ContractiveHom.id R x = x := rfl

@[simp] theorem comp_apply (g : S →+*₁ T) (f : R →+*₁ S) (x : R) :
    g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : R →+*₁ S) : f.comp (.id R) = f := rfl

@[simp] theorem id_comp (f : R →+*₁ S) : (ContractiveHom.id S).comp f = f := rfl

theorem comp_assoc (h : T →+*₁ U) (g : S →+*₁ T) (f : R →+*₁ S) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- An isometric ring homomorphism is contractive. -/
def ofIsometry (f : R →+* S) (h : Isometry f) : R →+*₁ S :=
  ⟨f, fun x => le_of_eq (by simpa using h.dist_eq x 0)⟩

@[simp] theorem coe_ofIsometry (f : R →+* S) (h : Isometry f) :
    ⇑(ofIsometry f h) = f := rfl

/-- Inclusion of a subring. -/
def subtype {s : Type*} [SetLike s R] [SubringClass s R] (S : s) : S →+*₁ R :=
  ⟨SubringClass.subtype S, fun _ => le_rfl⟩

@[simp] theorem subtype_apply {s : Type*} [SetLike s R] [SubringClass s R]
    (S : s) (x : S) : subtype S x = x := rfl

/-- Restriction of codomain. -/
def codRestrict {s : Type*} [SetLike s S] [SubringClass s S]
    (f : R →+*₁ S) (T : s) (h : ∀ x, f x ∈ T) : R →+*₁ T :=
  ⟨f.toRingHom.codRestrict T h, fun x => f.norm_le x⟩

@[simp] theorem codRestrict_apply {s : Type*} [SetLike s S] [SubringClass s S]
    (f : R →+*₁ S) (T : s) (h : ∀ x, f x ∈ T) (x : R) :
    (f.codRestrict T h x : S) = f x := rfl

variable {K A : Type*} [NormedField K] [SeminormedCommRing A]

/--
Algebra structure defined by a contractive homomorphism (commutative target).
Definitionally, scalar multiplication is multiplication by the image.
-/
abbrev toNormedAlgebra (f : K →+*₁ A) : NormedAlgebra K A where
  toAlgebra := f.toRingHom.toAlgebra
  norm_smul_le k x := (norm_mul_le (f k) x).trans
    (mul_le_mul_of_nonneg_right (f.norm_le k) (norm_nonneg x))

theorem isometry [NormOneClass S] (f : K →+*₁ S) : Isometry f := by
  refine (AddMonoidHomClass.isometry_iff_norm f).mpr fun x => ?_
  refine le_antisymm (f.norm_le x) ?_
  by_cases hx : x = 0
  · simp [hx]
  · have h := (norm_mul_le (f x) (f x⁻¹)).trans
      (mul_le_mul_of_nonneg_left (f.norm_le x⁻¹) (norm_nonneg _))
    rw [← map_mul, mul_inv_cancel₀ hx, map_one, norm_one, norm_inv, ← div_eq_mul_inv] at h
    exact (one_le_div (norm_pos_iff.mpr hx)).mp h

theorem norm_map [NormOneClass S] (f : K →+*₁ S) (x : K) : ‖f x‖ = ‖x‖ := by
  simpa using f.isometry.dist_eq x 0

theorem injective [NormOneClass S] (f : K →+*₁ S) : Function.Injective f :=
  f.isometry.injective

/-- Canonical algebra map as a contractive homomorphism. -/
protected def algebraMap (K S : Type*) [NormedField K] [SeminormedRing S]
    [NormedAlgebra K S] [NormOneLeOne S] : K →+*₁ S :=
  ⟨algebraMap K S, fun x => by
    rw [norm_algebraMap]
    exact mul_le_of_le_one_right (norm_nonneg x) norm_one_le⟩

@[simp] theorem algebraMap_apply [NormedAlgebra K S] [NormOneLeOne S] (x : K) :
    ContractiveHom.algebraMap K S x = algebraMap K S x := rfl

end ContractiveHom

end OAI.Analysis.Nonarchimedean

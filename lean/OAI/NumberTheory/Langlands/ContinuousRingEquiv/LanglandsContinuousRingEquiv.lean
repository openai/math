module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Bundled topological ring isomorphisms
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Ring equivalence that is also a homeomorphism. -/
structure ContinuousRingEquiv (R S : Type*) [Semiring R] [Semiring S]
    [TopologicalSpace R] [TopologicalSpace S] extends R ≃+* S, R ≃ₜ S

namespace ContinuousRingEquiv

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
  [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T]

lemma toRingEquiv_injective :
    Function.Injective (toRingEquiv : ContinuousRingEquiv R S → (R ≃+* S)) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : EquivLike (ContinuousRingEquiv R S) R S where
  coe e := e.toRingEquiv
  inv e := e.toRingEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toRingEquiv_injective (DFunLike.coe_injective h)

instance : RingEquivClass (ContinuousRingEquiv R S) R S where
  map_mul e := e.map_mul'
  map_add e := e.map_add'

instance : HomeomorphClass (ContinuousRingEquiv R S) R S where
  map_continuous e := e.continuous_toFun
  inv_continuous e := e.continuous_invFun

@[ext]
lemma ext {e e' : ContinuousRingEquiv R S} (h : ∀ x, e x = e' x) : e = e' :=
  DFunLike.ext _ _ h

variable (e : ContinuousRingEquiv R S)

lemma continuous : Continuous e := e.continuous_toFun

lemma injective : Function.Injective e := e.toRingEquiv.injective
lemma surjective : Function.Surjective e := e.toRingEquiv.surjective
lemma bijective : Function.Bijective e := e.toRingEquiv.bijective

@[simp] lemma coe_toRingEquiv : ⇑e.toRingEquiv = e := rfl
@[simp] lemma coe_toHomeomorph : ⇑e.toHomeomorph = e := rfl
@[simp] lemma coe_mk (e : R ≃+* S) (h₁ h₂) : ⇑(mk e h₁ h₂) = e := rfl

variable (R) in
/-- Identity. -/
def refl : ContinuousRingEquiv R R :=
  ⟨RingEquiv.refl R, continuous_id, continuous_id⟩

@[simp] lemma refl_apply (x : R) : refl R x = x := rfl

/-- Inverse equivalence. -/
def symm : ContinuousRingEquiv S R :=
  ⟨e.toRingEquiv.symm, e.continuous_invFun, e.continuous_toFun⟩

@[simp] lemma symm_apply_apply (x : R) : e.symm (e x) = x := e.left_inv x
@[simp] lemma apply_symm_apply (x : S) : e (e.symm x) = x := e.right_inv x
@[simp] lemma symm_symm : e.symm.symm = e := rfl

@[simp] lemma symm_refl : (refl R).symm = refl R := rfl

@[simp] lemma coe_symm_toRingEquiv : ⇑e.toRingEquiv.symm = e.symm := rfl
@[simp] lemma coe_symm_toHomeomorph : ⇑e.toHomeomorph.symm = e.symm := rfl

/-- Compose two equivalences. -/
def trans (f : ContinuousRingEquiv S T) : ContinuousRingEquiv R T :=
  ⟨e.toRingEquiv.trans f.toRingEquiv, f.continuous.comp e.continuous,
    e.symm.continuous.comp f.symm.continuous⟩

@[simp] lemma trans_apply (f : ContinuousRingEquiv S T) (x : R) :
    e.trans f x = f (e x) := rfl

@[simp] lemma symm_trans (f : ContinuousRingEquiv S T) :
    (e.trans f).symm = f.symm.trans e.symm := rfl

@[simp] lemma refl_trans : (refl R).trans e = e := rfl
@[simp] lemma trans_refl : e.trans (refl S) = e := rfl

@[simp] lemma self_trans_symm : e.trans e.symm = refl R :=
  ext fun x => e.symm_apply_apply x
@[simp] lemma symm_trans_self : e.symm.trans e = refl S :=
  ext fun x => e.apply_symm_apply x

/-- Underlying additive equivalence. -/
def add : R ≃ₜ+ S := ⟨e.toAddEquiv, e.continuous, e.symm.continuous⟩

@[simp] lemma coe_add : ⇑e.add = e := rfl
@[simp] lemma coe_symm_add : ⇑e.add.symm = e.symm := rfl

/-- Induced equivalence of unit groups. -/
def units : Rˣ ≃ₜ* Sˣ :=
  ⟨Units.mapEquiv e.toMulEquiv, Continuous.units_map _ e.continuous,
    Continuous.units_map _ e.symm.continuous⟩

@[simp] lemma val_units (a : Rˣ) : (e.units a).val = e a.val := rfl

@[simp] lemma symm_units : e.units.symm = e.symm.units := rfl

@[simp] lemma units_refl_apply (a : Rˣ) : (refl R).units a = a := rfl
@[simp] lemma units_trans_apply (f : ContinuousRingEquiv S T) (a : Rˣ) :
    (e.trans f).units a = f.units (e.units a) := rfl

@[simp] lemma units_symm_units (a : Rˣ) : e.symm.units (e.units a) = a :=
  Units.ext (e.symm_apply_apply _)

@[simp] lemma units_units_symm (a : Sˣ) : e.units (e.symm.units a) = a :=
  Units.ext (e.apply_symm_apply _)

end ContinuousRingEquiv

end OAI.NumberTheory.Langlands

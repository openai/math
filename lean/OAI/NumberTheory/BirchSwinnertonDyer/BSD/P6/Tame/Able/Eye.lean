module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RR

/-!
# Evaluation from the local ring
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier

attribute [local instance] integral_curve proper_curve smooth_dim_curve
variable {K : Type} [Field K] {X : Sch K} [X.IsCurve]

abbrev Port (x : X.pts K) := X.stalk (X.support x)

def down (x : X.pts K) : Port x →+* K :=
  (exists_map_localPt_of_eq (x := x) rfl).choose

abbrev up (x : X.pts K) : Port x →ₐ[K] X.ff := X.stalkFF _

omit [X.IsCurve] in
lemma down_comp (x : X.pts K) : (down x).comp (algebraMap K _) = algebraMap K K :=
  (exists_map_localPt_of_eq (x := x) rfl).choose_spec.choose

omit [X.IsCurve] in
lemma down_alg (x : X.pts K) (a : K) : down x (algebraMap _ _ a) = a :=
  DFunLike.congr_fun (down_comp x) a

omit [X.IsCurve] in
lemma map_down (x : X.pts K) : X.map (down x) (down_comp x) (X.localPt _) = x :=
  (exists_map_localPt_of_eq (x := x) rfl).choose_spec.choose_spec.1

instance (x : X.pts K) : IsLocalHom (down x) :=
  (exists_map_localPt_of_eq (x := x) rfl).choose_spec.choose_spec.2

def Reads (f : X.ffˣ) (x : X.pts K) (a : K) : Prop :=
  ∃ u : Port x, up x u = f.val ∧ down x u = a

namespace Reads

variable {f g : X.ffˣ} {x : X.pts K} {a b : K}

lemma scalar (h : f.val = algebraMap _ _ a) : Reads f x a :=
  ⟨_, ((up x).commutes _).trans h.symm, down_alg _ _⟩

lemma mul : Reads f x a → Reads g x b → Reads (f*g) x (a*b)
  | ⟨u,hu,h⟩, ⟨v,hv,k⟩ => ⟨u*v, by rw [map_mul,hu,hv];rfl, by rw [map_mul,h,k]⟩

lemma uniq : Reads f x a → Reads f x b → a = b
  | ⟨_,hu,h⟩,⟨_,hv,k⟩ => h.symm.trans ((congrArg _ (X.stalkFF_injective _ (hu.trans hv.symm))).trans k)

lemma dry (h : Reads f x a) : (principal f).coeff x = 0 ↔ a ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [coeff_eq_zero,principal_apply, eqn_regular_zero_iff _ hu, ← isUnit_map_iff (down x),
    isUnit_iff_ne_zero]

lemma inv (h : Reads f x a) (ha : a ≠ 0) : Reads f⁻¹ x a⁻¹ := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,rfl⟩ := (isUnit_map_iff (down x) u).mp (isUnit_iff_ne_zero.mpr ha)
  refine ⟨(v⁻¹).val, ?_, ?_⟩
  · apply (mul_left_inj' f.ne_zero).mp
    nth_rw 1 [←hu]
    rw [← map_mul, ← Units.val_mul,inv_mul_cancel,Units.val_one,map_one]
    simp
  · exact eq_inv_of_mul_eq_one_left (by rw [←map_mul];simp)

end Reads

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

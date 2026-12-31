module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.Flat.TorsionFree

/-! Purity lemma for arrow faithfulness; same idea as end of price:thm:gluing.
We apply the equational criterion for vanishing in tensor product after
passing to image under "act on the unit coupon", a flat module.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Exchange

open Function TensorProduct
section
variable {R M N L : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [Module.IsTorsionFree R L]

private theorem collapse (x : M) (y : L) (h : x ⊗ₜ[R] y = 0) :
    ∃ r : R, ∃ y', y = r • y' ∧ r • x = 0 := by
  have : Module.Flat R L := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    infer_instance
  obtain ⟨k, a, z, e, e'⟩ := vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
    (m := fun _ : Unit => x) (n := fun _ => y)
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _))
    (by simpa using h)
  simp only [Fintype.sum_unique] at e'
  simp only at e
  rw [e ()]
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction with
  | empty => exact ⟨0, 0, by simp, zero_smul _ _⟩
  | @insert j s hj ih =>
    obtain ⟨r, z', e, h'⟩ := ih
    rw [Finset.sum_insert hj, e]
    rcases ValuationRing.dvd_total (a () j) r with ⟨c, rfl⟩ | ⟨c, hc⟩
    · exact ⟨_, z j + c • z', by rw [mul_smul, smul_add], e' j⟩
    · exact ⟨_, c • z j + z', by rw [hc, mul_smul, smul_add], h'⟩

private theorem pure_right (y : N) (f : N →ₗ[R] L)
    (prim : ∀ (r : R) (z : N), f y = r • f z → IsUnit r) :
    Injective (fun x : M => x ⊗ₜ[R] y) := by
  intro u v e
  apply sub_eq_zero.mp
  have zero : (u - v) ⊗ₜ[R] y = 0 := by rw [sub_tmul]; exact sub_eq_zero.mpr e
  replace zero := congrArg (LinearMap.lTensor M f.rangeRestrict) zero
  rw [LinearMap.lTensor_tmul, map_zero] at zero
  obtain ⟨r, z', h, e⟩ := collapse _ _ zero
  obtain ⟨z, rfl⟩ := f.surjective_rangeRestrict z'
  exact (prim r z (congrArg Subtype.val h)).smul_eq_zero.mp e

end

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
  (C : Room k s) (M : Type) [AddCommGroup M] [Module (o k) M]

private theorem divides (a b : o k) (h : ‖b.val‖ ≤ ‖a.val‖) : a ∣ b := by
  by_cases ha : a.val = 0
  · rw [ha, norm_zero] at h
    rw [show b = 0 from Subtype.ext (norm_le_zero_iff.mp h)]
    exact dvd_zero _
  have : ‖b.val / a.val‖ ≤ 1 := by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ha)).mpr h
  exact ⟨⟨_, this⟩, Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

private theorem vr : ValuationRing (o k) where
  cond' := by
    intro a b
    rcases le_total ‖b.val‖ ‖a.val‖ with h | h
    · exact (divides _ _ h).imp fun _ e => .inl e.symm
    · exact (divides _ _ h).imp fun _ e => .inr e.symm

public theorem injective_tmul_e (i : s) :
    Injective (fun x : M => x ⊗ₜ[o k] (C.S i).e) := by
  let : ValuationRing (o k) := vr
  let : Module.IsTorsionFree (o k) C.V := Module.IsTorsionFree.trans k
  let f : (C.S i).R →ₗ[o k] C.V :=
    { toFun := fun a => C.act i a C.u
      map_add' := by intros; simp
      map_smul' := by intros; rw [LinearMap.map_smulₛₗ]; rfl }
  refine pure_right _ f (fun r z h => isUnit_of_dvd_one (divides _ _ ?_))
  change C.act i (C.S i).e C.u = r.val • (C.act i z C.u) at h
  rw [C.valid.eu] at h
  calc ‖(1:k)‖ = C.charge.h C.u := by rw [norm_one, C.charge.unit]
    _ = ‖r.val‖ * C.charge.h (C.act i z C.u) := (congrArg _ h).trans (C.ground ..)
    _ ≤ ‖r.val‖ :=
      mul_le_of_le_one_right (norm_nonneg _) ((C.charge.act ..).trans C.charge.unit.le)

public theorem injective_e_tmul (i : s) :
    Injective (fun x : M => (C.S i).e ⊗ₜ[o k] x) := by
  intro x y h
  exact injective_tmul_e C M i (congrArg (TensorProduct.comm (o k) _ M) h)

private theorem u_ne : C.u ≠ 0 := by
  intro h
  have := C.charge.unit
  rw [h, C.charge.zero] at this
  exact zero_ne_one this

variable (V : Type) [AddCommGroup V] [Module k V]

public theorem injective_tmul_u :
    Injective (fun x : V => x ⊗ₜ[k] C.u) := by
  refine pure_right C.u (.id : C.V →ₗ[k] C.V) (fun r z h => isUnit_iff_ne_zero.mpr ?_)
  rintro rfl
  rw [zero_smul] at h
  exact u_ne C h

public theorem injective_u_tmul :
    Injective (fun x : V => C.u ⊗ₜ[k] x) :=
  fun _ _ h => injective_tmul_u C V (congrArg (TensorProduct.comm k _ V) h)

end OAI.NumberTheory.Langlands.BlochKato.Price.Exchange

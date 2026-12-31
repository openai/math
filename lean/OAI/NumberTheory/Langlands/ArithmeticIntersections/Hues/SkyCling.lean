module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Overcast
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Cement
import Mathlib.RingTheory.WittVector.Complete

/-!
# Length compatibility of the complete-field realization.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]
variable {d : Disk (Tilt p (Cp p))} (b : Basin (Fog d))

namespace Basin

open ArithmeticGeometry.Langlands

instance : CharP b.L p :=
  CharP.of_ringHom_of_ne_zero b.field.i _ (Fact.out : p.Prime).ne_zero

instance : PerfectRing (unitBall b.L) p := by
  refine ⟨frobenius_inj _ p, fun a ↦ ?_⟩
  obtain ⟨x,e⟩ := IsAlgClosed.exists_pow_nat_eq a.val (Fact.out : p.Prime).pos
  have hx : ‖x‖ ≤ 1 := by
    by_contra! h
    have ht := one_lt_pow₀ h (Fact.out : p.Prime).ne_zero
    rw [← norm_pow, e] at ht
    exact ht.not_ge a.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

lemma value_base (a : A) : tinVal p (algebraMap A b.Sky a) = boxVal p a := by
  rw [← b.high.commutes, value_high]
  exact (hazeAdhere d).base _

lemma cling : Cling p (tinVal p : b.Sky → ℝ≥0∞) := by
  refine ⟨⟨tinGrav p b.L, b.value_base⟩, fun r ↦ ?_⟩
  apply BoxRegularMod.swap _ (IsRegular.of_ne_zero (WittVector.p_nonzero p _))
  intro x hx
  rw [tinP_dvd, WittVector.mul_coeff_zero] at hx
  rw [tinP_dvd]
  refine (mul_eq_zero.mp hx).resolve_left (fun he ↦ ?_)
  have h := b.value_base (boxBracket p r)
  rw [tinVal, he, norm_zero, ite_eq_left rfl, boxVal_boxBracket] at h
  exact ENNReal.ofReal_ne_top h.symm

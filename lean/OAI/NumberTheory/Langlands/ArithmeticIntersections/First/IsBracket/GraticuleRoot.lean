module

import Mathlib.Algebra.Module.LocalizedModule.Away
public import OAI.NumberTheory.Langlands.Digit.LocBasic

/-!
# Choice of roots: depth shifts by arbitrary Teichmüller scales

Alternative brackets for the same depth are associates, so they yield
exactly the same bracket ideals and scalar shifts (both signs).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit

/-- A Teichmüller bracket of depth q log p (not prescribing roots).
For uniformity q clipped at zero. -/
def IsBracket (p : ℕ) [Fact p.Prime] (q : ℚ) (a : AinfC p) : Prop :=
  ∃ x : unitBall (Tilt p (Cp p)), ‖x.val‖ = pRad p ((max q 0 : ℚ) : ℝ) ∧
    a = WittVector.teichmuller p x

namespace IsBracket

variable {p : ℕ} [Fact p.Prime] {q : ℚ} {a : AinfC p}

lemma default : IsBracket p q (boxBracket p q) :=
  ⟨boxTilt p q,Tilt.norm_scale ..,boxBracket_eq ..⟩

private lemma dvd {x y : unitBall (Tilt p (Cp p))}
    (hx : ‖x.val‖ = pRad p ((max q 0 : ℚ) : ℝ))
    (hy : ‖y.val‖ = pRad p ((max q 0 : ℚ) : ℝ)) : x ∣ y := by
  have hp := pRad_pos p ((max q 0 : ℚ) : ℝ)
  have hn : x.val ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hp)
  refine ⟨⟨y.val / x.val, ?_⟩,Subtype.ext (mul_div_cancel₀ _ hn).symm⟩
  rw [mem_unitBall, norm_div, hx, hy, div_self hp.ne']

lemma associated (ha : IsBracket p q a) : Associated a (boxBracket p q) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,e⟩ := (default (p:=p) (q:=q))
  rw [e]
  exact (associated_of_dvd_dvd (dvd hx hy) (dvd hy hx)).map _

variable {M : Type} [AddCommGroup M] [Module (AinfC p) M]

lemma forward (ha : IsBracket p q a) (hq : 0 ≤ q) (U : Raw p M) (x : Loc p M) :
    x ∈ qshift q U ↔ ∃ y ∈ U, a • y = x := by
  constructor
  · obtain ⟨c,e⟩ := ha.associated.dvd
    rintro ⟨y,hy,rfl⟩
    rw [qmul_of_nonneg hq, e, mul_smul]
    exact ⟨_, U.smul_mem c hy, rfl⟩
  · obtain ⟨c,rfl⟩ := ha.associated.symm.dvd
    rintro ⟨y,hy,rfl⟩
    exact ⟨_, U.smul_mem c hy, by rw [qmul_of_nonneg hq, smul_smul]⟩

lemma backward (ha : IsBracket p q a) (hq : 0 ≤ q) (U : Raw p M) (x : Loc p M) :
    x ∈ qshift (-q) U ↔ a • x ∈ U := by
  rw [mem_qshift, neg_neg, qmul_of_nonneg hq]
  constructor
  · obtain ⟨c,rfl⟩ := ha.associated.symm.dvd
    rw [mul_comm _ c,mul_smul]
    exact U.smul_mem c
  · obtain ⟨c,e⟩ := ha.associated.dvd
    rw [e,mul_comm _ c,mul_smul]
    exact U.smul_mem c

lemma located (ha : IsBracket p 1 a) :
    IsLocalizedModule (Submonoid.powers a) (inc p M) := by
  apply (IsLocalizedModule.Away.iff_of_associated (f := inc p M) ha.associated).mpr
  exact (inferInstance : IsLocalizedModule (denoms p) (inc p M))

end IsBracket
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

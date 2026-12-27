module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Characters

/-!
# Minimality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open Common

open WeierstrassCurve

variable (d : ℤ) (p : ℕ) [Fact p.Prime]

private lemma test (W : WeierstrassCurve ℤ_[p])
    [h : (W.baseChange ℚ_[p]).IsElliptic]
    (t : ∀ (x : ℤ_[p]) (V : WeierstrassCurve ℤ_[p]) (c : VariableChange ℚ_[p]),
      W.Δ = (p*x)^12 * V.Δ → c • W.baseChange ℚ_[p] = V.baseChange ℚ_[p] → False) :
    (W.baseChange ℚ_[p]).IsMinimal ℤ_[p] := by
  rw [Comparator.Elliptic.minimal_iff]
  refine ⟨⟨W, rfl⟩, ?_⟩
  intro c hc
  let u : ℚ_[p] := c.u
  suffices 1 ≤ ‖u‖ by exact ⟨⟨u⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ this⟩, rfl⟩
  by_contra! hu
  obtain ⟨V,hV⟩ := hc.integral
  unfold baseChange at hV
  let z : ℤ_[p] := ⟨u,hu.le⟩
  obtain ⟨x,hx⟩ := (PadicInt.norm_lt_one_iff_dvd z).mp hu
  let i := algebraMap ℤ_[p] ℚ_[p]
  have iz : i z = c.u := rfl
  refine t x V c ?_ hV
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [← hx,map_mul,map_pow,iz,
    ← map_Δ, ← map_Δ,←hV,variableChange_Δ,←mul_assoc,←mul_pow]
  simp

private lemma only (h : (p:ℤ)^12 ∣ (model d ℤ).Δ) : d = -4 ∧ p = 2 := by
  have l : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [Δ_model] at h
  have b : p < 4 := by
    by_contra! h'
    have hp : (4 : ℤ)^12 ≤ (p:ℤ)^12 :=
      pow_le_pow_left₀ (by decide) (by exact_mod_cast h') _
    refine (hp.trans (Int.le_of_dvd ?_ h)).not_gt ?_ <;> split_ifs <;> decide
  interval_cases p <;> split_ifs at h <;> norm_num at h
  exact ⟨by assumption,rfl⟩

theorem minimal_local : (model d ℚ_[p]).IsMinimal ℤ_[p] := by
  let V := model d ℤ_[p]
  have e : V.baseChange ℚ_[p] = model d ℚ_[p] := map_model d _
  rw [← e]
  have : (V.baseChange ℚ_[p]).IsElliptic := by rw [e]; infer_instance
  apply test
  intro x W c h he
  obtain ⟨rfl,rfl⟩ := only d p (by
    rw [← PadicInt.pow_p_dvd_int_iff]
    have eq : ((model d ℤ).Δ : ℤ_[p]) = V.Δ := by
      change (Int.castRingHom ℤ_[p]) _ = _
      rw [← map_Δ,map_model]
    rw [eq,h,mul_pow,mul_assoc]; exact dvd_mul_right ..)
  have w : (389 : ℤ_[2]) = x^12 * W.Δ := by
    rw [Δ_model, _root_.ite_eq_right (by decide), _root_.ite_eq_left rfl, Nat.cast_ofNat, mul_pow, mul_assoc,
      mul_comm 389] at h
    exact mul_left_cancel₀ (by norm_num) h
  have u : IsUnit (389 : ℤ_[2]) := by
    rw [← Int.cast_ofNat, PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
    exact ⟨1, -194, by decide⟩
  rw [w, IsUnit.mul_iff] at u
  have : W.IsElliptic := ⟨u.2⟩
  let q : Nat.Primes := ⟨2, by decide⟩
  have ed := degree_two_of_good _ q (goodE q (by decide))
  have f := degree_two_of_good (-4) q (good_of_change _ _ W c (by rwa [← e]))
  have z := geometricTwist₁.ram primitive₁ (q := q) (by decide) ed
  exact absurd (f.symm.trans z) (by decide)

theorem minimal : BSDSpec.Elliptic.Minimal (W d) := by
  intro q
  have : Fact q.val.Prime := ⟨q.prop⟩
  change ((model d ℚ).map (algebraMap ℚ ℚ_[q])).IsMinimal _
  rw [map_model]
  exact minimal_local ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

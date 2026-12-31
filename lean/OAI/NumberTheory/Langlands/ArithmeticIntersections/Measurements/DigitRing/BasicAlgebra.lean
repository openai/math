module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI

/-!
# Basic digit algebra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped ENNReal

namespace DigitRing

open ArithmeticGeometry.Langlands

/-- Useful for testing a depth inequality at all rational bracket depths. -/
lemma depth_order (p : ℕ) [Fact p.Prime] {x y : ℝ≥0∞}
    (h : ∀ r : ℚ, ENNReal.ofReal (r * Real.log p) < x →
      ENNReal.ofReal (r * Real.log p) ≤ y) : x ≤ y := by
  by_contra! hy
  have hp : 0 < Real.log p := Real.log_pos <| by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨s,-,hys,hsx⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  obtain ⟨t,-,hst,htx⟩ := ENNReal.lt_iff_exists_real_btwn.mp hsx
  have hst' : s < t := lt_of_not_ge (fun e => hst.not_ge (ENNReal.ofReal_le_ofReal e))
  obtain ⟨r,hsr,hrt⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr hst')
  exact hys.not_ge <|
    (ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hp).mp hsr).le).trans <|
      h r <| (ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hp).mp hrt).le).trans_lt htx

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable [Laws p A]

local notation "R" => DigitRing p A

section Algebra

lemma isIdempotentElem_idem {x : A} (hx : IsIdempotentElem x) :
    IsIdempotentElem (idem p x) := by
  apply ghost_ext
  intro i
  rw [map_mul, ghost_idem i hx]
  exact hx

lemma phi_zpow_idem (i : ℤ) {x : A} (hx : IsIdempotentElem x) :
    (phi ^ i) (idem p x) = idem p x :=
  ghost_ext fun _ => by rw [ghost_phi_zpow, ghost_idem _ hx, ghost_idem _ hx]

@[simp]
lemma idem_zero : idem p (0 : A) = 0 :=
  ghost_ext fun _ => by rw [map_zero, ghost_idem _ IsIdempotentElem.zero]

@[simp]
lemma idem_one : idem p (1 : A) = 1 :=
  ghost_ext fun _ => by rw [map_one, ghost_idem _ IsIdempotentElem.one]

lemma theta_idem {x : A} (hx : IsIdempotentElem x) :
    theta (idem p x) = x := by
  rw [← ghost_zero, ghost_idem _ hx]

lemma theta_algebraMap (x : AinfC p) :
    theta (algebraMap _ R x) =
      algebraMap (Cp p) A (Ainf.theta p (Cp p) x) := by
  rw [← ghost_zero, ghost_algebraMap, Ainf.thetaIterate_zero]

lemma phi_padics (i : ℤ) (x : ℤ_[p]) :
    (phi ^ i) (algebraMap _ R x) = algebraMap _ R x := by
  rw [IsScalarTower.algebraMap_apply _ (AinfC p) R, phi_algebraMap, boxPhi_algebraMap]

lemma p_regular : IsRegular (p : R) := by
  have hp : IsUnit (p : A) := by
    rw [← map_natCast (algebraMap (Cp p) A)]
    exact (isUnit_iff_ne_zero.mpr <| by exact_mod_cast (Fact.out : p.Prime).ne_zero).map _
  have h : IsLeftRegular (p : R) := by
    intro x y hxy
    refine ghost_ext fun i => hp.mul_right_inj.mp ?_
    rw [← map_natCast (ghost (A := A) (p := p) i), ← map_mul, ← map_mul]
    exact congrArg _ hxy
  exact ⟨h, fun x y hxy => h <| by simpa only [mul_comm (p : R)] using hxy⟩

end Algebra

section Depth

variable (k : ℕ)

@[simp] lemma depth_zero : depth k (0 : R) = ∞ :=
  (depth_eq_top ..).mpr (dvd_zero _)

@[simp] lemma depth_zero_left (x : R) : depth 0 x = ∞ :=
  (depth_eq_top ..).mpr (by simp)

lemma depth_mono_dvd {x y : R} (h : x ∣ y) : depth k x ≤ depth k y := by
  obtain ⟨z,rfl⟩ := h
  exact le_self_add.trans (depth_mul k x z)

@[simp] lemma depth_neg (x : R) : depth k (-x) = depth k x :=
  le_antisymm (depth_mono_dvd k (by simp)) (depth_mono_dvd k (by simp))

lemma depth_sub (x y : R) :
    min (depth k x) (depth k y) ≤ depth k (x-y) := by
  rw [sub_eq_add_neg]
  simpa only [depth_neg] using depth_add k x (-y)

lemma le_depth_sum {ι : Type*} {s : Finset ι} {x : ι → R} {b : ℝ≥0∞}
    (h : ∀ i ∈ s, b ≤ depth k (x i)) : b ≤ depth k (∑ i ∈ s, x i) :=
  s.sum_induction _ _ (fun _ _ hx hy => (le_min hx hy).trans (depth_add ..)) (by simp) h

lemma depth_congr {x y : R} (h : (p : R)^k ∣ x-y) :
    depth k x = depth k y := by
  have ht := (depth_eq_top ..).mpr h
  have h' := depth_sub k x (x-y)
  have h'' := depth_add k (x-y) y
  rw [ht, min_eq_left le_top, sub_sub_cancel] at h'
  rw [ht, min_eq_right le_top, sub_add_cancel] at h''
  exact le_antisymm h' h''

/-- Any scalar-linear map preserves grades up to each finite digit level. -/
lemma depth_map_le (f : R →ₗ[AinfC p] R) (x : R) :
    depth k x ≤ depth k (f x) := by
  refine depth_order p fun r hr => ?_
  have hx := (depth_rect ..).mp hr.le
  rw [depth_rect]
  let I := boxRect p k r
  let J := (I.map (algebraMap _ R)).restrictScalars (AinfC p)
  have aux : (J.map f) ≤ J := by
    rw [show J = _ from (Ideal.smul_top_eq_map I).symm, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact aux ⟨_,hx,rfl⟩

end Depth

namespace Residue

lemma p_regular : IsRegular (p : Residue p A) := by
  have h : IsLeftRegular (p : Residue p A) := by
    intro x y hxy
    rw [← sub_eq_zero]
    obtain ⟨z,hz⟩ := residue_surjective (x-y)
    rw [← hz, residue_eq_zero]
    intro k
    rw [← depth_p_mul]
    have : residue ((p : R) * z) = 0 := by rw [map_mul, map_natCast, hz, mul_sub, sub_eq_zero]; exact hxy
    exact (residue_eq_zero _).mp this _
  exact ⟨h, fun x y hxy => h <| by simpa only [mul_comm (p : Residue p A)] using hxy⟩

lemma p_radical : IsRadical (p : Residue p A) := by
  rw [isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
  intro z hz
  obtain ⟨x,rfl⟩ := residue_surjective z
  rw [← pow_one (p : Residue p A), dvd_residue]
  have d : depth 1 (phi x) = depth 1 (x^p) :=
    depth_congr 1 (by simpa only [pow_one] using phi_mod x)
  have t : (p : Residue p A)^1 ∣ residue (x^p) := by rwa [pow_one,map_pow]
  have u := (dvd_residue ..).mp t
  rw [← d, ← zpow_one phi, depth_phi_zpow] at u
  exact pos_of_mul_pos_right u bot_le

end Residue
end DigitRing
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

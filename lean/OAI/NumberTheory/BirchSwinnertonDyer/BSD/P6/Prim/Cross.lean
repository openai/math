module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vane

/-!
# Cross coordinates
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open Nat (Primes)

variable [Palette]

open Complex (I)
open scoped ComplexConjugate
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open _root_.Matrix Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

def orientation : ℤ := refE.brace ((alpha ℤ).symm 1) ((alpha ℤ).symm gI)

theorem brace_symm (z w : Gauss R) :
    refE.brace ((alpha R).symm z) ((alpha R).symm w) =
      orientation * (z.re * w.im - z.im * w.re) := by
  have h : refE.brace ((alpha R).symm 1) ((alpha R).symm gI) = orientation := by
    change _ = (Int.castRingHom R) (refE.brace _ _)
    rw [EC.map_brace, ← alpha_symm_map, ← alpha_symm_map, map_one (gMap _), gMap_gI]
  conv_lhs =>
    rw [← re_add_im_gI z, ← re_add_im_gI w]
  simp only [map_add, map_smul, EC.brace_add_left, EC.brace_add_right,
    EC.brace_smul_left, EC.brace_smul_right, EC.brace_self]
  rw [refE.brace_comm ((alpha R).symm gI), h]
  ring

theorem orientation_sq : orientation ^ 2 = 1 := by
  obtain ⟨v, hv⟩ := refE.exists_vane (Or.inl rfl)
  obtain ⟨w, hw⟩ := hv.pair
  obtain ⟨z, rfl⟩ := (alpha ℤ).symm.surjective v
  obtain ⟨x, rfl⟩ := (alpha ℤ).symm.surjective w
  rw [brace_symm, Int.cast_id] at hw
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨_, hw.symm⟩) with h|h <;> simp [h]

private theorem orient_sq (R : Type*) [CommRing R] : (orientation : R) ^ 2 = 1 := by
  rw [← Int.cast_pow, orientation_sq, Int.cast_one]

private def j (z : Gauss R) := (orientation:Gauss R) * star z

private theorem j_involutive (z : Gauss R) : j (j z) = z := by
  rw [j, j, star_mul', star_intCast, star_star, ← mul_assoc, ← sq, orient_sq, one_mul]

private def je : Gauss R ≃ₗ[R] Gauss R where
  toFun := j
  invFun := j
  left_inv := j_involutive
  right_inv := j_involutive
  map_add' _ _ := by simp [j, mul_add]
  map_smul' _ _ := by ext <;> simp [j] <;> ring

variable (R) in
def cross : Gauss R ≃ₗ[R] (refE.cofShape → R) := je.trans (alpha R).symm

theorem cross_def (z : Gauss R) :
    cross R z = (alpha R).symm ((orientation:Gauss R) * star z) := by rfl

theorem alpha_cross (z : Gauss R) :
    alpha R (cross R z) = (orientation:Gauss R) * star z := LinearEquiv.apply_symm_apply ..

theorem cross_map (f : R →+* S) (z : Gauss R) : cross S (gMap f z) = f ∘ cross R z := by
  simp only [cross_def, ← alpha_symm_map, map_mul, map_intCast, gMap_star]

theorem cross_int (z : Gauss ℤ) :
    cross R (gCast R z) = fun i => (cross ℤ z i : R) := cross_map (Int.castRingHom R) z

theorem brace_cross (z : Gauss R) (v : refE.cofShape → R) :
    refE.brace (cross R z) v = (z * alpha R v).im := by
  obtain ⟨w, rfl⟩ := (alpha R).symm.surjective v
  rw [cross_def, brace_symm, LinearEquiv.apply_symm_apply]
  simp
  linear_combination (z.re * w.im + z.im * w.re + (gB:R)*z.im*w.im) * orient_sq R

theorem cross_conj (z : Gauss R) :
    refE.cof.conj.castInt R *ᵥ cross R z = cross R (star z) := by
  apply (alpha R).injective
  rw [alpha_conj, alpha_cross, alpha_cross]
  simp [star_mul']

theorem cross_act (p : Primes) (g : GalAbs ℚ) (z : Gauss ℤ_[p]) :
    refE.cof.act p g *ᵥ cross ℤ_[p] z =
      (beta p g).val.norm • cross ℤ_[p] ((beta p g)⁻¹.val * skew g z) := by
  apply (alpha ℤ_[p]).injective
  rw [alpha_act, map_smul, alpha_cross, alpha_cross,
    Algebra.smul_def, map_mul, map_intCast, skew_star, gN_in, star_mul']
  have e : star (beta p g).val * star (beta p g)⁻¹.val = 1 := by rw [← star_mul']; simp
  linear_combination
    -(orientation:Gauss ℤ_[p]) * (beta p g).val * star (skew g z) * e

def vane (s : ℤ) := (alpha ℤ).symm (gUnit s)

theorem alpha_vane (s : ℤ) : alpha ℤ (vane s) = gUnit s :=
  LinearEquiv.apply_symm_apply ..

theorem vane_spec {s : ℤ} (h : s=1 ∨ s= -1) : refE.Vane s (vane s) where
  sign := h
  «conj» := by
    apply (alpha ℤ).injective
    rw [alpha_conj_int, map_smul, alpha_vane]
    rcases h with rfl|rfl <;> simp
  prim := by
    obtain ⟨z,hz⟩ := gUnit_primitive (R := ℤ) s
    refine ⟨cross ℤ z ᵥ* refE.luff, ?_⟩
    rw [← dotProduct_mulVec, ← EC.brace_int, brace_cross, alpha_vane]
    exact hz

theorem brace_cross_delta (z : Gauss R) (v : refE.cofShape → R) :
    refE.brace (cross R (gDelta * z)) v = gTrace (z * alpha R v) := by
  rw [brace_cross, mul_assoc, im_gDelta_mul]

theorem cross_delta_act (p : Primes) (g : GalAbs ℚ) (z : Gauss ℤ_[p]) :
    refE.cof.act p g *ᵥ cross ℤ_[p] (gDelta * z) =
      (cyc ℚ p g).val • cross ℤ_[p] (gDelta * ((beta p g)⁻¹.val * skew g z)) := by
  rw [cross_act, map_mul (skew g), mul_left_comm, skew_gDelta, smul_mul_assoc, map_zsmul, smul_comm,
    ← det_beta, mul_smul, Int.cast_smul_eq_zsmul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

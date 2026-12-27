module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Frequency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDefs

/-!
# Twisted Weil action

This action fixes the residue Witt constants pointwise.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilGroup

open Common.Hodge
variable {p : Nat.Primes}

/-- Twisted Weil action on A_inf. -/
def hat (g : WeilGroup p) : AInf p ≃+* AInf p :=
  (AInf.phi ^ (-g.deg)).trans (MulSemiringAction.toRingEquiv _ _ (gal g))

/-- Twisted Weil action on the tilt valuation ring. -/
def hatTilt (g : WeilGroup p) : TiltInt p ≃+* TiltInt p :=
  (TiltInt.phi ^ (-g.deg)).trans (MulSemiringAction.toRingEquiv _ _ (gal g))

variable (g f : WeilGroup p)

lemma hat_apply (a : AInf p) : g.hat a = gal g • ((AInf.phi ^ (-g.deg)) a) := by rfl

lemma hatTilt_apply (a : TiltInt p) : g.hatTilt a = gal g • ((TiltInt.phi ^ (-g.deg)) a) := by rfl

lemma hat_teich (a : TiltInt p) :
    g.hat (AInf.teich a) = AInf.teich (g.hatTilt a) := by
  rw [hat_apply, hatTilt_apply, AInf.phi_zpow_teich, AInf.teich_smul]

lemma red_hat (a : AInf p) : AInf.red (g.hat a) = g.hatTilt (AInf.red a) := by
  rw [hat_apply, AInf.red_smul, AInf.red_phi_zpow, hatTilt_apply]

@[simp] lemma hat_mul : (g * f).hat = g.hat * f.hat := by
  ext
  rw [RingAut.mul_apply, hat_apply, hat_apply, hat_apply, deg_mul, map_mul,
    neg_add, zpow_add, RingAut.mul_apply, AInf.phi_zpow_smul, mul_smul]

@[simp] lemma hat_one : (1 : WeilGroup p).hat = 1 := by
  ext; simp [hat_apply]

@[simp] lemma hat_inv : (g⁻¹).hat = g.hat⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← hat_mul, inv_mul_cancel, hat_one]

@[simp] lemma hat_inv_apply (a : AInf p) : g.hat⁻¹ a = g.hat.symm a := by rfl

@[simp] lemma hatTilt_mul : (g * f).hatTilt = g.hatTilt * f.hatTilt := by
  apply RingEquiv.ext; intro a
  obtain ⟨a, rfl⟩ := (AInf.red_surjective p) a
  rw [RingAut.mul_apply, ← red_hat, ← red_hat, ← red_hat, hat_mul, RingAut.mul_apply]

@[simp] lemma hatTilt_one : (1 : WeilGroup p).hatTilt = 1 := by
  apply RingEquiv.ext; intro; simp [hatTilt_apply]

@[simp] lemma hatTilt_inv : (g⁻¹).hatTilt = g.hatTilt⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← hatTilt_mul, inv_mul_cancel, hatTilt_one]

@[simp] lemma hatTilt_inv_apply (a : TiltInt p) : g.hatTilt⁻¹ a = g.hatTilt.symm a := by rfl

@[simp] lemma hat_algebraMap (x : ℤ_[p]) :
    g.hat (algebraMap ℤ_[p] _ x) = algebraMap ℤ_[p] _ x := by
  apply sub_eq_zero.mp
  refine IsHausdorff.haus' (I := Ideal.span {(p : AInf p)}) _ fun n ↦ ?_
  have hd := map_dvd (algebraMap ℤ_[p] (AInf p)) (Ideal.mem_span_singleton.mp (x.appr_spec n))
  rw [map_pow, map_natCast, map_sub, map_natCast] at hd
  have hd' := map_dvd g.hat hd
  rw [map_pow, map_natCast, map_sub, map_natCast] at hd'
  simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using dvd_sub hd' hd

lemma hat_xi (j : ℤ) : g.hat (AInf.xi p j) = gal g • AInf.xi p (j - g.deg) := by
  rw [hat_apply, AInf.phi_zpow_xi, sub_eq_add_neg]

lemma hat_zPow (r : ℚ≥0) :
    g.hat (AInf.zPow p r) = gal g • AInf.zPow p (r * (p : ℚ≥0)^(-g.deg)) := by
  rw [hat_apply, AInf.phi_zpow_zPow]

lemma v_phi {a : TiltInt p} {v : ℝ} (hv : Tilt.v a.val = v) (j : ℤ) :
    Tilt.v ((TiltInt.phi^j) a).val = ↑(v * (p : ℝ)^j) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  induction j using int_induction with
  | h => simp [hv]
  | hs j =>
    rw [ringAut_succ, TiltInt.phi_apply, zpow_add₀ hp, zpow_one, ← mul_assoc, mul_comm _ (p : ℝ),
      ← nsmul_eq_mul, WithTop.coe_nsmul]
    simp only [SubmonoidClass.coe_pow, AddValuation.map_pow]
    exact (nsmul_right_injective p.2.ne_zero).eq_iff.symm

lemma v_hatTilt {a : TiltInt p} {v : ℝ} (hv : Tilt.v a.val = v) :
    Tilt.v (g.hatTilt a).val = ↑(v * (p : ℝ)^(-g.deg)) := by
  rw [hatTilt_apply, TiltInt.coe_smul, ← v_phi hv, valp_eq_valp_iff]
  exact (isometry_smul _ _).norm_map_of_map_zero (smul_zero _) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilGroup

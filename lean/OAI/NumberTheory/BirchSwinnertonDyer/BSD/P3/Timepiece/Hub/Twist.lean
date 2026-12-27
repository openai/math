module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Enamel

/-!
# Weil action with Frobenius scaling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub

open Common.Hodge WeilGroup

variable {p : Nat.Primes}

lemma smul_frobenius_zpow (σ : Gp p) (n : ℤ) (x : Tilt p) :
    σ • (frobeniusEquiv _ p ^ n) x = (frobeniusEquiv _ p ^ n) (σ • x) :=
  ringAut_intertwine _ _ _ (fun _ => smul_pow' ..) _ _

def wind (g : WeilGroup p) : Tilt p ≃+* Tilt p :=
  (MulSemiringAction.toRingEquiv _ _ (gal g)).trans (frobeniusEquiv _ p ^ (-g.deg))

lemma wind_twist (g : WeilGroup p) (x : Tilt p) : wind g x = (enamel p).twist g x := rfl

lemma wind_apply (g : WeilGroup p) (x : Tilt p) :
    wind g x = (frobeniusEquiv _ p ^ (-g.deg)) (gal g • x) := rfl

@[simp] lemma wind_mul (g h : WeilGroup p) : wind (g*h) = wind g * wind h := by
  ext x
  simp only [RingAut.mul_apply, wind_apply, deg_mul, map_mul,
    neg_add, zpow_add, mul_smul, smul_frobenius_zpow]


@[simp] lemma wind_one : wind (1 : WeilGroup p) = 1 := by ext; simp [wind_apply]

@[simp] lemma wind_inv (g : WeilGroup p) : wind g⁻¹ = (wind g)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← wind_mul, inv_mul_cancel, wind_one]

lemma coe_hatTilt (g : WeilGroup p) (x : TiltInt p) :
    (g.hatTilt x).val = wind g x.val := by
  have e (n : ℤ) :
      ((TiltInt.phi ^ n) x).val = (frobeniusEquiv _ p ^ n) x.val :=
    ringAut_intertwine TiltInt.phi (frobeniusEquiv _ p) Subtype.val (fun _ => rfl) n x
  rw [hatTilt_apply, TiltInt.coe_smul, e, smul_frobenius_zpow, wind_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub

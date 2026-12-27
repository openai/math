module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MerGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Thick

/-!
# Evaluation on legs

* `legPlus p i`: A_inf → BDR⁺, the evaluation φ^(-i) at leg i.
* `Mer.eval p i`: Mer → BDR.
* `jetEval i f hp hξ`: BDR⁺ → S, induced by f:A_inf → S with p invertible
  and ξᵢ nilpotent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk

open BSD.Common.Hodge

lemma bdrUnit (p : Nat.Primes) : IsUnit (p : BDRPlus p) := by
  rw [← map_natCast (algebraMap ℚ_[p] (BDRPlus p))]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).map _

variable (p : Nat.Primes)

/-- Evaluation at leg i. -/
def legPlus (i : ℤ) : AInf p →+* BDRPlus p :=
  (algebraMap _ _).comp (AInf.phi ^ (-i)).toRingHom

lemma legPlus_apply (i : ℤ) (a : AInf p) :
    legPlus p i a = algebraMap _ _ ((AInf.phi ^ (-i)) a) := rfl

lemma legPlus_injective (i : ℤ) : Function.Injective (legPlus p i) :=
  (BDRPlus.ainf_injective p).comp (AInf.phi ^ (-i)).injective

lemma legPlus_zero : legPlus p 0 = algebraMap _ _ := RingHom.ext fun a => by
  rw [legPlus_apply, neg_zero, zpow_zero]; rfl

lemma legPlus_smul (i : ℤ) (g : Gp p) (a : AInf p) :
    legPlus p i (g • a) = g • legPlus p i a := by
  rw [legPlus_apply, legPlus_apply, AInf.phi_zpow_smul, BDRPlus.smul_ainf]

lemma legPlus_phi (i j : ℤ) (a : AInf p) :
    legPlus p i ((AInf.phi ^ j) a) = legPlus p (i-j) a := by
  rw [legPlus_apply, legPlus_apply, show -(i-j) = -i + j by omega, zpow_add]; rfl

lemma legPlus_algebraMap (i : ℤ) (c : ℤ_[p]) :
    legPlus p i (algebraMap _ _ c) = algebraMap _ _ c := by
  rw [legPlus_apply, AInf.phi_zpow_algebraMap, ← IsScalarTower.algebraMap_apply]

lemma legPlus_xi (i : ℤ) :
    legPlus p i (AInf.xi p i) = algebraMap _ _ (AInf.xi p 0) := by
  rw [legPlus_apply, AInf.phi_zpow_xi, add_neg_cancel]

lemma legPlus_xi_assoc (i : ℤ) : Associated (legPlus p i (AInf.xi p i)) (BDRPlus.t p) :=
  (legPlus_xi p i).symm ▸ (BDRPlus.t_associated_xi p).symm

lemma legPlus_xi_regular (i : ℤ) : IsRegular (legPlus p i (AInf.xi p i)) := by
  rw [legPlus_xi]
  exact isRegular_iff_ne_zero.mpr (BDRPlus.irreducible_xi p).ne_zero

lemma thick_legPlus (i : ℤ) : Thick p (AInf.xi p i) (legPlus p i) := by
  refine ⟨bdrUnit _, ?_, ?_⟩
  · intro a h
    rw [legPlus_xi, legPlus_apply, ← pow_one (algebraMap _ (BDRPlus p) (AInf.xi p 0)), BDRPlus.xi_pow_dvd, pow_one] at h
    simpa only [AInf.phi_zpow_xi, zero_add, ← RingAut.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, RingAut.one_apply] using map_dvd (AInf.phi^i) h
  · intro b
    obtain ⟨m,a,h⟩ := BDRPlus.approx b 1
    refine ⟨m,(AInf.phi^i) a, ?_⟩
    rw [legPlus_xi, legPlus_phi, sub_self, legPlus_zero]
    rwa [pow_one] at h

lemma θ_legPlus (i : ℤ) (a : AInf p) :
    BDRPlus.θ (legPlus p i a) = (AInf.leg i a).val := by
  rw [legPlus_apply, AInf.leg_apply]
  generalize (AInf.phi ^ (-i)) a = b
  obtain ⟨x,hx⟩ := TiltInt.sharp_surjective (AInf.θ b)
  have h : AInf.xi p 0 ∣ b - AInf.teich x := (AInf.θ_eq_zero _).mp (by
    rw [map_sub, AInf.θ_teich, hx, sub_self])
  obtain ⟨c,hc⟩ := h
  rw [← hx, ← BDRPlus.θ_teich, ← sub_eq_zero, ← map_sub, ← map_sub, hc, map_mul, map_mul,
    BDRPlus.θ_xi, zero_mul]

lemma legPlus_isUnit (i : ℤ) (a : AInf p) :
    IsUnit (legPlus p i a) ↔ ¬ AInf.xi p i ∣ a := by
  rw [BDRPlus.isUnit_iff, θ_legPlus, Ne, ← AInf.leg_eq_zero]
  exact not_congr ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

lemma legPlus_d_unit {i j : ℤ} (h : j ≤ i) : IsUnit (legPlus p i (AInf.d p j)) := by
  rwa [legPlus_isUnit, AInf.xi_dvd_d, not_lt]

lemma legPlus_xi_unit {i j : ℤ} (h : i ≠ j) : IsUnit (legPlus p i (AInf.xi p j)) := by
  rwa [legPlus_isUnit, AInf.xi_dvd_xi]

lemma legPlus_xiProd_unit {i j k : ℤ} (h : i ∉ Finset.Ico j k) :
    IsUnit (legPlus p i (AInf.xiProd p j k)) := by
  rw [AInf.xiProd, map_prod]
  exact IsUnit.prod_iff.mpr fun _ hx => legPlus_xi_unit p (by rintro rfl; contradiction)

lemma legPlus_xiProd_assoc {i j k : ℤ} (h : j ≤ i) (h' : i < k) :
    Associated (legPlus p i (AInf.xiProd p j k)) (BDRPlus.t p) := by
  have m : i+1 ≤ k := by omega
  rw [← AInf.xiProd_mul p h h'.le, ← AInf.xiProd_mul p (by omega) m, AInf.xiProd_one,
    map_mul, map_mul]
  refine (associated_unit_mul_left _ _ (legPlus_xiProd_unit p ?_)).trans ?_
  · rw [Finset.mem_Ico]; omega
  exact (associated_mul_unit_left _ _ (legPlus_xiProd_unit p (by rw [Finset.mem_Ico]; omega))).trans
    (legPlus_xi_assoc p i)

lemma legPlus_d_assoc {i j : ℤ} (h : i < j) :
    Associated (legPlus p i (AInf.d p j)) (BDRPlus.t p) := by
  rw [← AInf.d_mul_xiProd p h.le, map_mul]
  exact (associated_unit_mul_left _ _ (legPlus_d_unit p le_rfl)).trans
    (legPlus_xiProd_assoc p le_rfl h)

lemma legPlus_z_unit (i : ℤ) : IsUnit (legPlus p i (AInf.z p)) := by
  rw [BDRPlus.isUnit_iff, θ_legPlus, AInf.leg_apply, AInf.phi_zpow_z, AInf.θ_zPow]
  refine (map_ne_zero _).mpr (fun h => ?_)
  have v := valp_pPower p ((p : ℚ≥0)^(-i))
  rw [h, (valp p).map_zero] at v
  exact WithTop.coe_ne_top v.symm

namespace Mer

/-- Evaluation at leg i. -/
def eval (i : ℤ) : Mer p →+* BDR p :=
  lift ((algebraMap _ _).comp (legPlus p i)) (fun j =>
    isUnit_iff_ne_zero.mpr (by
      rw [RingHom.comp_apply, Ne, map_eq_zero_iff _ (BDRPlus.inj p),
        map_eq_zero_iff _ (legPlus_injective p i)]
      exact AInf.d_ne_zero p j))

lemma eval_of (i : ℤ) (a : AInf p) :
    eval p i (of p a) = algebraMap _ _ (legPlus p i a) :=
  lift_of _ _ _

lemma eval_algebraMap (i : ℤ) (c : ℤ_[p]) :
    eval p i (algebraMap _ _ c) = algebraMap _ _ c := by
  change eval p i (of p (algebraMap _ _ c)) = _
  rw [eval_of, legPlus_algebraMap, ← IsScalarTower.algebraMap_apply]

lemma eval_comp_phi (i j : ℤ) : (eval p i).comp (phi p j) = eval p (i-j) :=
  ringHom_ext fun _ => by rw [RingHom.comp_apply, phi_of, eval_of, legPlus_phi, eval_of]

lemma eval_comp_gal (i : ℤ) (g : Gp p) :
    (eval p i).comp (gal g) = (MulSemiringAction.toRingHom _ _ g).comp (eval p i) :=
  ringHom_ext fun _ => by
    rw [RingHom.comp_apply, RingHom.comp_apply, gal_of, eval_of, eval_of, legPlus_smul,
      BDRPlus.algebraMap_smul]
    rfl

lemma eval_injective (i : ℤ) : Function.Injective (eval p i) := by
  unfold eval lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [RingHom.comp_apply, RingHom.comp_apply, (BDRPlus.inj p).eq_iff,
    (legPlus_injective p i).eq_iff]
  exact (of_injective p).eq_iff

end Mer

section

variable {p}
variable {S : Type*} [CommRing S] (i : ℤ)

/-- Two evaluations at i in a nilpotent test agreeing on A_inf agree everywhere. -/
lemma legPlus_ext {f g : BDRPlus p →+* S}
    (h : ∀ a, f (legPlus p i a) = g (legPlus p i a))
    (hn : IsNilpotent (f (legPlus p i (AInf.xi p i)))) :
    f = g :=
  (thick_legPlus p i).ext_nil (legPlus_xi_regular p i) h hn

variable (f : AInf p →+* S)

/-- Evaluation into a nilpotent test at leg i. -/
@[no_expose] def jetEval (hp : IsUnit (p : S)) (hξ : IsNilpotent (f (AInf.xi p i))) :
    BDRPlus p →+* S :=
  (thick_legPlus p i).extend (legPlus_xi_regular p i) f hp hξ

variable (hp : IsUnit (p : S)) (hξ : IsNilpotent (f (AInf.xi p i)))

lemma jetEval_legPlus (a : AInf p) :
    jetEval i f hp hξ (legPlus p i a) = f a :=
  Thick.extend_eq ..

lemma eq_jetEval (g : BDRPlus p →+* S) (h : ∀ a, g (legPlus p i a) = f a) :
    g = jetEval i f hp hξ :=
  legPlus_ext i (fun a => by rw [h, jetEval_legPlus]) (by rwa [h])

lemma jetEval_algebraMap (c : ℤ_[p]) :
    jetEval i f hp hξ (algebraMap _ _ c) = f (algebraMap _ _ c) := by
  rw [← legPlus_algebraMap p i, jetEval_legPlus]

include hp hξ in
lemma isUnit_leg_z : IsUnit (f (AInf.z p)) := by
  rw [← jetEval_legPlus i f hp hξ]
  exact (legPlus_z_unit p i).map _

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Surface
public import OAI.NumberTheory.Langlands.BdRPlus.Ainf

/-!
## Actual Surface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

namespace Actual

open ArithmeticGeometry.Langlands

open FF

variable [PeriodRings] (p : ℕ) [Fact p.Prime]

abbrev castO := algebraMap (BdRPlus p) (BdR p)
abbrev O := (castO p).range

variable [PeriodRingModel]

def toO : BdRPlus p ≃+* (O p) :=
  RingEquiv.ofBijective (castO p).rangeRestrict
    ⟨fun _ _ h => BdRPlus.injective p (congrArg Subtype.val h),
      fun x => x.property.imp (fun _ h => Subtype.ext h)⟩

variable [Theory] [Theta] [PeriodRealization] [WittData]

abbrev point : AQ p →ₐ[ℚ_[p]] BdRPlus p :=
  (BdRPlus.ofCircle p).comp (B.ofLaurent ..)

abbrev evalAQ : AQ p →ₐ[ℚ_[p]] BCris p :=
  (BCris.ofPlus p).comp (B.ofLaurent ..)

lemma residue_point (a) :
    BdRPlus.theta p (point p a) = Ainf.thetaQ p (Cp p) a := by
  rw [point, AlgHom.comp_apply, BdRPlus.theta_ofCircle, theta_ofLaurent]

lemma assoc_xi [Divisors] :
    Associated (point p (BKF.xi p 0)) (BdRPlus.t p) := by
  apply Associated.trans _ (BdRPlus.associated_ofAinf_xi p)
  change Associated (BdRPlus.ofAinf p (ξ p 0)) _
  exact Associated.map _ (by simpa only [phi_zero] using ξ_assoc_xi p 0)

lemma touch [Divisors] : Touch (point p).toRingHom (BKF.xi p 0) where
  approx s := by
    obtain ⟨a, ha⟩ := Ainf.thetaQ_surjective p (Cp p) (BdRPlus.theta p s)
    exact ⟨a, (assoc_xi p).dvd.trans (by
      change _ ∣ s - point p a
      rw [← (BdRPlus.dvr p).eq_zero_iff, map_sub, residue_point, ha, sub_self])⟩
  reflect {a} h := by
    apply ((generator p).thetaQ_eq_zero a).mp
    rw [← residue_point, (BdRPlus.dvr p).eq_zero_iff]
    exact (assoc_xi p).symm.dvd.trans h

omit [WittData] in
lemma phi_plus (i : ℤ) (x) : (BCris.phi p ^ i) (BCris.ofPlus p x) =
    BCris.ofPlus p (B.phi p _ i (fits_allPlus_zpow ..) x) := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [zpow_zero, B.phi_zero];rfl
  | succ _ _ ih =>
    rw [add_comm, zpow_add, zpow_one, AlgEquiv.mul_apply, ih,
      BCris.phi_ofPlus, B.frob_apply, B.phi_phi]
  | pred _ _ ih =>
    apply (BCris.phi p).injective
    rw [BCris.phi_ofPlus, B.frob_apply, B.phi_phi, ← AlgEquiv.mul_apply, ← zpow_one_add]
    simp only [show ∀i : ℤ, 1 + (i - 1) = i from by intros;omega]
    exact ih

lemma phi_eval (i : ℤ) (x) : (BCris.phi p ^ i) (evalAQ p x) = evalAQ p (phiQ p i x) := by
  rw [evalAQ, AlgHom.comp_apply, phi_plus, B.phi_ofLaurent];rfl

lemma unit_δ [Divisors] (i : Cut) : IsUnit (evalAQ p (incQ p (δ p i))) := by
  induction i using WithBot.recBotCoe with
  | bot => simp
  | coe i =>
    suffices hm : IsUnit (evalAQ p (BKF.mu p)) by
      have h := hm.map (BCris.phi p ^ (i - 1))
      rw [phi_eval, mu, μ, phiQ_inc, phi_δ, ← WithBot.coe_add, show 1 + (i - 1) = i by omega] at h
      exact h
    have e : evalAQ p (BKF.mu p) = BCris.ofPlus p (FF.mu ..) := by
      have : μ p = WittVector.teichmuller p (Tilt.eps p) - 1 := by
        rw [μ, δ_coe, map_sub, map_one, phi, zpow_one, Witt.frob_teichmuller, Tilt.epsRoot_pow]
      change BCris.ofPlus p (B.ofWitt _ _ _ (μ p)) = _
      have ep : FF.eps p (Cp p) = (Tilt.eps p).val := Tilt.ext fun _ => rfl
      rw [this, map_sub, B.ofWitt_teichmuller, map_one, FF.mu, ep]
    rw [e]
    apply isUnit_of_dvd_unit _ (BCris.isUnit_t p)
    rw [← BCris.ofPlus_t]
    apply map_dvd
    simpa using dvd_add ((dvd_pow_self _ two_ne_zero).trans
      (mu_sq_dvd (p := p) (A := Cp p) Region.allPlus)) dvd_rfl

lemma base_eval (x) : algebraMap _ (BdR p) (evalAQ p x) = castO p (point p x) := by
  rw [evalAQ, AlgHom.comp_apply, BCris.map_ofPlus, B.res_ofLaurent];rfl

abbrev pt := (toO p).toRingHom.comp (point p).toRingHom
abbrev ratio := BdRPlus.ofCircle p (BSt.ratio p)

omit [WittData] in
lemma theta_ratio : BdRPlus.theta p (ratio p) = 1 := by
  rw [ratio, BdRPlus.theta_ofCircle, BSt.ratio, map_smul, theta_teich,
    Tilt.sharp_pFlat, Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel₀]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma ratio_eq : toO p (ratio p) = pt p (incQ p (z p)) * Ring.inverse (p:O p) := by
  let a := (p:ℚ_[p])⁻¹
  let c := algebraMap ℚ_[p] (BdRPlus p) a
  have hu : (p:O p) * toO p c = 1 := by
    have : (p:ℚ_[p]) * a = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    simpa using congrArg (toO p) (congrArg (algebraMap ℚ_[p] (BdRPlus p)) this)
  have un : IsUnit (p:O p) := isUnit_iff_exists_inv.mpr ⟨_, hu⟩
  have e : Ring.inverse (p:O p) = toO p c :=
    un.mul_left_cancel ((Ring.mul_inverse_cancel _ un).trans hu.symm)
  rw [e, mul_comm, ratio, BSt.ratio, map_smul, Algebra.smul_def, map_mul]
  congr 1
  apply congrArg (toO p)
  apply congrArg (BdRPlus.ofCircle p)
  exact (B.ofWitt_teichmuller _).symm

variable [Divisors]

lemma local_pt (x:O p) (h : IsCoprime x (pt p (BKF.xi p 0))) : IsUnit x := by
  obtain ⟨x, rfl⟩ := (toO p).surjective x
  change IsCoprime _ (toO p (point p _)) at h
  have ht : IsCoprime x (point p (BKF.xi p 0)) := by simpa using h.map (toO p).symm.toRingHom
  have hu := (ht.of_isCoprime_of_dvd_right (assoc_xi p).symm.dvd).map (BdRPlus.theta p).toRingHom
  change IsCoprime (BdRPlus.theta p _) (BdRPlus.theta p _) at hu
  rw [BdRPlus.theta_t] at hu
  exact ((BdRPlus.dvr p).isUnit (fun q => by simp [q] at hu)).map _

abbrev j (f : ℤ) :=
  (algebraMap (BCris p) (BdR p)).comp (BCris.phi p ^ (-f)).toAlgHom.toRingHom

def shape : Surface p where
  F := BdR p
  O := O p
  pt := pt p
  alg := (toO p).toRingHom.comp (algebraMap (QpBar p) (BdRPlus p))
  scalar q := congrArg (toO p) ((point p).commutes q |>.trans
    (IsScalarTower.algebraMap_apply _ (QpBar p) _ _))
  gal g := MulSemiringAction.toRingEquiv _ _ g
  gal_int g := by
    rintro x ⟨x, rfl⟩
    exact ⟨_, (BdR.smul_plus g x).symm⟩
  gal_pt g a := by
    change g • algebraMap _ (BdR p) (BdRPlus.ofAinf p a) = _
    rw [BdR.smul_plus, BdRPlus.smul_ofAinf g
      (fun x => by simpa using (isometry_smul (Cp p) g).dist_eq x 0 |>.le)]
    rfl
  gal_alg g x :=
    (BdR.smul_plus g _).trans (congrArg (castO p) (BdRPlus.smul_bar g x))
  touch := (touch p).comp (Touch.equiv _ _)
  xi_ne := (toO p).map_ne_zero_iff.mpr ((assoc_xi p).ne_zero_iff.mpr (BdRPlus.t_ne_zero _))
  local_xi := local_pt p
  log := toO p ((BdRPlus.dvr p).log (ratio p))
  log_mod n := by
    rw [← ratio_eq, ← map_logTrunc ℚ_[p], ← map_sub]
    change (toO p (point p _))^_ ∣ _
    rw [← map_pow]
    exact map_dvd _ ((assoc_xi p).pow_pow.dvd.trans
      ((BdRPlus.dvr p).log_mod (theta_ratio p) n))
  C := BCris p
  ca := (evalAQ p).toRingHom
  δ_unit := unit_δ p
  j := j p
  j_ca f x := by
    change algebraMap _ (BdR p) ((BCris.phi p ^ _) (evalAQ p x)) = _
    rw [phi_eval, base_eval]
    rfl

end Actual
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF

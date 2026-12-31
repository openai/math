module

public import OAI.ArithmeticGeometry.Langlands.FF.Build.Xi
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-!
# The μ factors

The basic end behaviors: μ unit for s<1 (non-plus regions), and
μ associated to t for s>1/p. Also regularity and the first-order
approximation.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands RingTheory.Langlands

open Filter Topology

open B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]
variable {I J : Region}

variable (p A I) in
def rho : Bt p A I :=
  teich p I (algebraMap _ _ (Tilt.epsRoot p).val) - 1

omit [Theory] in
lemma root_pow : (algebraMap _ (Tilt p A) (Tilt.epsRoot p).val)^p = eps p A := by
  rw [← map_pow]
  exact congrArg (algebraMap _ _) (congrArg Subtype.val (Tilt.epsRoot_pow p))

omit [Theory] in
lemma root_le : ‖algebraMap _ (Tilt p A) (Tilt.epsRoot p).val‖ ≤ 1 := by
  rw [norm_algebraMap, norm_one, mul_one]
  exact (Tilt.epsRoot p).2

lemma mu_eq : mu p A I = xi p A I * rho p A I := by
  rw [xi, rho, geom_sum_mul, ← teich_pow _ (fun _ => root_le), root_pow]
  rfl

lemma phi_mu (h : Region.Fits ((p : ℝ)^(-1 : ℤ)) I J) :
    phi p _ (-1) h (mu p A I) = rho p A J := by
  rw [mu, map_sub, map_one, phi_teich _ (fun _ => norm_eps.le), rho]
  congr 2
  rw [zpow_neg, zpow_one]
  exact (RingEquiv.symm_apply_eq _).mpr root_pow.symm

lemma res_mu (h : J ≤ I) : res p _ h (mu p A I) = mu p A J := by
  rw [mu, map_sub, map_one, res_teich _ (fun _ => norm_eps.le)]
  rfl

omit [Theory] in
lemma norm_root : ‖(Tilt.epsRoot p).val - 1‖ = pExpRadius p := by
  rw [pExpRadius, neg_div]
  exact Tilt.depth_epsRoot_sub_one p

variable [Estimates] {s : ℝ}

lemma gauss_rho_err (hs : s ∈ I) :
    gauss s (rho p (Cp p) I - teich p I ((Tilt.epsRoot p).val - 1)) ≤ (p : ℝ)⁻¹ := by
  have hx := norm_root (p := p) |>.trans_le (pExpRadius_lt_one p).le
  have h := gauss_sub_teich_add_le hs _ 1 (fun _ => hx) (fun _ => norm_one.le)
  rw [sub_add_cancel, teich_one, add_comm, ← sub_sub, norm_one, Real.one_rpow,
    max_eq_right (Real.rpow_le_one (norm_nonneg _) hx (I.pos hs).le), mul_one] at h
  exact h

omit [Estimates] in
lemma gauss_lead (hs : s ∈ I) :
    gauss s (teich p I ((Tilt.epsRoot p).val - 1)) = pExpRadius p ^ s := by
  rw [gauss_teich hs _ (fun _ => norm_root.trans_le (pExpRadius_lt_one p).le), norm_root]

lemma gauss_rho_le (hs : s ∈ I) :
    gauss s (rho p (Cp p) I) ≤ max (pExpRadius p ^ s) (p : ℝ)⁻¹ := by
  have := (gauss_add ..).trans (max_le_max (gauss_rho_err (p := p) hs) (gauss_lead hs).le)
  rwa [sub_add_cancel, max_comm] at this

lemma isUnit_rho_cp (hp : ¬ I.plus) (h : ∀ s ∈ I, s < 1) :
    IsUnit (rho p (Cp p) I) := by
  have hne : (Tilt.epsRoot p).val - 1 ≠ 0 :=
    norm_pos_iff.mp (by rw [norm_root]; exact pExpRadius_pos p)
  have hu := isUnit_teich hne hp
  refine isUnit_of_gauss_sub_lt hu (.of_ne hu.ne_zero) (fun s hs => ?_)
  rw [gauss_lead hs]
  refine ((gauss_rho_err hs).trans (inv_le_pExpRadius p)).trans_lt ?_
  simpa using Real.rpow_lt_rpow_of_exponent_gt (pExpRadius_pos p) (pExpRadius_lt_one p) (h s hs)

variable [WittData]

lemma isUnit_mu_cp (hp : ¬ I.plus) (h : ∀ s ∈ I, s < 1) :
    IsUnit (mu p (Cp p) I) := by
  rw [mu_eq]
  have h1 : 1 ∉ I := fun hi => (h _ hi).false
  exact (associated_xi_xiP.isUnit_iff.mpr
    (isUnit_xiP (Region.full hp) h1)).mul (isUnit_rho_cp hp h)

lemma isUnit_mu (hp : ¬ I.plus) (h : ∀ s ∈ I, s < 1) :
    IsUnit (mu p A I) := by
  rw [← ofCp_mu]
  exact (isUnit_mu_cp hp h).map _

lemma mu_ne : mu p A I ≠ 0 := by
  rw [← res_mu I.le_allPlus, map_ne_zero_iff _ (res_injective _)]
  let J := Region.circle (p : ℝ)⁻¹ (inv_pos_p p)
  refine mt (fun e => ?_) (isUnit_mu (A := A) (p := p) (I := J) not_false (by
    exact fun _ hs => hs.2.trans_lt (inv_lt_one_p p))).ne_zero
  rw [← res_mu J.le_allPlus, e, map_zero]

lemma strict_mu : MulStrict (mu p A I) := by
  rw [← ofCp_mu]
  exact strict_ofCp mu_ne

lemma gauss_mu_lt (hs : s ∈ I) (hs' : (p : ℝ)⁻¹ < s) :
    gauss s (mu p A I) < pExpRadius p := by
  have a := inv_pos_p p
  have b := pExpRadius_pos p
  have a' := inv_lt_one_p p
  have b' := pExpRadius_lt_one p
  rw [← ofCp_mu, gauss_ofCp hs, mu_eq, gauss_mul]
  have h1 : gauss s (xi p (Cp p) I) < (p : ℝ)⁻¹ ^ ((p : ℝ)⁻¹) :=
    (gauss_xi_le hs).trans_lt (max_lt (Real.rpow_lt_rpow_of_exponent_gt a a' hs') (by
      simpa using Real.rpow_lt_rpow_of_exponent_gt a a' a'))
  have h2 : gauss s (rho p (Cp p) I) ≤ pExpRadius p ^ ((p : ℝ)⁻¹) :=
    (gauss_rho_le hs).trans (max_le (Real.rpow_lt_rpow_of_exponent_gt b b' hs').le
      ((inv_le_pExpRadius p).trans (by
        simpa using (Real.rpow_lt_rpow_of_exponent_gt b b' a').le)))
  refine ((mul_le_mul_of_nonneg_left h2 (gauss_nonneg ..)).trans_lt
    (mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos b _))).trans_eq ?_
  rw [pExpRadius, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_mul (p_pos p).le,
    ← Real.rpow_mul (p_pos p).le, ← Real.rpow_add (p_pos p), Real.rpow_neg_one]
  congr 1
  have hp := sub_pos.mpr (one_lt_p p)
  have pp := p_pos p
  field_simp
  ring

lemma mu_sq_dvd : mu p A I ^ 2 ∣ t p A I - mu p A I := by
  have h : HasSum (pLogTerm (teich p I (eps p A))) (t p A I) := summable_t'.hasSum
  have h' := (hasSum_nat_add_iff' 1).mpr h
  have h0 : pLogTerm (teich p I (eps p A)) 0 = mu p A I := by simp [pLogTerm_eq ℚ_[p], mu]
  rw [Finset.sum_range_one, h0] at h'
  refine (strict_mu.pow 2).isClosed_dvd.mem_of_tendsto h' (.of_forall fun s =>
    Finset.dvd_sum (fun n _ => ?_))
  rw [pLogTerm_eq ℚ_[p], dvd_neg, Algebra.smul_def]
  refine dvd_mul_of_dvd_right ?_ _
  rw [mu, ← neg_sq, neg_sub]
  exact pow_dvd_pow _ (by omega)

lemma gauss_t_sub_lt (hs : s ∈ I) (hs' : (p : ℝ)⁻¹ < s) :
    gauss s (t p A I - mu p A I) < gauss s (mu p A I) := by
  let J := Region.circle s (I.pos hs)
  have hj : J ≤ I := Region.circle_le hs
  have hj' : s ∈ J := ⟨le_rfl, le_rfl⟩
  have hu : ‖mu p A J‖ < pExpRadius p :=
    (norm_circle _).trans_lt (gauss_mu_lt hj' hs')
  have h : ‖t p A J - mu p A J‖ ≤ ‖mu p A J‖ ^ 2 / pExpRadius p :=
    norm_pLog_sub_le p hu
  rw [← gauss_res (h := hj) hj', ← gauss_res (h := hj) hj' (mu p A I), map_sub, res_t', res_mu,
    ← norm_circle, ← norm_circle]
  refine h.trans_lt ((div_lt_iff₀ (pExpRadius_pos p)).mpr ?_)
  rw [sq]
  exact mul_lt_mul_of_pos_left hu (norm_pos_iff.mpr mu_ne)

lemma associated_mu_t (high : ∀ s ∈ I, (p : ℝ)⁻¹ < s) :
    Associated (mu p A I) (t p A I) := by
  obtain ⟨z, hz⟩ := mu_sq_dvd (p := p) (A := A) (I := I)
  rw [sq, mul_assoc] at hz
  have hu : IsUnit (1 + mu p A I * z) := by
    refine isUnit_of_gauss_sub_one (fun s hs => ?_)
    have h := gauss_t_sub_lt (A := A) hs (high s hs)
    rw [hz, strict_mu.eq hs] at h
    rw [add_sub_cancel_left]
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (gauss_nonneg s (mu p A I))
  exact ⟨hu.unit, by rw [hu.unit_spec, mul_add, mul_one, ← hz, add_sub_cancel]⟩

lemma t_ne : t p A I ≠ 0 := by
  rw [← res_t' I.le_allPlus, map_ne_zero_iff _ (res_injective _)]
  have h : t p A .unit ≠ 0 :=
    (associated_mu_t (I := .unit) (fun s hs => (inv_lt_one_p p).trans_le hs.1)).ne_zero_iff.mp mu_ne
  refine mt (fun e => ?_) h
  rw [← res_t' Region.unit.le_allPlus, e, map_zero]

lemma strict_t : MulStrict (t p A I) := by
  rw [← ofCp_t]
  exact strict_ofCp t_ne

end OAI.ArithmeticGeometry.Langlands.FF.Build

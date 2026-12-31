module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Topology
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
public import OAI.ArithmeticGeometry.Langlands.FF.WittTheta
public import OAI.NumberTheory.Langlands.Xi

/-!
# The divisor of ξ

Like t, ξ is strictly multiplicative for all the Gauss norms. It cuts the θ point.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Build

open NumberTheory.Langlands

open Filter Topology

open B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]
variable {I J : Region}

variable {s : ℝ}

omit [Theory] in
lemma inv_pos_p (p : ℕ) [Fact p.Prime] : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (p_pos p)

omit [Theory] in
lemma inv_lt_one_p (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_p p)

omit [Theory] in
lemma pFlat_le : ‖pFlat p A‖ ≤ 1 := norm_pFlat.trans_le (inv_lt_one_p p).le

lemma gauss_pFlat (hs : s ∈ I) :
    gauss s (teich p I (pFlat p A)) = (p : ℝ)⁻¹ ^ s := by
  rw [gauss_teich hs _ (fun _ => pFlat_le), norm_pFlat]

lemma res_xiP (h : J ≤ I) : res p _ h (xiP p A I) = xiP p A J := by
  rw [xiP, map_sub, res_teich _ (fun _ => pFlat_le), map_natCast]
  rfl

def w (p : ℕ) [Fact p.Prime] : AinfC p :=
  WittVector.teichmuller p (Tilt.pFlat p) - p

omit [Theory] in
lemma norm_w_coeff : ‖(w p).coeff 0‖ = (p : ℝ)⁻¹ := by
  change ‖WittVector.constantCoeff (w p)‖ = _
  rw [w, map_sub, map_natCast, CharP.cast_eq_zero, sub_zero]
  exact Tilt.norm_pFlat p

omit [Theory] in
lemma generator_w : Ainf.Generator (w p) := by
  refine Ainf.generator_of_norm ?_ norm_w_coeff
  rw [w, map_sub, map_natCast, Ainf.theta_teichmuller, sub_eq_zero]
  exact Subtype.ext (Tilt.sharp_pFlat p)

variable [WittData]

lemma ofWitt_w : ofWitt p _ I (w p) = xiP p (Cp p) I := by
  rw [w, map_sub, ofWitt_teichmuller, map_natCast]
  rfl

lemma ofWitt_map_w : ofWitt p _ I (algebraMap _ _ (w p)) = xiP p A I := by
  rw [← ofCp_ofWitt, ofWitt_w, ofCp_xiP]

lemma gauss_xiP_cp (hs : s ∈ I) :
    gauss s (xiP p (Cp p) I) = max ((p : ℝ)⁻¹ ^ s) (p : ℝ)⁻¹ := by
  have lo := (gauss_ofWitt_le_iff hs (w p) _).mp le_rfl 0
  rw [WittVector.digit_zero_eq, norm_w_coeff, pow_zero, one_mul, ofWitt_w] at lo
  unfold xiP at *
  rw [← gauss_pFlat (A := Cp p) hs] at lo ⊢
  rw [← gauss_p (I := I) (R := Tilt p (Cp p)) s]
  refine le_antisymm (gauss_sub ..) (max_le lo ?_)
  have := (gauss_sub _ _ _).trans (max_le lo le_rfl)
  rwa [sub_sub_cancel] at this

lemma gauss_xiP (hs : s ∈ I) :
    gauss s (xiP p A I) = max ((p : ℝ)⁻¹ ^ s) (p : ℝ)⁻¹ := by
  rw [← ofCp_xiP, gauss_ofCp hs, gauss_xiP_cp hs]

lemma xiP_ne : xiP p A I ≠ 0 := by
  obtain ⟨s, hs⟩ := I.nonempty
  have h := gauss_xiP (A := A) (p := p) hs
  intro e
  rw [e, gauss_zero] at h
  exact ((inv_pos_p p).trans_le (le_max_right ..)).ne h

lemma strict_ofCp {x : Bt p (Cp p) I} (hx : x ≠ 0) : MulStrict (ofCp p A I x) :=
  ⟨(map_ne_zero_iff _ ofCp_injective).mpr hx,
    fun hs y => by rw [gauss_mul_ofCp hs, gauss_ofCp hs]⟩

lemma strict_xiP : MulStrict (xiP p A I) := by
  rw [← ofCp_xiP]
  exact strict_ofCp xiP_ne

omit [Theory] [WittData] in
lemma xi_dvd_w : Ainf.xi p ∣ w p :=
  ((Ainf.generator_xi p).theta_eq_zero _).mp generator_w.1

omit [Theory] [WittData] in
lemma w_dvd_xi : w p ∣ Ainf.xi p :=
  (generator_w.theta_eq_zero _).mp (Ainf.generator_xi p).1

lemma associated_xi_xiP : Associated (xi p A I) (xiP p A I) := by
  rw [← ofCp_xi, ← ofCp_xiP]
  apply Associated.map
  rw [← ofWitt_xi, ← ofWitt_w]
  exact associated_of_dvd_dvd (map_dvd _ xi_dvd_w) (map_dvd _ w_dvd_xi)

lemma gauss_xi_le (hs : s ∈ I) :
    gauss s (xi p (Cp p) I) ≤ max ((p : ℝ)⁻¹ ^ s) (p : ℝ)⁻¹ := by
  obtain ⟨x, e⟩ := w_dvd_xi (p := p)
  rw [← ofWitt_xi, e, map_mul, ofWitt_w, gauss_mul, ← gauss_xiP_cp hs]
  exact mul_le_of_le_one_right (gauss_nonneg ..) (gauss_ofWitt_le hs x)

omit [WittData] in
lemma isUnit_teich {x : Tilt p (Cp p)} (hx : x ≠ 0) (hp : ¬ I.plus) :
    IsUnit (teich p I x) :=
  IsUnit.of_mul_eq_one (teich p I x⁻¹) <| by
    rw [← teich_mul _ _ (fun h => (hp h).elim) (fun h => (hp h).elim),
      mul_inv_cancel₀ hx, teich_one]

omit [WittData] in
lemma isUnit_xiP (full : I.Full) (h : (1 : ℝ) ∉ I) : IsUnit (xiP p A I) := by
  rw [← ofCp_xiP]
  apply IsUnit.map
  by_cases left : ∀ s ∈ I, s < 1
  · have hp : ¬ I.plus := by
      obtain ⟨s, hs⟩ := I.nonempty
      exact fun hp => h (full hp s hs _ (left s hs).le)
    have hne : pFlat p (Cp p) ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_pFlat]; exact inv_pos_p p)
    have hu := isUnit_teich hne hp
    refine isUnit_of_gauss_sub_lt hu (.of_ne hu.ne_zero) (fun s hs => ?_)
    rw [xiP, sub_sub_cancel_left, gauss_neg, gauss_p, gauss_pFlat hs]
    simpa using Real.rpow_lt_rpow_of_exponent_gt (inv_pos_p p) (inv_lt_one_p p) (left s hs)
  push Not at left
  obtain ⟨a, ha, ha'⟩ := left
  have hu : IsUnit (-(p : Bt p (Cp p) I)) :=
    by
      rw [← map_natCast (algebraMap ℚ_[p] (Bt p (Cp p) I))]
      exact ((isUnit_iff_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).map _).neg
  refine isUnit_of_gauss_sub_lt hu (.of_ne hu.ne_zero) (fun s hs => ?_)
  have hr : 1 < s := lt_of_not_ge fun hn => h (I.ordConnected.out hs ha ⟨hn, ha'⟩)
  rw [xiP, sub_neg_eq_add, sub_add_cancel, gauss_neg, gauss_p, gauss_pFlat hs]
  simpa using Real.rpow_lt_rpow_of_exponent_gt (inv_pos_p p) (inv_lt_one_p p) hr

variable [Theta] [Perfectoid p A]

private lemma exists_dense (h : (1 : ℝ) ∈ I) :
    ∃ D : Subalgebra ℚ_[p] (Bt p A I), Dense (D : Set (Bt p A I)) ∧
      (∀ x, ofWitt p _ I x ∈ D) ∧
      ∀ x ∈ D, theta p A (res p _ (Region.unit_le h) x) = 0 → xiP p A I ∣ x := by
  have g : Ainf.Generator (algebraMap _ (Ainf p A) (w p)) := generator_w.map_algebra
  by_cases hp : I.plus
  · refine ⟨(ofLaurent p _ I).range, denseRange_ofLaurent hp,
      fun x => ⟨_, ofLaurent_of x⟩, ?_⟩
    intro y hy
    change ∃ x, ofLaurent p _ I x = y at hy
    obtain ⟨x, rfl⟩ := hy
    intro hx
    rw [res_ofLaurent, theta_ofLaurent, g.thetaQ_eq_zero] at hx
    rw [← ofWitt_map_w, ← ofLaurent_of]
    exact map_dvd _ hx
  refine ⟨(ofBounded p _ hp).range, denseRange_ofBounded hp,
    fun x => ⟨_, (ofBounded_of _).trans (ofLaurent_of x)⟩, ?_⟩
  intro y hy
  change ∃ x, ofBounded p _ hp x = y at hy
  obtain ⟨x, rfl⟩ := hy
  intro hx
  rw [res_ofBounded, theta_ofBounded, g.thetaBounded_eq_zero] at hx
  rw [← ofWitt_map_w, ← ofLaurent_of, ← ofBounded_of (h := hp)]
  exact map_dvd _ hx

lemma xiP_dvd_iff (h : (1 : ℝ) ∈ I) (x : Bt p A I) :
    xiP p A I ∣ x ↔ theta p A (res p _ (Region.unit_le h) x) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, res_xiP, map_mul]
    simp [xiP]
  intro hx
  obtain ⟨D, hd, hw, hD⟩ := exists_dense (p := p) (A := A) h
  let T := (theta p A).comp (res p _ (Region.unit_le h))
  change T x = 0 at hx
  have ct : Continuous T := continuous_theta.comp continuous_res
  refine mem_of_approx strict_xiP.isClosed_dvd (fun a ha b hb _ ε he => ?_)
  obtain ⟨r, hr, hre⟩ := NormedField.exists_norm_lt ℚ_[p] he
  let U := {y | ‖T y‖ < ‖r‖ ∧ max (gauss a (y-x)) (gauss b (y-x)) < ε}
  have hu : IsOpen U := by
    unfold U
    rw [Set.ofPred_and]
    exact (isOpen_lt ct.norm continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨y, ⟨hry, hye⟩, hy⟩ :=
    mem_closure_iff.mp (hd x) U hu (by simpa [U, hx] using And.intro hr he)
  have hyn : ‖r⁻¹ • T y‖ ≤ 1 := by rw [norm_smul, norm_inv]; exact (inv_mul_le_one₀ hr).mpr hry.le
  obtain ⟨z, hz⟩ := Ainf.theta_surjective p A ⟨_, hyn⟩
  let u := ofWitt p _ I z
  have htu : T u = r⁻¹ • T y := by
    rw [AlgHom.comp_apply, res_ofWitt, theta_ofWitt, hz]
  refine ⟨y - r • u, hD _ (D.sub_mem hy (D.smul_mem (hw z) _)) ?_, ?_⟩
  · change T (y-r • u) = _
    rw [map_sub, map_smul, htu, smul_inv_smul₀ (norm_pos_iff.mp hr), sub_self]
  rw [sub_right_comm]
  have hu' (s) (hs : s ∈ I) : gauss s (r • u) < ε := by
    rw [gauss_smul]
    exact (mul_le_of_le_one_right hr.le (gauss_ofWitt_le hs z)).trans_lt hre
  exact max_lt ((gauss_sub ..).trans_lt (max_lt (max_lt_iff.mp hye).1 (hu' a ha)))
    ((gauss_sub ..).trans_lt (max_lt (max_lt_iff.mp hye).2 (hu' b hb)))

end OAI.ArithmeticGeometry.Langlands.FF.Build

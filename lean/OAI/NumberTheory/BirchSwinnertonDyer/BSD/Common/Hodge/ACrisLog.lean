module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ACrisCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.IntegralLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kappa

/-!
# Logarithms in A_cris

Log exists on 1 + ker(A_cris → O_C/p), in particular
on Teichmüller lifts [x] when x^♯ is 1 mod p.
For arguments with θ-value exactly 1 it agrees with
the power-series log in B_dR^+.

Consequences:

* t ∈ A_cris, and t is associate to [ε]−1 in A_cris.
* The formulas for the Galois action on t, λ.
* The θ-values of log([x]) include p²O_C.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Filter Topology

variable {p : Nat.Primes}

namespace BDRPlus

lemma jet_log (n : ℕ) {x : BDRPlus p} (hx : θ x = 1) :
    algebraMap _ (Jet p n) (log x) = logJet n (algebraMap _ (Jet p n) x) := by
  rw [← map_logJet (natUnits ℚ_[p]), ← sub_eq_zero, ← map_sub, Jet.eq_zero]
  have := log_spec hx n
  rwa [← span_t, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

lemma jet_nil (n : ℕ) {x : BDRPlus p} (hx : θ x = 1) :
    (algebraMap _ (Jet p n) x - 1)^n = 0 := by
  rw [← map_one (algebraMap (BDRPlus p) _), ← map_sub, ← map_pow, Jet.eq_zero]
  exact pow_dvd_pow_of_dvd ((Jet.t_dvd_iff _).mpr (by rw [map_sub, hx, map_one, sub_self])) _

lemma log_mul {x y : BDRPlus p} (hx : θ x = 1) (hy : θ y = 1) :
    log (x*y) = log x + log y := by
  have hxy : θ (x*y) = 1 := by rw [map_mul, hx, hy, one_mul]
  apply Jet.ext_plus
  intro n
  rw [jet_log n hxy, map_add, jet_log n hx, jet_log n hy, map_mul]
  exact logJet_mul (natUnits ℚ_[p]) (jet_nil n hx) (jet_nil n hy)
    (by rw [← map_mul]; exact jet_nil n hxy)

lemma log_pow {x : BDRPlus p} (hx : θ x = 1) (m : ℕ) :
    log (x^m) = m * log x := by
  apply Jet.ext_plus
  intro n
  rw [jet_log n (by rw [map_pow, hx, one_pow]), map_mul, map_natCast, jet_log n hx, map_pow]
  exact logJet_pow (natUnits ℚ_[p]) (jet_nil n hx) m

lemma smul_log (g : Gp p) {x : BDRPlus p} (hx : θ x = 1) :
    g • log x = log (g • x) := by
  apply Jet.ext_plus
  intro n
  rw [Jet.algebraMap_smul, jet_log n hx, jet_log n (by rw [θ_smul, hx, smul_one]),
    Jet.algebraMap_smul]
  exact map_logJet (natUnits ℚ_[p]) (MulSemiringAction.toRingHom _ _ g) n _

end BDRPlus

namespace ACris

/-- Integral logarithm (defined on near-one arguments). -/
abbrev log (x : ACris p) : ACris p := iLog p x

lemma nearOne {x : ACris p} (hx : (p : CpInt p) ∣ θ x - 1) :
    NearOne p x :=
  .of_dvd_pow (dvd_pow (by rwa [map_sub, map_one]))

lemma nearOne_of_one {x : ACris p} (hx : θ x = 1) : NearOne p x :=
  nearOne (by rw [hx, sub_self]; exact dvd_zero _)

lemma log_mul {x y : ACris p} (hx : NearOne p x) (hy : NearOne p y) :
    log (x*y) = log x + log y :=
  iLog_mul (regular_p p) hx hy

lemma log_pow {x : ACris p} (hx : NearOne p x) (n : ℕ) :
    log (x^n) = n * log x :=
  iLog_pow (regular_p p) hx n

lemma log_one : log (1 : ACris p) = 0 := iLog_one (regular_p p)

lemma θ_log {x : ACris p} (hx : NearOne p x) :
    θ (log x) = iLog p (θ x) :=
  map_iLog (.of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero)) hx θ

lemma plus_log {x : ACris p} (hx : θ x = 1) :
    algebraMap _ (BDRPlus p) (log x) = BDRPlus.log (algebraMap _ _ x) := by
  have hx' : BDRPlus.θ (algebraMap _ (BDRPlus p) x) = 1 := by
    rw [← θ_val, hx]; rfl
  apply Jet.ext_plus
  intro n
  let f := InvertP.lift p (algebraMap (ACris p) (Jet p n)) (natUnits ℚ_[p] _ p.2.ne_zero)
  have h := map_dvd f ((nearOne_of_one hx).isLog.dvd_sub_logJet (regular_p p) n)
  have hz := BDRPlus.jet_nil n hx'
  rw [← IsScalarTower.algebraMap_apply] at hz
  rw [map_pow, map_sub, map_one, InvertP.lift_algebraMap, hz, zero_dvd_iff,
    map_sub, map_logJet (natUnits ℚ_[p])] at h
  rw [BDRPlus.jet_log n hx', ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
  rwa [InvertP.lift_algebraMap, InvertP.lift_algebraMap, sub_eq_zero] at h

/-- Logarithm of [x] for x with sharp ≡ 1 mod p. -/
def logTeich (x : TiltInt p) : ACris p := log (algebraMap _ _ (AInf.teich x))

variable {x y : TiltInt p}

/-- Domain for logTeich. -/
def Principal (x : TiltInt p) : Prop := (p : CpInt p) ∣ TiltInt.sharp x - 1

lemma principal_one : Principal (1 : TiltInt p) := by simp [Principal]

lemma Principal.nearOne (hx : Principal x) :
    NearOne p (algebraMap _ (ACris p) (AInf.teich x)) :=
  ACris.nearOne (by rwa [θ_ainf, AInf.θ_teich])

lemma Principal.mul (hx : Principal x) (hy : Principal y) : Principal (x*y) := by
  rw [Principal, map_mul, ← sub_add_sub_cancel _ (TiltInt.sharp x), ← mul_sub_one]
  exact dvd_add (dvd_mul_of_dvd_right hy _) hx

lemma Principal.pow (hx : Principal x) (n : ℕ) : Principal (x^n) := by
  rw [Principal, map_pow]
  exact dvd_trans hx (sub_one_dvd_pow_sub_one _ _)

lemma Principal.smul (hx : Principal x) (g : Gp p) : Principal (g • x) := by
  rw [Principal, TiltInt.sharp_smul]
  have := map_dvd (MulSemiringAction.toRingHom _ _ g) hx
  rwa [map_natCast, map_sub, map_one] at this

lemma logTeich_mul (hx : Principal x) (hy : Principal y) :
    logTeich (x*y) = logTeich x + logTeich y := by
  rw [logTeich, map_mul, map_mul]
  exact log_mul hx.nearOne hy.nearOne

lemma logTeich_pow (hx : Principal x) (n : ℕ) :
    logTeich (x^n) = n * logTeich x := by
  rw [logTeich, map_pow, map_pow]
  exact log_pow hx.nearOne n

lemma logTeich_one : logTeich (1 : TiltInt p) = 0 := by
  rw [logTeich, map_one, map_one, log_one]

lemma θ_logTeich (hx : Principal x) :
    θ (logTeich x) = iLog p (TiltInt.sharp x) := by
  rw [logTeich, θ_log hx.nearOne, θ_ainf, AInf.θ_teich]

lemma tendsto_θ_logTeich (hx : Principal x) :
    Tendsto (fun n => ((TiltInt.sharp x).val ^ ((p : ℕ)^n) - 1) / (p : Cp p)^n)
      atTop (𝓝 (θ (logTeich x)).val) := by
  rw [θ_logTeich hx]
  let f := (localSubring (Cp p)).subtype
  have h := (NearOne.of_dvd hx).tendsto (.of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero))
    f (C := 1) (fun z => z.property)
  simp only [Algebra.smul_def, map_inv₀, map_pow, map_natCast, ← div_eq_inv_mul] at h
  exact h

theorem exists_logTeich {z : CpInt p} (hz : (p : CpInt p)^2 ∣ z) :
    ∃ x, Principal x ∧ θ (logTeich x) = z := by
  obtain ⟨y,hy,h⟩ := exists_iLog p (.of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero)) le_rfl hz
  obtain ⟨x,rfl⟩ := TiltInt.sharp_surjective y
  have hx : Principal x := (dvd_pow_self _ (by decide)).trans hy
  exact ⟨x,hx,(θ_logTeich hx).trans h⟩

lemma LiftPhi.map_logTeich {F : ACris p →+* ACris p} (hF : LiftPhi F)
    (hx : Principal x) : F (logTeich x) = (p : ACris p) * logTeich x := by
  unfold logTeich log
  rw [map_iLog (regular_p p) hx.nearOne, hF, AInf.phi_teich,
    TiltInt.phi_apply, map_pow, map_pow, iLog_pow (regular_p p) hx.nearOne]

lemma continuousOn_logTeich (p : Nat.Primes) (n : ℕ) :
    ContinuousOn (fun x : TiltInt p => algebraMap _ (Jet p n) (logTeich x)) {x | Principal x} :=
  continuousOn_iLog (regular_p p) _ (norm_jet n)
    (fun _ => Principal.nearOne) (by
      simp only [← IsScalarTower.algebraMap_apply]
      exact ((Jet.continuous_ainf p n).comp AInf.continuous_teich).continuousOn)

variable (p)

lemma principal_epsPow (a : ℤ_[p]) : Principal (epsPow p a) := by
  rw [Principal, sharp_epsPow, sub_self]; exact dvd_zero _

lemma principal_epsilon : Principal (epsilon p) := principal_epsPow p 1

/-- Fontaine's t in A_cris. -/
def t : ACris p := logTeich (epsilon p)

lemma plus_t : algebraMap _ (BDRPlus p) (t p) = BDRPlus.t p := by
  rw [t, logTeich, plus_log (by rw [θ_ainf, AInf.θ_teich, epsilon, sharp_epsPow]),
    ← IsScalarTower.algebraMap_apply]; rfl

lemma algebraMap_t : algebraMap _ (BDR p) (t p) = BDR.t p := by
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), plus_t]; rfl

variable {p} in
lemma LiftPhi.map_t {F : ACris p →+* ACris p} (hF : LiftPhi F) :
    F (t p) = (p : ACris p) * t p :=
  hF.map_logTeich (principal_epsilon p)

lemma nearOne_uPow (a : ℤ_[p]) : NearOne p (algebraMap _ (ACris p) (AInf.uPow p a)) :=
  (principal_epsPow p a).nearOne

lemma nearOne_u : NearOne p (algebraMap _ (ACris p) (AInf.u p)) := nearOne_uPow p 1

lemma isLog_t :
    IsLog p (algebraMap _ (ACris p) (AInf.u p)) (algebraMap _ _ (t p)) :=
  (nearOne_u p).isLog

lemma t_error (n : ℕ) :
    (p : ACris p)^(2*n-1) ∣
      algebraMap _ (ACris p) (AInf.u p) ^ ((p : ℕ)^n) - 1 - (p : ACris p)^n * t p :=
  (nearOne_u p).dvd_error (regular_p p) n

lemma θ_t : θ (t p) = 0 := Subtype.ext (by rw [θ_val, plus_t, BDRPlus.θ_t]; rfl)

lemma log_uPow (a : ℤ_[p]) :
    log (algebraMap _ (ACris p) (AInf.uPow p a)) = a • t p := by
  apply adic_eq (p : ACris p)
  intro n
  set m := a.appr n
  obtain ⟨b,hb⟩ := appr_dvd a n
  have ha : a = b * (↑((p : ℕ)^n) : ℤ_[p]) + m := by
    rw [mul_comm, Nat.cast_pow]; exact sub_eq_iff_eq_add.mp hb
  rw [ha, AInf.uPow_add, map_mul, log_mul (nearOne_uPow p _) (nearOne_uPow p _),
    AInf.uPow_mul_natCast, AInf.uPow_natCast, map_pow, map_pow,
    log_pow (nearOne_uPow p _), log_pow (nearOne_u p), add_smul,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  change _ ∣ _ + m * t p - _
  rw [add_sub_add_right_eq_sub, mul_comm b, mul_smul, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul, Nat.cast_pow, ← mul_sub]
  exact dvd_mul_right ..

lemma logTeich_epsPow (a : ℤ_[p]) : logTeich (epsPow p a) = a • t p := log_uPow p a

lemma isLog_uPow (a : ℤ_[p]) :
    IsLog p (algebraMap _ (ACris p) (AInf.uPow p a)) (algebraMap _ _ (a • t p)) := by
  rw [← log_uPow]
  exact (nearOne_uPow p a).isLog

/-! ### t versus [ε]−1

The divided logarithm is itself integral: already the slope
`(u^p−1)/(u−1)/p` is integral (the numerator after dividing by u−1
is the Frobenius of ξ).
-/

open InvertP

private lemma norm_slope_one :
    ‖IsLog.slope p (algebraMap _ (ACris p) (AInf.u p)) 1‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := dvd_phi_xi p
  rw [AInf.phi_xi, zero_add, AInf.xi, sub_self, zpow_zero] at hx
  change algebraMap _ _ (∑ i ∈ _, AInf.u p ^ i) = _ at hx
  apply (norm_le_one _).mpr
  refine ⟨x, ?_⟩
  simp only [IsLog.slope, pow_one, ← map_pow, ← map_sum]
  rw [hx, map_mul, map_natCast, ← pp_one, Nat.cast_one, pp_neg_mul_cancel]

private lemma norm_slope (n : ℕ) :
    ‖IsLog.slope p (algebraMap _ (ACris p) (AInf.u p)) (1+n)‖ ≤ 1 := by
  rw [IsLog.slope_add]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    (norm_slope_one p))
  rw [← zero_add n]
  refine (IsLog.slope_bound p ?_ n).trans (by rw [Nat.cast_zero, neg_zero, rad_zero])
  rw [pow_zero, pow_one]
  exact (nearOne_u p).init

lemma d_dvd_t : algebraMap _ (ACris p) (AInf.d p 1) ∣ t p := by
  obtain ⟨s,hs⟩ := IsLog.exists_slope p (nearOne_u p).init
  have hn : ‖s‖ ≤ 1 := by
    apply le_of_tendsto hs.norm
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact norm_slope p k
  obtain ⟨s,rfl⟩ := (norm_le_one _).mp hn
  refine ⟨s, injective p (regular_p p) ?_⟩
  rw [AInf.d_one, map_sub, map_one, map_mul, map_sub, map_one, mul_comm]
  exact (isLog_t p).unique (IsLog.of_slope p hs) (regular_p p)

lemma θ_t_div_d {s : ACris p}
    (hs : t p = algebraMap _ _ (AInf.d p 1) * s) : θ s = 1 := by
  have hm := congrArg (algebraMap _ (BDRPlus p)) hs
  rw [plus_t, AInf.d_one, map_mul, ← IsScalarTower.algebraMap_apply, map_sub, map_one] at hm
  have hd := BDRPlus.log_spec (BDRPlus.θ_u p) 2
  rw [← BDRPlus.t, logJet_two, ← BDRPlus.span_t, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hd
  apply Subtype.ext
  rw [θ_val]
  change _ = 1
  rw [← map_one BDRPlus.θ, ← sub_eq_zero, ← map_sub, ← Jet.t_dvd_iff,
    ← mul_dvd_mul_iff_left (BDRPlus.irreducible_t p).ne_zero, mul_sub_one,
    ← sq]
  simpa [sub_mul, ← hm] using dvd_mul_of_dvd_left hd (algebraMap _ (BDRPlus p) s)

lemma t_associated_d : Associated (t p) (algebraMap _ (ACris p) (AInf.d p 1)) := by
  obtain ⟨s,hs⟩ := d_dvd_t p
  rw [hs]
  exact associated_mul_unit_left _ _ ((isUnit_map_iff θ _).mp (by
    rw [θ_t_div_d p hs]; exact isUnit_one))

end ACris

namespace BDRPlus

lemma θ_uPow (p : Nat.Primes) (a : ℤ_[p]) :
    θ (algebraMap _ (BDRPlus p) (AInf.uPow p a)) = 1 := by
  rw [θ_ainf, AInf.θ_uPow]; rfl

lemma log_uPow (p : Nat.Primes) (a : ℤ_[p]) :
    log (algebraMap _ (BDRPlus p) (AInf.uPow p a)) = a • t p := by
  rw [IsScalarTower.algebraMap_apply _ (ACris p),
    ← ACris.plus_log (by rw [ACris.θ_ainf, AInf.θ_uPow]),
    ACris.log_uPow, algebraMap.smul, ACris.plus_t]

lemma smul_t (g : Gp p) :
    g • t p = (cyc ℚ_[p] p g : ℤ_[p]) • t p := by
  rw [t, smul_log g (θ_u p), smul_ainf, AInf.smul_u, log_uPow]
  rfl

lemma smul_lambdaArg (g : Gp p) :
    g • lambdaArg p = lambdaArg p * algebraMap _ _ (AInf.uPow p (kappa p g)) := by
  rw [lambdaArg, mul_comm (algebraMap (AInf p) _ _), ← Algebra.smul_def, smul_comm,
    smul_ainf, AInf.smul_z, map_mul, smul_mul_assoc]

lemma smul_lambda (g : Gp p) :
    g • lambda p = lambda p + kappa p g • t p := by
  rw [lambda, smul_log g (θ_lambdaArg p), smul_lambdaArg,
    log_mul (θ_lambdaArg p) (θ_uPow ..), log_uPow]

end BDRPlus

namespace BDR

lemma smul_t (g : Gp p) :
    g • t p = (cyc ℚ_[p] p g : ℤ_[p]) • t p := by
  rw [t, ← BDRPlus.algebraMap_smul, BDRPlus.smul_t, algebraMap.smul]

lemma smul_lambda (g : Gp p) :
    g • lambda p = lambda p + kappa p g • t p := by
  rw [lambda, ← BDRPlus.algebraMap_smul, BDRPlus.smul_lambda, map_add,
    algebraMap.smul]; rfl

variable (p)

lemma t_mem_acris : t p ∈ acris p := (mem_acris_iff p _).mpr ⟨_, ACris.algebraMap_t p⟩

lemma t_mem_crisPlus : t p ∈ crisPlus p := acris_crisPlus p (t_mem_acris p)

lemma t_mem_cris : t p ∈ cris p := acris_cris p (t_mem_acris p)

lemma t_mem_st : t p ∈ st p := acris_st p (t_mem_acris p)

lemma t_zpow_mem_cris (i : ℤ) : t p ^ i ∈ cris p := by
  rcases i with n|n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact (cris p).pow_mem (t_mem_cris p) _
  · rw [zpow_negSucc, ← inv_pow]
    exact (cris p).pow_mem (t_inv_mem_cris p) _

end BDR
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

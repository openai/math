module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.EnvelopeComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-!
# A_cris

Applying the period envelope construction to e(n) = v_p(n!).

Results:
* p-completeness
* bounded image in de Rham jets (integral for orders ≤ p)
* universality
* θ to the integers in C_p, with a DP bound
* existence of Frobenius
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes}

lemma BDRPlus.θ_ainf (x : AInf p) :
    θ (algebraMap _ (BDRPlus p) x) = (AInf.θ x).val := by
  obtain ⟨y,hy⟩ := TiltInt.sharp_surjective (AInf.θ x)
  rw [← hy, ← θ_teich, ← sub_eq_zero, ← map_sub, ← map_sub]
  obtain ⟨z,hz⟩ := (AInf.θ_eq_zero _).mp (show AInf.θ (x - AInf.teich y) = 0 by
    rw [map_sub, AInf.θ_teich, hy, sub_self])
  rw [hz, map_mul, map_mul, θ_xi, zero_mul]

namespace BDR

variable (p)

def dpExp : Exponent where
  e n := padicValNat p n.factorial
  superadd m n := by
    rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd).trans (by
      simpa using Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right m n))
  unbounded m := ⟨p * m, by rw [padicValNat_factorial_mul]; exact Nat.le_add_left ..⟩

lemma dpExp_le (n : ℕ) : (dpExp p).e n ≤ n :=
  padicValNat_factorial_le _ _

lemma dpExp_lt {n : ℕ} (h : 0 < n) : (dpExp p).e n < n :=
  padicValNat_factorial_lt_of_ne_zero _ h.ne'

lemma dpExp_lt_mul {n : ℕ} (h : 0 < n) :
    (p : ℕ) * (dpExp p).e n < (dpExp p).e (p*n) := by
  have := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p h.ne'
  change _ * padicValNat _ _ < padicValNat _ _
  rw [padicValNat_factorial_mul]
  rw [Nat.sub_mul, one_mul] at this
  omega

lemma dpExp_zero {n : ℕ} (h : n < p) : (dpExp p).e n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (dpExp p).zero
  have h' : ((p : ℕ)-1) * (dpExp p).e n < n :=
    sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn
  by_contra! hz
  have := Nat.mul_le_mul_left ((p : ℕ)-1) (Nat.one_le_iff_ne_zero.mpr hz)
  omega

lemma dpExp_unit (n : ℕ) :
    Associated ((p : ℤ_[p])^(dpExp p).e n) (n.factorial : ℤ_[p]) := by
  have hx : (n.factorial : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hv : (n.factorial : ℤ_[p]).valuation = (dpExp p).e n := by
    rw [← Int.natCast_inj, ← PadicInt.valuation_coe, PadicInt.coe_natCast,
      Padic.valuation_natCast]; rfl
  refine ⟨PadicInt.unitCoeff hx, ?_⟩
  rw [mul_comm, ← hv]
  exact (PadicInt.unitCoeff_spec hx).symm

private lemma dp_unit (n : ℕ) :
    ∃ u : (AInf p)ˣ,
      (dpExp p).atom p n = dp p n * algebraMap _ _ u.val := by
  have hd := (dpExp_unit p n).map (algebraMap _ (AInf p))
  rw [map_pow, map_natCast, map_natCast] at hd
  obtain ⟨u,hu⟩ := hd
  have h := congrArg (algebraMap _ (BDR p)) hu
  rw [map_mul, map_pow, map_natCast, map_natCast] at h
  refine ⟨u, mul_left_cancel₀ (p_pow_ne_zero p ((dpExp p).e n)) ?_⟩
  rw [(dpExp p).mul_atom, mul_left_comm, h, dp, map_pow,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

lemma raw_dpExp : (dpExp p).raw p = divided p := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨n,rfl⟩
    obtain ⟨u,hu⟩ := dp_unit p n
    rw [hu]
    exact (divided p).mul_mem (Algebra.subset_adjoin ⟨_,rfl⟩) ((divided p).algebraMap_mem _)
  apply Algebra.adjoin_le
  rintro _ ⟨n,rfl⟩
  obtain ⟨u,hu⟩ := dp_unit p n
  have h := ((dpExp p).raw p).mul_mem ((dpExp p).atom_mem_raw p n)
    (((dpExp p).raw p).algebraMap_mem u⁻¹.val)
  rwa [hu, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] at h

lemma wide_dpExp : (dpExp p).wide p = dpHat p := by
  ext x
  rw [Exponent.mem_wide, mem_dpHat, raw_dpExp]

lemma env_dpExp : (dpExp p).env p = acris p := by
  ext x
  simp only [Exponent.mem_env, mem_acris, raw_dpExp, Exponent.mem_modWide, wide_dpExp]

end BDR

namespace ACris

open BDR

variable (p)

lemma isEnv : IsEnv p (dpExp p) (ACris p) where
  inj := ACris.inj p
  env x := by rw [env_dpExp, mem_acris_iff]

instance : IsAdicComplete (Ideal.span {(p : ACris p)}) (ACris p) :=
  (isEnv p).complete

lemma regular_p : IsRegular (p : ACris p) :=
  IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero)

variable {p}

lemma norm_jet (n : ℕ) (x : ACris p) :
    ‖algebraMap _ (Jet p n) x‖ ≤
      (‖(p : ℚ_[p])‖ ^ (dpExp p).e (n-1))⁻¹ :=
  (isEnv p).norm_jet n x

lemma norm_jet_le_one {n : ℕ} (hn : n ≤ p) (x : ACris p) :
    ‖algebraMap _ (Jet p n) x‖ ≤ 1 := by
  have hn' : n-1 < p := by have := p.2.pos; omega
  simpa [dpExp_zero p hn'] using norm_jet n x

lemma approx (x : ACris p) (m : ℕ) :
    ∃ y, (p : ACris p)^m ∣ x-y ∧ ∃ (n : ℕ) (a : AInf p),
      algebraMap _ _ a = (p : ACris p)^n * y :=
  (isEnv p).approx x m

section

variable {R : Type*} [CommRing R]

lemma hom_ext [IsHausdorff (Ideal.span {(p : R)}) R] (hp : IsRegular (p : R))
    (f g : ACris p →+* R)
    (he : ∀ x : AInf p, f (algebraMap _ _ x) = g (algebraMap _ _ x)) :
    f = g :=
  (isEnv p).hom_ext hp f g he

variable [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : IsRegular (p : R))
  (f : AInf p →+* R) (hf : (p : R) ∣ f (AInf.xi p 0))

include hp hf in
lemma exists_lift : ∃ g : ACris p →+* R, ∀ x, g (algebraMap _ _ x) = f x :=
  (isEnv p).exists_lift hp f fun n =>
    (pow_dvd_pow _ (dpExp_le p n)).trans (pow_dvd_pow_of_dvd hf _)

/-- Special case of universality. -/
@[no_expose] def lift : ACris p →+* R := (exists_lift hp f hf).choose

lemma lift_ainf (x : AInf p) : lift hp f hf (algebraMap _ _ x) = f x :=
  (exists_lift hp f hf).choose_spec x

end

lemma hom_ext_bounded {R : Type*} [SeminormedCommRing R] [T0Space R]
    [NormedAlgebra ℚ_[p] R] (f g : ACris p →+* R)
    (hf : ∃ C, ∀ x, ‖f x‖ ≤ C) (hg : ∃ C, ∀ x, ‖g x‖ ≤ C)
    (he : ∀ x : AInf p, f (algebraMap _ _ x) = g (algebraMap _ _ x)) :
    f = g :=
  (isEnv p).hom_ext_bounded f g hf hg he

/-! ## Fontaine's map -/

private lemma θ_int (x : ACris p) : ‖BDRPlus.θ (algebraMap _ (BDRPlus p) x)‖ ≤ 1 := by
  rw [← Jet.θ_algebraMap (n := 1), ← IsScalarTower.algebraMap_apply]
  exact (Jet.norm_θ_le _).trans (norm_jet_le_one p.2.one_lt.le x)

@[no_expose] def θ : ACris p →+* CpInt p :=
  (BDRPlus.θ.toRingHom.comp (algebraMap _ _)).codRestrict (localSubring (Cp p)) θ_int

lemma θ_val (x : ACris p) : (θ x).val = BDRPlus.θ (algebraMap _ _ x) := by rfl

lemma θ_ainf (x : AInf p) : θ (algebraMap _ (ACris p) x) = AInf.θ x := by
  apply Subtype.ext
  rw [θ_val, ← IsScalarTower.algebraMap_apply, BDRPlus.θ_ainf]

lemma θ_surjective (p : Nat.Primes) : Function.Surjective (θ (p := p)) := by
  intro x
  obtain ⟨x,rfl⟩ := AInf.θ_surjective p x
  exact ⟨_, θ_ainf x⟩

/-! ## Frobenius and divided powers -/

variable (p)

abbrev atom := (isEnv p).atom

lemma atom_zero : atom p 0 = 1 := by
  apply ACris.inj p
  rw [IsEnv.map_atom, Exponent.atom_zero, map_one]

lemma mul_atom (n : ℕ) :
    (p : ACris p)^(dpExp p).e n * atom p n =
      algebraMap _ _ (AInf.xi p 0) ^ n := by
  rw [IsEnv.mul_atom, map_pow]

lemma dvd_xi_pow :
    (p : ACris p) ∣ algebraMap _ (ACris p) (AInf.xi p 0) ^ (p : ℕ) := by
  have h := dpExp_lt_mul p (n := 1) one_pos
  rw [mul_one] at h
  rw [← mul_atom]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

lemma dvd_atom_pow {n : ℕ} (hn : 0 < n) :
    (p : ACris p) ∣ atom p n ^ (p : ℕ) := by
  rw [← regular_cancel ((regular_p p).pow ((p : ℕ) * (dpExp p).e n)),
    ← pow_succ, pow_mul', ← mul_pow, mul_atom, ← pow_mul', ← mul_atom]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (dpExp_lt_mul p hn)) _

lemma θ_xi :
    θ (algebraMap _ (ACris p) (AInf.xi p 0)) = 0 := by rw [θ_ainf, AInf.θ_xi]

lemma θ_atom {n : ℕ} (hn : 0 < n) : θ (atom p n) = 0 := by
  have h := congrArg θ (mul_atom p n)
  rw [map_mul, map_pow, map_pow, map_natCast, θ_xi, zero_pow hn.ne'] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))

variable {p}

lemma phi_ainf_mod (x : AInf p) :
    (p : ACris p) ∣ algebraMap _ _ (AInf.phi x) -
      algebraMap _ (ACris p) x ^ (p : ℕ) := by
  rw [← map_pow, ← map_sub, ← map_natCast (algebraMap (AInf p) (ACris p))]
  apply map_dvd
  rw [← AInf.red_eq_zero, map_sub, map_pow, AInf.red_phi, TiltInt.phi_apply, sub_self]

lemma dvd_phi_xi (p : Nat.Primes) :
    (p : ACris p) ∣ algebraMap _ _ (AInf.phi (AInf.xi p 0)) :=
  (dvd_iff_dvd_of_dvd_sub (phi_ainf_mod (AInf.xi p 0))).mpr (dvd_xi_pow p)

/-- Frobenius lift. -/
def LiftPhi (F : ACris p →+* ACris p) : Prop :=
  ∀ x : AInf p, F (algebraMap _ _ x) = algebraMap _ _ (AInf.phi x)

lemma exists_phi (p : Nat.Primes) : ∃ F, LiftPhi (p := p) F :=
  exists_lift (regular_p p) ((algebraMap _ _).comp AInf.phi.toRingHom) (dvd_phi_xi p)

namespace LiftPhi

variable {F : ACris p →+* ACris p} (hF : LiftPhi F)
include hF

lemma dvd_atom {n : ℕ} (hn : 0 < n) : (p : ACris p) ∣ F (atom p n) := by
  have h := congrArg F (mul_atom p n)
  rw [map_mul, map_pow, map_pow, map_natCast, hF] at h
  rw [← regular_cancel ((regular_p p).pow ((dpExp p).e n)), h, ← pow_succ]
  exact (pow_dvd_pow _ (dpExp_lt p hn)).trans (pow_dvd_pow_of_dvd (dvd_phi_xi p) _)

lemma mod (x : ACris p) : (p : ACris p) ∣ F x - x^(p : ℕ) := by
  let P (x : ACris p) := (p : ACris p) ∣ F x - x^(p : ℕ)
  have hadd {x y} (hx : P x) (hy : P y) : P (x+y) := by
    unfold P; rw [map_add, add_pow_prime_eq p.2, ← sub_sub, add_sub_add_comm]
    exact dvd_sub (dvd_add hx hy)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
  refine (isEnv p).induction (P := P) ?_ hadd ?_ x
  · intro n a
    change P (atom p n * _)
    rcases eq_or_ne n 0 with rfl | hn
    · unfold P; rw [atom_zero, one_mul, hF]
      exact phi_ainf_mod a
    · unfold P; rw [map_mul, mul_pow]
      exact dvd_sub (dvd_mul_of_dvd_left (hF.dvd_atom (Nat.pos_of_ne_zero hn)) _)
        (dvd_mul_of_dvd_left (dvd_atom_pow p (Nat.pos_of_ne_zero hn)) _)
  intro x hx
  obtain ⟨y,hy,hpy⟩ := hx 1
  rw [pow_one] at hy
  rw [← sub_add_cancel x y]
  apply hadd _ hpy
  have := map_dvd F hy
  rw [map_natCast] at this
  exact dvd_sub this (hy.trans (dvd_pow_self _ p.2.ne_zero))

lemma approx_ainf (x : ACris p) :
    ∃ a : AInf p, AInf.θ a = θ x ∧ (p : ACris p) ∣ F (x - algebraMap _ _ a) := by
  let P (x : ACris p) :=
    ∃ a : AInf p, AInf.θ a = θ x ∧ (p : ACris p) ∣ F (x - algebraMap _ _ a)
  have hadd {x y} (hx : P x) (hy : P y) : P (x+y) := by
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb, map_add], by
      rw [map_add, add_sub_add_comm, map_add]; exact dvd_add ha' hb'⟩
  refine (isEnv p).induction (P := P) ?_ hadd ?_ x
  · intro n a
    change P (atom p n * _)
    rcases eq_or_ne n 0 with rfl | hn
    · rw [atom_zero, one_mul]
      exact ⟨a, (θ_ainf a).symm, by simp⟩
    · exact ⟨0, by rw [map_zero, map_mul, θ_atom p (Nat.pos_of_ne_zero hn), zero_mul], by
        rw [map_zero, sub_zero, map_mul]
        exact dvd_mul_of_dvd_left (hF.dvd_atom (Nat.pos_of_ne_zero hn)) _⟩
  intro x hx
  obtain ⟨y,hy,hpy⟩ := hx 1
  rw [pow_one] at hy
  obtain ⟨z,hz⟩ := hy
  rw [sub_eq_iff_eq_add.mp hz]
  apply hadd _ hpy
  obtain ⟨a,ha⟩ := AInf.θ_surjective p (θ z)
  exact ⟨(p : AInf p)*a, by rw [map_mul, map_mul, map_natCast, map_natCast, ha], by
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast]; exact dvd_mul_right _ _⟩

lemma dvd_of_zero {x : ACris p} (hx : θ x = 0) : (p : ACris p) ∣ F x := by
  obtain ⟨a,ha,h⟩ := hF.approx_ainf x
  obtain ⟨b,rfl⟩ := (AInf.θ_eq_zero a).mp (ha.trans hx)
  rw [map_sub, map_mul, map_mul, hF] at h
  exact (dvd_iff_dvd_of_dvd_sub h).mpr (dvd_mul_of_dvd_left (dvd_phi_xi p) _)

lemma dvd {x : ACris p} (hx : (p : CpInt p) ∣ θ x) : (p : ACris p) ∣ F x := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨y,rfl⟩ := θ_surjective p a
  have := hF.dvd_of_zero (x := x - (p : ACris p)*y)
    (by rw [map_sub, ha, map_mul, map_natCast, sub_self])
  rw [map_sub, map_mul, map_natCast] at this
  exact (dvd_iff_dvd_of_dvd_sub this).mpr (dvd_mul_right ..)

end LiftPhi

lemma dvd_pow {x : ACris p} (hx : (p : CpInt p) ∣ θ x) :
    (p : ACris p) ∣ x ^ (p : ℕ) := by
  obtain ⟨F,hF⟩ := exists_phi p
  exact (dvd_iff_dvd_of_dvd_sub (hF.mod x)).mp (hF.dvd hx)

lemma pd {x : ACris p} (hx : (p : CpInt p) ∣ θ x) :
    ∃ y, x ^ (p : ℕ) = (p : ACris p) * y ∧ (p : CpInt p) ∣ θ y := by
  obtain ⟨y,hy⟩ := dvd_pow hx
  refine ⟨y,hy,?_⟩
  rw [← regular_cancel (.of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero)),
    ← sq, ← map_natCast (θ (p := p)), ← map_mul, ← hy, map_pow, map_natCast]
  exact (pow_dvd_pow _ p.2.two_le).trans (pow_dvd_pow_of_dvd hx _)

lemma mem_jacobson {x : ACris p} (hx : (p : CpInt p) ∣ θ x) :
    x ∈ (⊥ : Ideal (ACris p)).jacobson :=
  Ideal.isRadical_jacobson ⊥ ⟨p, IsAdicComplete.le_jacobson_bot _
    (Ideal.mem_span_singleton.mpr (dvd_pow hx))⟩

instance : IsLocalHom (θ (p := p)) := by
  constructor
  intro x hx
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨y,rfl⟩ := θ_surjective p y
  have hj := mem_jacobson (x := x*y-1) (by
    rw [map_sub, map_mul, hy, map_one, sub_self]
    exact dvd_zero _)
  have := Ideal.mem_jacobson_bot.mp hj 1
  rw [mul_one, sub_add_cancel] at this
  exact isUnit_of_mul_isUnit_left this

instance : IsLocalRing (ACris p) := θ.domain_isLocalRing

end ACris
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

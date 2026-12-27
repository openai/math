module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.AInfTop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltExtra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ValpInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.WittLift.WittLift

/-!
# Fontaine's θ and the leg primes
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf

variable {p : Nat.Primes}

lemma smul_algebraMap (g : Gp p) (x : ℤ_[p]) :
    g • algebraMap _ (AInf p) x = algebraMap _ (AInf p) x :=
  commutes_padic (MulSemiringAction.toRingHom _ (AInf p) g) x

lemma phi_algebraMap (x : ℤ_[p]) :
    phi (algebraMap _ (AInf p) x) = algebraMap _ (AInf p) x :=
  commutes_padic phi x

lemma phi_zpow_algebraMap (i : ℤ) (x : ℤ_[p]) :
    (phi^i) (algebraMap _ (AInf p) x) = algebraMap _ (AInf p) x :=
  commutes_padic (phi^i) x

lemma pair {x : AInf p} (hx : red x ≠ 0) : Pair (p : AInf p) x where
  regular := .of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero)
  mod a := by rw [← red_eq_zero, ← red_eq_zero, map_mul, mul_eq_zero_iff_left hx]; exact id

lemma teich_mod (x : AInf p) : (p : AInf p) ∣ x - teich (red x) := by
  rw [← red_eq_zero, map_sub, red_teich, sub_self]

lemma ringHom_ext {R : Type*} [CommRing R] [IsHausdorff (Ideal.span {(p : R)}) R]
    (f g : AInf p →+* R) (h : ∀ a, f (teich a) = g (teich a)) : f = g := by
  refine RingHom.ext fun x => adic_eq (p : R) (fun n => ?_)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨b,hb⟩ := teich_mod x
    rw [sub_eq_iff_eq_add.mp hb, map_add, map_add, h, add_sub_add_right_eq_sub,
      map_mul, map_mul, map_natCast, map_natCast, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ (ih b)

private theorem exists_theta (p : Nat.Primes) :
    ∃ f : AInf p →+* CpInt p, ∀ x, f (teich x) = TiltInt.sharp x := by
  let q := Ideal.Quotient.mk (Ideal.span {(p : CpInt p)})
  have : IsAdicComplete (RingHom.ker q) (CpInt p) := by
    rw [Ideal.mk_ker]; infer_instance
  let s : TiltInt p →+* _ :=
    { q.toMonoidWithZeroHom.comp TiltInt.sharp with
      map_add' := fun x y => by
        change q _ = q _ + q _
        rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact TiltInt.sharp_add_mod x y }
  obtain ⟨u,hu⟩ := WittLift.existence (p := p) q Ideal.Quotient.mk_surjective s
  let f := u.comp toWitt.toRingHom
  refine ⟨f, WittLift.unique_perfect (p := p) q ?_ (fun x => f (teich x))
    TiltInt.sharp (fun _ => by rw [map_pow, map_pow]) (fun _ => map_pow ..) ?_⟩
  · rw [← map_natCast s, CharP.cast_eq_zero (TiltInt p), map_zero]
  · intro x
    change q (u (toWitt (teich x))) = s x
    rw [← RingHom.comp_apply, hu, RingHom.comp_apply, constantCoeff_toWitt, red_teich]

/-- Fontaine's θ. -/
def θ : AInf p →+* CpInt p := (exists_theta p).choose

lemma θ_teich (x : TiltInt p) : θ (teich x) = TiltInt.sharp x :=
  (exists_theta p).choose_spec x

lemma θ_mod (x : AInf p) : (p : CpInt p) ∣ θ x - TiltInt.sharp (red x) := by
  rw [← θ_teich, ← map_sub, ← map_natCast θ]
  exact map_dvd _ (teich_mod x)

lemma θ_surjective (p : Nat.Primes) : Function.Surjective (θ (p := p)) := by
  intro y
  obtain ⟨x, rfl⟩ := TiltInt.sharp_surjective y
  exact ⟨_, θ_teich x⟩

lemma θ_algebraMap (x : ℤ_[p]) :
    θ (algebraMap _ (AInf p) x) = algebraMap _ (CpInt p) x :=
  commutes_padic θ x

lemma θ_smul (g : Gp p) (x : AInf p) : θ (g • x) = g • θ x := by
  refine DFunLike.congr_fun (ringHom_ext (θ.comp (MulSemiringAction.toRingHom _ _ g))
    ((MulSemiringAction.toRingHom _ _ g).comp θ) ?_) x
  intro a
  change θ (g • teich a) = g • θ (teich a)
  rw [← teich_smul, θ_teich, TiltInt.sharp_smul, θ_teich]

instance : IsLocalHom (θ (p := p)) := .of_surjective _ (θ_surjective p)

lemma dvd_θ (x : AInf p) : (p : CpInt p) ∣ θ x ↔ 1 ≤ Tilt.v (red x).val := by
  rw [dvd_iff_dvd_of_dvd_sub (θ_mod x), ← valp_le_iff_dvd p, TiltInt.coe_sharp,
    Tilt.valp_sharp]
  simp

lemma red_ne_zero_of_v {x : AInf p} {r : ℝ} (h : Tilt.v (red x).val = r) :
    red x ≠ 0 := by
  have : Tilt.v (red x).val < ⊤ := by rw [h]; exact WithTop.coe_lt_top _
  intro he
  rw [he] at this
  exact (valp_lt_top p).mp this rfl

lemma ne_zero_of_red {x : AInf p} (h : red x ≠ 0) : x ≠ 0 := by
  rintro rfl; exact h (map_zero _)

lemma θ_eq_zero_iff {a : AInf p} (ha : θ a = 0) (hv : Tilt.v (red a).val = 1)
    (x : AInf p) : θ x = 0 ↔ a ∣ x := by
  refine (pair (red_ne_zero_of_v (r := 1) hv)).kernel θ ?_ ha ?_ x
  · rw [map_natCast]; exact .of_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero)
  · intro y hy
    have hd : red a ∣ red y := by
      rw [← valp_le_iff_dvd p, hv, ← dvd_θ, hy]
      exact dvd_zero _
    obtain ⟨c,hc⟩ := hd
    exact ⟨teich c, by rw [← red_eq_zero, map_sub, map_mul, red_teich, hc, sub_self]⟩

variable (p)

lemma θ_zPow (r : ℚ≥0) :
    (θ (zPow p r)).val = algebraMap _ (Cp p) (pPower p r) := by
  rw [zPow, θ_teich, TiltInt.coe_sharp, sharp_pFlatPow]

lemma θ_z : θ (z p) = (p : CpInt p) := by rw [z, θ_teich, sharp_pFlat]

lemma θ_u : θ (u p) = 1 := by rw [u, θ_teich, epsilon, sharp_epsPow]

lemma θ_d_one : θ (d p 1) = 0 := by rw [d_one, map_sub, θ_u, map_one, sub_self]

lemma θ_z_sub : θ (z p - (p : AInf p)) = 0 := by rw [map_sub, θ_z, map_natCast, sub_self]

lemma v_red_z_sub : Tilt.v (red (z p - (p : AInf p))).val = 1 := by
  rw [map_sub, map_natCast, CharP.cast_eq_zero, sub_zero, red_z, v_pFlat]

variable {p}

lemma θ_eq_zero_iff_z (x : AInf p) : θ x = 0 ↔ z p - (p : AInf p) ∣ x :=
  θ_eq_zero_iff (θ_z_sub p) (v_red_z_sub p) x

lemma continuous_of_ker (S : Type*) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    (hadic : IsAdic (Ideal.span {(p : S)}))
    (f : AInf p →+* S) {x : AInf p} (hx : red x ≠ 0) (hf : f x = 0) : Continuous f := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  intro s hs
  obtain ⟨n, hn⟩ := (isAdic_iff.mp hadic).2 s hs
  let I := (Ideal.span {(p : S)})^n
  have ho : IsOpen (I.comap f : Set (AInf p)) := by
    refine isOpen_of_red _ hx ?_ (n := n) ?_
    · rw [Ideal.mem_comap, hf]; exact I.zero_mem
    · rw [Ideal.mem_comap, map_pow, map_natCast]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
  rw [Filter.mem_map]
  exact Filter.mem_of_superset (ho.mem_nhds ((I.comap f).zero_mem))
    (fun _ h => hn h)

lemma continuous_θ (p : Nat.Primes) : Continuous (θ (p := p)) :=
  continuous_of_ker _ (LocalInt.isAdic_p _ _) θ
    (red_ne_zero_of_v (r := 1) (v_red_z_sub p)) (θ_z_sub p)

lemma phi_inv_teich_coord (n : ℕ) (x : TiltInt p) :
    (θ ((phi^(-(n : ℤ))) (teich x))).val = Tilt.coord n x.val := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, neg_zero, zpow_zero, RingAut.one_apply,
      θ_teich, TiltInt.coe_sharp]
  | succ n ih =>
    obtain ⟨x, rfl⟩ := TiltInt.phi.surjective x
    rw [← phi_teich, ← RingAut.mul_apply, ← zpow_add_one]
    rw [show -(↑(n+1) : ℤ) + 1 = -n by omega, ih, TiltInt.phi_apply]
    change _ = Tilt.coord _ (x.val ^ (p : ℕ))
    rw [map_pow, Tilt.coord_succ_pow]

variable (p)

lemma θ_d_zeta (n : ℕ) :
    (θ (d p (1-n))).val = algebraMap _ (Cp p) (zeta p n) - 1 := by
  rw [d, show (1-(n : ℤ))-1 = -n by omega, u, map_sub, map_one]
  change (θ _).val - 1 = _
  rw [phi_inv_teich_coord, epsilon_coord]

lemma θ_d_zero_ne_zero : θ (d p 0) ≠ 0 := by
  intro h
  have hz := θ_d_zeta p 1
  rw [Nat.cast_one, sub_self, h] at hz
  have he : zeta p 1 = 1 :=
    (algebraMap _ (Cp p)).injective (by rw [map_one]; exact sub_eq_zero.mp hz.symm)
  exact (zeta_primitive p 1).ne_one (by rw [pow_one]; exact p.2.one_lt) he

lemma θ_xi : θ (xi p 0) = 0 :=
  (mul_eq_zero.mp (by rw [← map_mul, d_mul_xi, zero_add, θ_d_one])).resolve_left
    (θ_d_zero_ne_zero p)

lemma θ_xi_one : θ (xi p 1) = (p : CpInt p) := by
  simp [xi, θ_u]

lemma phi_xi (j : ℤ) : phi (xi p j) = xi p (j+1) := by
  rw [← phi_zpow_xi, zpow_one]

lemma phi_d (j : ℤ) : phi (d p j) = d p (j+1) := by
  rw [← phi_zpow_d, zpow_one]

lemma phi_z : phi (z p) = z p ^ (p : ℕ) := by
  rw [z, phi_teich, TiltInt.phi_apply, map_pow]

lemma associated_xi_zero : Associated (xi p 0) (z p - (p : AInf p)) := by
  obtain ⟨a, ha⟩ := (θ_eq_zero_iff_z _).mp (θ_xi p)
  have hu : IsUnit a := by
    rw [← isUnit_map_iff phi, ← isUnit_map_iff θ]
    have hp := congrArg (fun x => θ (phi x)) ha
    rw [phi_xi, zero_add, θ_xi_one, map_mul, map_sub, map_natCast, phi_z,
      map_mul, map_sub, map_natCast, map_pow, θ_z] at hp
    have hd : (p : CpInt p) ∣ (p : CpInt p) ^ (p : ℕ) - (p : CpInt p) :=
      dvd_sub (dvd_pow_self _ p.2.ne_zero) (dvd_refl _)
    obtain ⟨b, hb⟩ := hd
    refine IsUnit.of_mul_eq_one b ?_
    apply mul_left_cancel₀ (show (p : CpInt p) ≠ 0 from Nat.cast_ne_zero.mpr p.2.ne_zero)
    rw [mul_comm _ b, ← mul_assoc, ← hb, mul_one]
    exact hp.symm
  exact Associated.symm ⟨hu.unit, ha.symm⟩

lemma associated_xi (j : ℤ) :
    Associated (xi p j) (zPow p ((p : ℚ≥0)^j) - (p : AInf p)) := by
  have h := (associated_xi_zero p).map (phi^j)
  rwa [phi_zpow_xi, zero_add, map_sub, phi_zpow_z, map_natCast] at h

lemma valp_red_xi (j : ℤ) :
    Tilt.v (red (xi p j)).val = ↑((p : ℝ)^j) := by
  have h := (associated_xi p j).map red
  rw [map_sub, red_zPow, map_natCast, CharP.cast_eq_zero (TiltInt p), sub_zero,
    ← valp_eq_iff_associated p, v_pFlatPow, NNRat.cast_zpow, NNRat.cast_natCast] at h
  exact h

lemma red_xi_ne_zero (j : ℤ) : red (xi p j) ≠ 0 :=
  red_ne_zero_of_v (valp_red_xi p j)

lemma red_d_ne_zero (j : ℤ) : red (d p j) ≠ 0 := by
  intro h
  rw [d, map_sub, map_one, sub_eq_zero] at h
  exact red_xi_ne_zero p j (by simp [xi, h, CharP.cast_eq_zero])

lemma red_xi_eq (j : ℤ) : red (xi p j) = red (d p j) ^ ((p : ℕ)-1) := by
  apply mul_left_cancel₀ (red_d_ne_zero p j)
  rw [← pow_succ', Nat.sub_add_cancel p.2.one_lt.le, ← map_mul, d_mul_xi, ← phi_d,
    red_phi, TiltInt.phi_apply]

lemma valp_red_d (j : ℤ) :
    Tilt.v (red (d p j)).val = ↑((p : ℝ)^j / (p-1 : ℝ)) := by
  apply (nsmul_right_inj (show (p : ℕ)-1 ≠ 0 from Nat.sub_ne_zero_of_lt p.2.one_lt)).mp
  rw [← AddValuation.map_pow]
  change Tilt.v (red (d p j) ^ ((p : ℕ)-1)).val = _
  have hp : (p : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast p.2.one_lt.ne')
  rw [← red_xi_eq, valp_red_xi, ← WithTop.coe_nsmul, nsmul_eq_mul,
    Nat.cast_sub p.2.one_lt.le, Nat.cast_one, mul_div_cancel₀ _ hp]

lemma d_ne_zero (j : ℤ) : d p j ≠ 0 :=
  ne_zero_of_red (red_d_ne_zero p j)

lemma xi_ne_zero (j : ℤ) : xi p j ≠ 0 :=
  ne_zero_of_red (red_xi_ne_zero p j)

variable {p}

lemma θ_eq_zero (x : AInf p) : θ x = 0 ↔ xi p 0 ∣ x :=
  θ_eq_zero_iff (θ_xi p) (by rw [valp_red_xi, zpow_zero]; rfl) x

lemma ker_θ (p : Nat.Primes) :
    RingHom.ker θ = Ideal.span {xi p 0} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, θ_eq_zero]

/-- Evaluation at leg p^j. -/
@[expose] def leg (j : ℤ) : AInf p →+* CpInt p :=
  θ.comp (phi^(-j)).toRingHom

lemma leg_apply (j : ℤ) (x : AInf p) : leg j x = θ ((phi^(-j)) x) := rfl

lemma leg_eq_zero (j : ℤ) (x : AInf p) : leg j x = 0 ↔ xi p j ∣ x := by
  rw [leg_apply, θ_eq_zero, ← map_dvd_iff (phi^(-j)) (a := xi p j), phi_zpow_xi,
    add_neg_cancel]

lemma leg_smul (j : ℤ) (g : Gp p) (x : AInf p) :
    leg j (g • x) = g • leg j x := by
  rw [leg_apply, leg_apply, phi_zpow_smul, θ_smul]

lemma leg_algebraMap (j : ℤ) (x : ℤ_[p]) :
    leg j (algebraMap _ (AInf p) x) = algebraMap _ (CpInt p) x :=
  commutes_padic _ _

variable (p)

lemma leg_surjective (j : ℤ) : Function.Surjective (leg (p := p) j) :=
  (θ_surjective p).comp (phi^(-j)).surjective

lemma continuous_leg (j : ℤ) : Continuous (leg (p := p) j) :=
  continuous_of_ker _ (LocalInt.isAdic_p _ _) _ (red_xi_ne_zero p j)
    ((leg_eq_zero _ _).mpr (dvd_refl _))

lemma xi_prime (j : ℤ) : Prime (xi p j) := by
  refine ⟨xi_ne_zero p j, fun h => ?_, fun a b => ?_⟩
  · have h0 := (leg_eq_zero j 1).mpr h.dvd
    rw [map_one] at h0
    exact one_ne_zero h0
  · simp [← leg_eq_zero]

lemma xi_dvd_d (i j : ℤ) : xi p i ∣ d p j ↔ i < j := by
  have mono : ∀ a b : ℤ, a ≤ b → d p a ∣ d p b := by
    intro a b h
    induction b, h using Int.leInduction with
    | base => exact dvd_refl _
    | succ b _ ih => exact ih.trans ⟨_, (d_mul_xi p b).symm⟩
  constructor
  · intro h
    by_contra! he
    have hd := h.trans (mono j i he)
    rw [← leg_eq_zero, leg_apply, phi_zpow_d, add_neg_cancel] at hd
    exact θ_d_zero_ne_zero p hd
  · intro h
    exact dvd_trans (by rw [← d_mul_xi]; exact dvd_mul_left ..) (mono (i+1) j h)

lemma associated_xi_iff (i j : ℤ) : Associated (xi p i) (xi p j) ↔ i = j := by
  constructor
  · intro h
    have hij := (xi_dvd_d p _ _).mp (h.dvd.trans ((xi_dvd_d p _ _).mpr (lt_add_one j)))
    have hji := (xi_dvd_d p _ _).mp (h.dvd'.trans ((xi_dvd_d p _ _).mpr (lt_add_one i)))
    omega
  · rintro rfl
    exact Associated.refl _

lemma xi_dvd_xi (i j : ℤ) : xi p i ∣ xi p j ↔ i = j :=
  ((xi_prime p i).dvd_prime_iff_associated (xi_prime p j)).trans (associated_xi_iff p i j)

lemma smul_xi_associated (g : Gp p) (j : ℤ) : Associated (g • xi p j) (xi p j) := by
  have h (g : Gp p) : xi p j ∣ g • xi p j := by
    rw [← leg_eq_zero, leg_smul, (leg_eq_zero _ _).mpr (dvd_refl _), smul_zero]
  refine associated_of_dvd_dvd ?_ (h g)
  have hh : g • xi p j ∣ g • g⁻¹ • xi p j :=
    map_dvd (MulSemiringAction.toRingHom _ _ g) (h g⁻¹)
  rwa [smul_inv_smul] at hh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf

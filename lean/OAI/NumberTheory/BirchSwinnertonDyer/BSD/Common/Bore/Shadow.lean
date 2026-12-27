module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Purity obstruction for eigenvectors

We transfer characteristic-free annihilator identities from rational
Tate modules along "shadow" characters, including mod p. At a good
place q, if a value at Frobenius is to coincide with q^k up to a
bounded root of unity, the two rational polynomial conditions are
coprime. Clear denominators in the Bezout identity and transfer:
this is impossible except in finitely many characteristics.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore

open Polynomial Filter

variable (A : AV ℚ) (p : Nat.Primes)
variable {F : Type*} [Field F]

/-- Each value behaves separately like an eigenvalue, in the given residue coefficient field. -/
def Shadow (χ : 𝒢 →* Fˣ) : Prop :=
  ∀ (σ : 𝒢) (P : ℤ[X]), aeval (A.ρV p σ) P = 0 → aeval (χ σ).val P = 0

theorem shadow_vp (x : A.Vp p) (hx : x ≠ 0) (χ : 𝒢 →* ℚ_[p]ˣ)
    (hχ : ∀ σ, A.ρV p σ x = (χ σ).val • x) : Shadow A p χ := by
  intro σ P hP
  have e : (aeval (A.ρV p σ) P) x = aeval (χ σ).val P • x := by
    clear hP
    induction P using Polynomial.induction_on with
    | C n =>
      rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      rw [smul_assoc, one_smul]
      rfl
    | add P Q h k =>
      rw [map_add, map_add, LinearMap.add_apply, h, k, add_smul]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval (χ σ).val), aeval_X, aeval_X,
        Module.End.mul_apply, hχ, map_smul, ih, smul_comm, mul_smul]
  rw [hP, LinearMap.zero_apply] at e
  exact (smul_eq_zero.mp e.symm).resolve_right hx

abbrev Points := A.pts (AlgebraicClosure ℚ)

theorem shadow_mod (x : Points A) (hx : x ≠ 0) (hpx : p.val • x = 0)
    (χ : 𝒢 →* (ZMod p)ˣ)
    (hχ : ∀ σ, σ • x = (χ σ).val.val • x) : Shadow A p χ := by
  intro σ P hP
  let proj : A.Tp p →+ Points A :=
    { toFun := fun t => t 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let i : A.Tp p →ₗ[ℤ_[p]] A.Vp p := (TensorProduct.mk _ _ _) 1
  have hi : Function.Injective i := Module.Flat.tensorProduct_mk_injective _ _ _
  obtain ⟨t,htL⟩ := A.surjective_proj p 1 ⟨x,by simpa using hpx⟩
  have ht : proj t = x := congrArg Subtype.val htL
  let a : ℤ := (χ σ).val.val
  have eh : σ • x = a • x := by simpa only [a, natCast_zsmul] using hχ σ
  have lift (Q : ℤ[X]) : ∃ s : A.Tp p, proj s = aeval a Q • x ∧
      i s = aeval (A.ρV p σ) Q (i t) := by
    induction Q using Polynomial.induction_on with
    | C n =>
      refine ⟨n • t, ?_, ?_⟩
      · rw [map_zsmul, ht, aeval_C]
        rfl
      · rw [map_zsmul, aeval_C, Algebra.algebraMap_eq_smul_one]
        rfl
    | add Q R h k =>
      obtain ⟨s,hs,hs'⟩ := h
      obtain ⟨u,hu,hu'⟩ := k
      exact ⟨s + u, by rw [map_add,hs,hu,map_add,add_smul], by simp [hs',hu']⟩

    | monomial n b ih =>
      obtain ⟨s,hs,hs'⟩ := ih
      rw [pow_succ, ← mul_assoc, mul_comm _ X]
      refine ⟨A.ρT p σ s, ?_, ?_⟩
      · change σ • proj s = _
        rw [hs, smul_comm, eh, smul_comm _ a, map_mul _ X, aeval_X, mul_smul]
      · rw [map_mul, aeval_X, Module.End.mul_apply, ← hs']
        rfl
  obtain ⟨s,hs,hs'⟩ := lift P
  rw [hP, LinearMap.zero_apply] at hs'
  rw [show s = 0 by exact hi (hs'.trans (map_zero i).symm), map_zero] at hs
  have dvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hs.symm
  rw [addOrderOf_eq_prime hpx hx] at dvd
  let f : ℤ →ₐ[ℤ] ZMod p := Algebra.ofId _ _
  have fa : f a = (χ σ).val := by simp [f,a]
  rw [← fa, aeval_algHom_apply]
  change ((aeval a P : ℤ) : ZMod p) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd

private theorem cancelPoly (q : Nat.Primes) (hq : A.GoodAt q) (H : ℤ[X])
    (hH : ∀ z : ℂ, ‖z‖ = (Real.sqrt q.val)⁻¹ → aeval z H ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ R : ℤ[X], ∀ p : Nat.Primes, p ≠ q →
      aeval (A.ρV p (Fr q)⁻¹) ((d : ℤ[X]) - R * H) = 0 := by
  obtain ⟨P,hP⟩ := A.eulerCompatible.rational q
  have h : IsCoprime P (H.map (algebraMap ℤ ℚ)) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr
    intro z
    apply or_iff_not_imp_left.mpr
    intro hz
    have hz' : z ∈ (A.euler q).roots := by
      rw [mem_roots (A.eulerCompatible.good.monic q).ne_zero, IsRoot.def, hP, eval_map]
      exact not_not.mp hz
    rw [aeval_map_algebraMap]
    exact hH z (A.weight_good q hq hz')
  obtain ⟨a,b,he⟩ := h
  obtain ⟨d, hd, he'⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors ℤ) b
  refine ⟨d, nonZeroDivisors.ne_zero hd, IsLocalization.integerNormalization (nonZeroDivisors ℤ) b, ?_⟩
  intro p hp
  let := padicComplex p
  let M := A.ρV p (Fr q)⁻¹

  have hM : P.map (algebraMap ℚ ℚ_[p]) = M.charpoly := by
    apply Polynomial.map_injective (algebraMap ℚ_[p] ℂ) (algebraMap ℚ_[p] ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hP,
      A.eulerCompatible.eq_map_frobPoly q p hp,
      frobPoly_unramified _ _ _ (A.unram_ρV q hq p hp)]
    rfl
  have map_eq : Polynomial.map (algebraMap ℤ ℚ)
      ((d : ℤ[X]) - IsLocalization.integerNormalization (nonZeroDivisors ℤ) b * H) =
      ((d : ℚ[X]) * a) * P := by
    rw [Polynomial.map_sub, Polynomial.map_mul, he', Polynomial.map_intCast, zsmul_eq_mul]
    linear_combination -(d:ℚ[X]) * he
  rw [← aeval_map_algebraMap ℚ, map_eq, map_mul, ← aeval_map_algebraMap ℚ_[p] M P, hM,
    LinearMap.aeval_self_charpoly, mul_zero]

private def test (q : Nat.Primes) (k : ℤ) (N : ℕ) : ℤ[X] :=
  ((q.val : ℤ[X]) ^ k.toNat * X)^N - ((q.val : ℤ[X]) ^ (-k).toNat)^N

private lemma test_zero (q : Nat.Primes) (hq : (q.val : F) ≠ 0)
    (k : ℤ) (N : ℕ) (z : F) :
    aeval z (test q k N) = 0 ↔ ((q.val : F) ^ k * z)^N = 1 := by
  have e : (q.val : F) ^ k = (q.val : F) ^ k.toNat / (q.val : F) ^ (-k).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq, Int.toNat_sub_toNat_neg]
  unfold test
  simp only [map_sub, map_mul, map_pow, map_natCast, aeval_X, sub_eq_zero]
  rw [e, div_mul_eq_mul_div, div_pow, div_eq_one_iff_eq
    (pow_ne_zero _ (pow_ne_zero _ hq))]

private lemma test_ne (q : Nat.Primes) (k : ℤ) (N : ℕ) (hN : N ≠ 0)
    (z : ℂ) (hz : ‖z‖ = (Real.sqrt q.val)⁻¹) :
    aeval z (test q k N) ≠ 0 := by
  intro e
  have hq : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
  have r := congrArg norm <|
    (test_zero q (Nat.cast_ne_zero.mpr q.property.ne_zero) k N z).mp e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hN,
      norm_mul, norm_zpow, Complex.norm_natCast, hz, ← div_eq_mul_inv,
      div_eq_one_iff_eq (Real.sqrt_pos.mpr (by linarith)).ne'] at r

  have : k * 2 = 1 := (zpow_right_strictMono₀ hq).injective <| by
    rw [zpow_mul, r, zpow_ofNat, Real.sq_sqrt (by linarith), zpow_one]
  omega

/-- Purity obstruction in characteristic zero and mod p. -/
theorem purity (q : Nat.Primes) (hq : A.GoodAt q)
    (k : ℤ) (N : ℕ) (hN : N ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧
    ∀ (p : Nat.Primes), p ≠ q →
    ∀ (F : Type) [Field F], (q.val : F) ≠ 0 → (d : F) ≠ 0 →
      ∀ (χ : 𝒢 →* Fˣ), Shadow A p χ →
        (χ (Fr q)).val ^ N ≠ ((q.val : F) ^ k)^N := by
  obtain ⟨d,hd,R,hr⟩ := cancelPoly A q hq (test q k N) (test_ne q k N hN)
  refine ⟨d,hd, ?_⟩
  intro p hp F _ hq' hd' χ h e
  have ez : aeval (χ (Fr q)⁻¹).val (test q k N) = 0 := by
    rw [test_zero q hq', mul_pow, ← e, map_inv, Units.val_inv_eq_inv_val, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _))]
  have := h _ _ (hr p hp)
  rw [map_sub, map_mul, ez, mul_zero, sub_zero, map_intCast] at this
  exact hd' this

theorem no_vp (χ : 𝒢 →* ℚ_[p]ˣ) (h : Shadow A p χ)
    (k : ℤ) (N : ℕ) (hN : N ≠ 0)
    (fr : ∀ q ≠ p, (χ (Fr q)).val ^ N = ((q.val : ℚ_[p]) ^ k)^N) : False := by
  have ev : ∀ᶠ q : Nat.Primes in cofinite, A.GoodAt q := A.eventually_goodAt
  obtain ⟨q,hq,hqp⟩ := (ev.and (eventually_cofinite_ne p)).exists
  obtain ⟨d,hd,b⟩ := purity A q hq k N hN
  exact b p hqp.symm ℚ_[p] (Nat.cast_ne_zero.mpr q.property.ne_zero)
    (Int.cast_ne_zero.mpr hd) χ h (fr _ hqp)

private lemma ev_nat (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, (n : ZMod p) ≠ 0 := by
  have ev : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
    Subtype.val_injective.tendsto_cofinite.eventually (by
      rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop n)
  filter_upwards [ev] with p hp
  exact mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt
    (Nat.pos_of_ne_zero hn) hp)

theorem no_mod (k : ℤ) (N : ℕ) (hN : N ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (χ : 𝒢 →* (ZMod p)ˣ), Shadow A p χ →
    (∀ q ≠ p, (χ (Fr q)).val ^ N = ((q.val : ZMod p) ^ k)^N) → False := by
  have ev : ∀ᶠ q : Nat.Primes in cofinite, A.GoodAt q := A.eventually_goodAt
  obtain ⟨q,hq⟩ := ev.exists
  obtain ⟨d,hd,b⟩ := purity A q hq k N hN
  filter_upwards [eventually_cofinite_ne q, ev_nat q.val q.property.ne_zero,
      ev_nat d.natAbs (by simpa)] with p hp hn hd' χ h fr
  have dd : (d : ZMod p) ≠ 0 := by
    cases d with
    | ofNat => simpa using hd'
    | negSucc n =>
      rw [Int.cast_negSucc, neg_ne_zero]
      simpa using hd'
  exact b p hp (ZMod p) hn dd χ h (fr _ hp.symm)

theorem Shadow.unipotent {A p} {χ : 𝒢 →* Fˣ} (h : Shadow A p χ)
    (σ : 𝒢) (u : IsNilpotent (A.ρV p σ - 1)) : χ σ = 1 := by
  obtain ⟨m,r⟩ := u
  have := h σ ((X - 1)^m) (by rw [map_pow, map_sub, aeval_X, map_one]; exact r)
  rw [map_pow, map_sub, aeval_X, map_one] at this
  exact Units.ext (sub_eq_zero.mp (not_not.mp (fun ne => pow_ne_zero m ne this)))

open scoped BSD.ModuleTop

private lemma chi_aux (B : CRep ℚ_[p] 𝒢) [IsModuleTopology ℚ_[p] B]
    (x : B) (hx : x ≠ 0)
    (h : ∀ σ : 𝒢, ∃ a : ℚ_[p], B.ρ σ x = a • x) :
    ∃ χ : 𝒢 →* ℚ_[p]ˣ, Continuous χ ∧
      ∀ σ, B.ρ σ x = (χ σ).val • x := by
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] hx
  have e (σ) : d (B.ρ σ x) • x = B.ρ σ x := by
    obtain ⟨a,ha⟩ := h σ
    rw [ha, map_smul, hd, smul_eq_mul, mul_one]
  let φ : 𝒢 →* ℚ_[p] := {
    toFun := fun σ => d (B.ρ σ x)
    map_one' := by rw [map_one, Module.End.one_apply]; exact hd
    map_mul' := by
      intro σ τ
      rw [map_mul, Module.End.mul_apply]
      conv_lhs => rw [← e τ, map_smul, map_smul]
      rw [smul_eq_mul, mul_comm]
  }
  refine ⟨φ.toHomUnits, ?_, fun σ => (e σ).symm⟩
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact (IsModuleTopology.continuous_of_linearMap d).comp
    (B.cont.comp (continuous_id.prodMk (continuous_const (y := x))))

lemma exists_chi_vp (x : A.Vp p) (hx : x ≠ 0)
    (h : ∀ σ : 𝒢, ∃ a : ℚ_[p], A.ρV p σ x = a • x) :
    ∃ χ : 𝒢 →* ℚ_[p]ˣ, Continuous χ ∧
      ∀ σ, A.ρV p σ x = (χ σ).val • x := chi_aux p (A.VpRep p) x hx h

lemma exists_chi_mod (x : Points A) (hx : x ≠ 0) (hpx : p.val • x = 0)
    (h : ∀ σ : 𝒢, ∃ a : ℕ, σ • x = a • x) :
    ∃ χ : 𝒢 →* (ZMod p)ˣ, (∀ σ, ∀ᶠ τ in nhds σ, χ σ = χ τ) ∧
      ∀ σ, σ • x = (χ σ).val.val • x := by
  choose d hd using h
  have rel (a b : ℕ) : (a : ZMod p) = b ↔ a • x = b • x := by
    rw [ZMod.natCast_eq_natCast_iff, nsmul_eq_nsmul_iff_modEq,
      addOrderOf_eq_prime hpx hx]
  let φ : 𝒢 →* ZMod p := {
    toFun := fun σ => d σ
    map_one' := by rw [← Nat.cast_one, rel, ← hd, one_smul, one_smul]
    map_mul' := by
      intro σ τ
      rw [← Nat.cast_mul, rel, ← hd, mul_smul, hd τ, smul_comm, hd σ,
        mul_comm, mul_smul]
  }
  refine ⟨φ.toHomUnits, ?_, ?_⟩
  · intro σ
    have hcont : Continuous (fun τ => A.galPts.ρ τ x) :=
      A.galPts.cont.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(hcont.tendsto σ) ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))] with τ hτ
    exact Units.ext ((rel (d σ) (d τ)).mpr <| by rw [← hd, ← hd]; exact Eq.symm hτ)
  · intro σ
    rw [hd, ← rel, ZMod.natCast_zmod_val]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore

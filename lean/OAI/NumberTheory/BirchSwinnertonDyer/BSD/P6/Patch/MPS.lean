module
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.VertexSeries
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Factoriality of the patch series rings

Over a field, a nonzero series stays nonzero on some curve mapping each
variable to a positive power of T, with a designated variable going to T.

Over a local Noetherian ring, if nonzero modulo the maximal ideal of the
base, perform the corresponding shear (with designated variable fixed).
Thus the series becomes regular in that variable for Weierstrass preparation.
We deduce UFD over ℤp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Patch.MPS

open MvPowerSeries IsLocalRing

variable {σ τ R k : Type} [Finite σ] [CommRing R] [Field k]

lemma exists_substitution (x : σ → MvPowerSeries τ R)
    (h : ∀ i, constantCoeff (x i) = 0) :
    ∃ φ : MvPowerSeries σ R →+* MvPowerSeries τ R,
      (∀ a, φ (C a) = C a) ∧ ∀ i, φ (X i) = x i := by
  have hx := hasSubst_of_constantCoeff_zero h
  let f := substAlgHom (R := R) hx
  exact ⟨f.toRingHom, fun a => f.commutes a, fun i => substAlgHom_X hx i⟩

/-- Given a curve on the coordinate section detecting a restricted series,
add one more high exponent without losing detection. Exponents written n+1. -/
private lemma moreExponent (j : σ) (g : MvPowerSeries σ k)
    (n : Rest j → ℕ) (φ : MvPowerSeries (Rest j) k →+* MvPowerSeries Unit k)
    (hC : ∀ a, φ (C a) = C a)
    (hX : ∀ i, φ (X i) = X () ^ (n i + 1))
    (h : φ (killCompl (restEmb j) g) ≠ 0) :
    ∃ (m : σ → ℕ) (ψ : MvPowerSeries σ k →+* MvPowerSeries Unit k),
      (∀ i : Rest j, m i.1 = n i) ∧ (∀ a, ψ (C a) = C a) ∧
      (∀ i, ψ (X i) = X () ^ (m i + 1)) ∧ ψ g ≠ 0 := by
  classical
  let e := restEmb j
  let b := killCompl e g
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ¬ X () ^ (N+1) ∣ φ b :=
    FiniteMultiplicity.of_not_isUnit (prime_X ()).not_isUnit h
  let m i := if h : i ≠ j then n ⟨i,h⟩ else N
  have hm (i : Rest j) : m (e i) = n i := _root_.dite_eq_left i.property
  obtain ⟨ψ,hψC,hψX⟩ := exists_substitution (R := k)
    (fun i => X () ^ (m i + 1)) (by simp)
  refine ⟨m,ψ,hm,hψC,hψX, fun hz => hN ?_⟩
  -- compat
  have hmap : ψ.comp (rename e).toRingHom = φ := by
    apply hom_ext_local
    · intro a; simp [rename_C, hC, hψC]
    · intro i; simp [rename_X, hX, hψX, hm]
    · intro i; rw [hX]
      exact Ideal.pow_mem_of_mem _ (X_mem_maximal ()) _ (Nat.succ_pos _)
  have hdiff : X j ∣ rename e b - g := by
    rw [← Ideal.mem_span_singleton, ← ker_rest, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact killCompl_rename_app (e := e) b
  have h' : ψ (rename e b) = φ b := DFunLike.congr_fun hmap b
  simpa [hψX, m, hz, h'] using map_dvd ψ hdiff

lemma curve (t : σ) (f : MvPowerSeries σ k) (hf : f ≠ 0) :
    ∃ (n : σ → ℕ) (φ : MvPowerSeries σ k →+* MvPowerSeries Unit k), n t = 0 ∧
      (∀ a, φ (C a) = C a) ∧ (∀ i, φ (X i) = X () ^ (n i + 1)) ∧ φ f ≠ 0 := by
  induction hc : Nat.card σ using Nat.strong_induction_on generalizing σ with
  | h c ih =>
    by_cases hall : ∀ i, t = i
    · let e : σ ↪ Unit := ⟨fun _ => (), fun _ _ _ => (hall _).symm.trans (hall _)⟩
      exact ⟨fun _ => 0, (rename e).toRingHom, rfl, rename_C e,
        fun i => (rename_X e i).trans (pow_one _).symm,
        (rename_injective e).ne_iff' (map_zero _) |>.mpr hf⟩
    obtain ⟨j,hj⟩ := not_forall.mp hall
    obtain ⟨d,g,hg,rfl⟩ := WfDvdMonoid.max_power_factor hf (prime_X j).irreducible
    rw [← Ideal.mem_span_singleton, ← ker_rest, RingHom.mem_ker] at hg
    obtain ⟨n,φ,ht,hC,hX,hφ⟩ := ih _ (hc ▸ rest_smaller j)
      (⟨t,hj⟩ : Rest j) _ hg rfl
    obtain ⟨m,ψ,hm,hmC,hmX,hmψ⟩ := moreExponent j g n φ hC hX hφ
    refine ⟨m,ψ,(hm ⟨t,hj⟩).trans ht,hmC,hmX, ?_⟩
    rw [map_mul, map_pow, hmX]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (X_ne_zero _))) hmψ

variable [IsNoetherianRing R] [IsLocalRing R]

lemma shear [DecidableEq σ] (t : σ) (n : σ → ℕ) :
    ∃ E : MvPowerSeries σ R ≃+* MvPowerSeries σ R,
      (∀ a, E (C a) = C a) ∧
      ∀ i, E (X i) = X i + if i = t then 0 else X t ^ (n i + 1) := by
  obtain ⟨f,fC,fX⟩ := exists_substitution (R := R)
    (fun i => X i + if i = t then 0 else X t ^ (n i + 1)) (by intro; split <;> simp)
  obtain ⟨g,gC,gX⟩ := exists_substitution (R := R)
    (fun i => X i - if i = t then 0 else X t ^ (n i + 1)) (by intro; split <;> simp)
  refine ⟨RingEquiv.ofRingHom f g ?_ ?_, fC, fX⟩
  · refine hom_ext_local _ _ (by simp [gC,fC]) ?_ (fun i => X_mem_maximal i)
    intro i
    by_cases h : i = t <;> simp [gX, fX, h]
  · refine hom_ext_local _ _ (by simp [fC,gC]) ?_ (fun i => X_mem_maximal i)
    intro i
    by_cases h : i = t <;> simp [fX, gX, h]

lemma regularize (t : σ) (f : MvPowerSeries σ R) (h : ∃ d, IsUnit (coeff d f)) :
    ∃ E : MvPowerSeries σ R ≃+* PowerSeries (MvPowerSeries (Rest t) R),
      PowerSeries.map (residue _) (E f) ≠ 0 := by
  classical
  let k' := ResidueField (MvPowerSeries (Rest t) R)
  let π : R →+* k' := (residue _).comp C
  have hf : map π f ≠ 0 := by
    obtain ⟨d,hd⟩ := h
    intro e
    apply (hd.map π).ne_zero
    rw [← coeff_map, e, map_zero]
  obtain ⟨n,φ,ht,hC,hX,hφ⟩ := curve t _ hf
  obtain ⟨s,sC,sX⟩ := shear (R := R) t n
  let E := s.trans (atVar t)
  let ψ : MvPowerSeries σ R →+* MvPowerSeries Unit k' :=
    (PowerSeries.map (residue _)).comp E.toRingHom
  refine ⟨E, ?_⟩
  change ψ f ≠ 0
  suffices ψ = φ.comp (map π) by rw [this]; exact hφ
  refine hom_ext_local _ _ ?_ ?_ ?_
  · intro a
    rw [RingHom.comp_apply φ, map_C, hC]
    change PowerSeries.map (residue _) (atVar t (s (C a))) = PowerSeries.C (π a)
    rw [sC, atVar_C, PowerSeries.map_C]
    rfl
  · intro i
    rw [RingHom.comp_apply φ, map_X, hX]
    change PowerSeries.map (residue _) (atVar t (s (X i))) = PowerSeries.X ^ (n i + 1)
    rw [sX]
    by_cases hi : i = t
    · subst i
      simp [ht, atVar_self]
    · let j : Rest t := ⟨i,hi⟩
      have hx := (residue_eq_zero_iff _).mpr (X_mem_maximal (R := R) j)
      rw [_root_.ite_eq_right hi, map_add, map_pow, atVar_self,
          show atVar t (X i) = PowerSeries.C (X j) from atVar_rest t j,
          map_add, PowerSeries.map_C, hx, map_zero, map_pow, PowerSeries.map_X, zero_add]
  · intro i
    rw [RingHom.comp_apply φ, map_X, hX]
    exact Ideal.pow_mem_of_mem _ (X_mem_maximal ()) _ (Nat.succ_pos _)

end BSD.P6.Patch.MPS

namespace BSD.P6.Patch

open IsLocalRing

variable {σ R S : Type} [CommRing R] [CommRing S]

namespace MPS

/-- Transfer primality to an irreducible using an isomorphism on quotients. -/
lemma prime_transfer [UniqueFactorizationMonoid R] (φ : R →+* S) (a : R)
    (e : (R ⧸ Ideal.span {a}) ≃+* S ⧸ Ideal.span {φ a})
    (he : ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x))
    (irr : Irreducible (φ a)) : Prime (φ a) := by
  have unit {x} (h : x ∣ a) (hx : IsUnit (φ x)) : IsUnit x := by
    by_contra hn
    have : Nontrivial (R ⧸ Ideal.span {x}) :=
      Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hn)
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {a}) x) := by
      rw [← e.symm_apply_apply (Ideal.Quotient.mk _ x), he]
      exact (hx.map _).map _
    exact (hu.map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr h))).ne_zero
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hirr : Irreducible a := by
    refine ⟨mt (fun h => h.map φ) irr.not_isUnit, ?_⟩
    rintro x y rfl
    exact (irr.isUnit_or_isUnit (map_mul φ _ _)).imp (unit (dvd_mul_right ..))
      (unit (dvd_mul_left ..))
  have : (Ideal.span {a}).IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
  rw [← Ideal.span_singleton_prime irr.ne_zero, ← Ideal.Quotient.isDomain_iff_prime]
  exact e.symm.injective.isDomain _

lemma prime_regular [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [UniqueFactorizationMonoid R] (g : PowerSeries R)
    (hg : PowerSeries.map (residue R) g ≠ 0) (irr : Irreducible g) : Prime g := by
  obtain ⟨a,u,H⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  let φ : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
  have h : Associated (φ a) g := ⟨H.isUnit.unit, H.eq_mul.symm⟩
  exact h.prime_iff.mp (prime_transfer φ a H.isDistinguishedAt.algEquivQuotient.toRingEquiv
    (fun _ => rfl) (h.irreducible_iff.mpr irr))

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

lemma factorial [IsDomain R] [TopologicalSpace R] [Tight R] [UniqueFactorizationMonoid R]
    {π : R} (hp : Prime π) (hm : maximalIdeal R = Ideal.span {π}) (σ : Type) [Finite σ] :
    UniqueFactorizationMonoid (MvPowerSeries σ R) := by
  refine varsInduction (fun τ => UniqueFactorizationMonoid (MvPowerSeries τ R))
    (fun _ _ => noVars.toMulEquiv.uniqueFactorizationMonoid inferInstance) ?_ σ
  intro τ _ t ih
  refine { irreducible_iff_prime := ?_ }
  intro f
  refine ⟨fun irr => ?_, Prime.irreducible⟩
  by_cases h : ∃ d, IsUnit (coeff d f)
  · obtain ⟨E,hE⟩ := regularize t f h
    have := Tight.complete (MvPowerSeries (Rest t) R) (MvPowerSeries (Rest t) R)
    exact (MulEquiv.prime_iff E).mp (prime_regular _ hE ((MulEquiv.irreducible_iff E).mpr irr))
  · have hd : C π ∣ f := by
      rw [C_dvd]
      intro d; rw [← Ideal.mem_span_singleton, ← hm]
      exact fun u => h ⟨d,u⟩
    exact ((prime_C hp).irreducible.associated_of_dvd irr hd).prime_iff.mp (prime_C hp)

end MPS

open MvPowerSeries

variable {p : ℕ} [Fact (Nat.Prime p)]

scoped instance [Finite σ] : UniqueFactorizationMonoid (MvPowerSeries σ ℤ_[p]) :=
  MPS.factorial PadicInt.prime_p PadicInt.maximalIdeal_eq_span_p σ

scoped instance [Finite σ] : UniqueFactorizationMonoid (MvPowerSeries σ (PowerSeries ℤ_[p])) :=
  (MPS.cut (Equiv.refl (σ ⊕ Unit))).toMulEquiv.uniqueFactorizationMonoid inferInstance

namespace MPS

lemma prime_p_int : Prime (p : MvPowerSeries σ ℤ_[p]) := by
  simpa using prime_C (σ := σ) (PadicInt.prime_p (p := p))

lemma prime_p : Prime (p : MvPowerSeries σ (PowerSeries ℤ_[p])) := by
  have h : Prime (p : PowerSeries ℤ_[p]) := prime_p_int (σ := Unit)
  simpa using prime_C (σ := σ) h

/-- Separation of two sets of variables. -/
lemma coprime_C_map_C [Finite σ] {P : PowerSeries ℤ_[p]} {Q : MvPowerSeries σ ℤ_[p]}
    (hP : ¬ (p : PowerSeries ℤ_[p]) ∣ P) (hQ : Q ≠ 0) :
    IsRelPrime (C P) (map PowerSeries.C Q) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hP (dvd_zero _)).elim
  | h₂ x h => exact (h.map C).isRelPrime_left
  | h₃ a b _ hb ih =>
    rw [map_mul]
    refine IsRelPrime.mul_left ?_ (ih (fun h => hP (dvd_mul_of_dvd_right h _)))
    rw [(prime_C hb).irreducible.isRelPrime_iff_not_dvd, C_dvd]
    obtain ⟨d,hd⟩ : ∃ d, coeff d Q ≠ 0 := by simpa [MvPowerSeries.ext_iff] using hQ
    intro h
    specialize h d
    rw [coeff_map, PadicInt.unitCoeff_spec hd, map_mul, map_pow, map_natCast] at h
    rcases hb.dvd_or_dvd h with u|u
    · exact hb.not_isUnit (isUnit_of_dvd_unit u ((Units.isUnit _).map _))
    have hp : Prime (p : PowerSeries ℤ_[p]) := prime_p_int (σ := Unit)
    have v := hb.irreducible.associated_of_dvd hp.irreducible (hb.dvd_of_dvd_pow u)
    exact hP (dvd_mul_of_dvd_left v.symm.dvd _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.MPS

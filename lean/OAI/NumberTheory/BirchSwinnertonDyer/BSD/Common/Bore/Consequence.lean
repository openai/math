module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore.Shadow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Hodge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp.EigenFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Uniform

/-!
# Excluding eigenlines

For A/ℚ and p a prime, we rule out characters χ on lines
in A[p] (for p large enough) and in V_p A, defined respectively
over F_p and ℚ_p. Write κ for cyclotomic.

* By purity (`Shadow`), suffices to find M > 0 and k ∈ ℤ such that
  χ^M on good Frobenius away from p matches κ^(k*M).
  In mod p case need M uniform in p and k bounded uniformly.
* By `Artin`, suffices that the ratio is unramified at finite places.
* Uniform monodromy: χ^N is unramified away from p, for uniform N > 0.
* Mod p case: on inertia at p, χ = κ^k with k = 0 or 1 by `Line`
  (good reduction). Thus take M = N.
* ℚ_p case: χ / κ^k locally at p has an eigenvector in ℂ_p, for some k
  (use de Rham invariant basis to find an eigenvector in B_dR, then pass
  to leading term). By `Artin`, locally its Nth power factors through
  cyclotomy, so has finite image by Cp.eigen_finite. Thus can take M
  some multiple of N.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Hodge Filter

variable (p : Nat.Primes)

private lemma bDR_eigen (K : Base p) (V : CRep ℚ_[p] (GalAbs K)) (hd : IsDR K V)
    (x : V) (hx : x ≠ 0) (χ : GalAbs K → ℚ_[p])
    (hχ : ∀ g, V.ρ g x = χ g • x) :
    ∃ y : BDR p, y ≠ 0 ∧ ∀ g, K.iota g • y = χ g • y := by
  have := hd.finite
  have : Module.Finite K (DR K V) := D.drFinite
  let b := Module.finBasis K (DR K V)
  let B := hd.comparison b
  let z := Periods.pure p V x
  obtain ⟨i,hi⟩ : ∃ i, B.repr z i ≠ 0 := by
    by_contra! h
    exact hx (Periods.pure_injective p V (B.ext_elem fun i => by rw [h]; simp))
  refine ⟨_, hi, ?_⟩
  intro g
  have inv (j) : Periods.gal K V g (B j) = B j := by
    rw [hd.comparison_apply]
    exact (b j).property.1 g
  have iz : Periods.gal K V g z = algebraMap ℚ_[p] (BDR p) (χ g) • z := by
    rw [Periods.gal_pure, hχ, map_smul, algebraMap_smul]
  conv_lhs at iz => rw [← B.sum_repr z, map_sum]
  simp_rw [Periods.gal_smul, inv] at iz
  have := congrArg (fun y => B.repr y i) iz
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply] at this
  classical
  simpa [Finsupp.single_apply, Algebra.smul_def] using this

private lemma leading (χ : Gp p → ℚ_[p]) (y : BDR p)
    (hy : y ≠ 0) (h : ∀ g, g • y = χ g • y) :
    ∃ (k : ℤ) (z : Cp p), z ≠ 0 ∧
      ∀ g, g • z = (χ g / chiQp p g ^ k) • z := by
  obtain ⟨k,hk,hk'⟩ := BDR.exists_exact_fil hy
  refine ⟨k, _, mt (BDR.residue_div_t_eq_zero_iff hk).mp hk', fun g => ?_⟩
  let R := BDR.residue (p := p) |>.restrictScalars ℚ_[p]
  rw [← BDR.residue_smul g hk]
  change R _ = _ • R _
  rw [div_eq_inv_mul (χ g), ← map_smul, mul_smul, ← smul_div_assoc (χ g), ← h,
    BDR.smul_div_t, inv_smul_smul₀ (chiQp_zpow_ne_zero g k)]

def kap : 𝒢 →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp (cyc ℚ p)

private lemma kap_loc (g : Gp p) :
    (kap p ((ratPlace p).loc g)).val = chiQp p g := by
  unfold kap
  rw [MonoidHom.comp_apply, cyc_loc]
  rfl

abbrev loc : Gp p →ₜ* 𝒢 := (ratPlace p).loc

lemma eigen (A : AV ℚ) (x : A.Vp p) (hx : x ≠ 0)
    (χ : 𝒢 →* ℚ_[p]ˣ) (h : ∀ σ, A.ρV p σ x = (χ σ).val • x) :
    ∃ (k : ℤ) (z : Cp p), z ≠ 0 ∧
      ∀ g : Gp p, g • z = ((χ / kap p ^ k) (loc p g)).val • z := by
  let B := A.bc (algebraMap ℚ ℚ_[p])
  let e := A.resVp (L := ℚ_[p]) p (Place.finite (ratPlace p)).prolong
  have ne : e x ≠ 0 := mt (fun he => e.toLinearEquiv.injective
    (he.trans (map_zero e.toLinearEquiv).symm)) hx
  let φ := fun g => (χ (loc p g)).val
  have he (g : Gp p) : B.ρV p g (e x) = φ g • e x :=
    (e.comm g x).symm.trans (by
      change e.toLinearEquiv (A.ρV p (loc p g) x) = _
      rw [h, map_smul]; rfl)
  obtain ⟨y,ny,hy⟩ := bDR_eigen p _ _ (B.isDR (base p)) (e x) ne φ he
  obtain ⟨k,z,nz,hz⟩ := leading p φ y ny hy
  refine ⟨k,z,nz,fun g => ?_⟩
  rw [hz, MonoidHom.div_apply, MonoidHom.zpow_apply, Units.val_div_eq_div_val,
    Units.val_zpow_eq_zpow_val, ← kap_loc]
  rfl

/-- Uniform monodromy consequence. -/
def Uniform (A : AV ℚ) (N : ℕ) : Prop :=
  ∀ q p : Nat.Primes, q ≠ p → ∀ (F : Type) [Field F] (χ : 𝒢 →* Fˣ),
    Shadow A p χ → ∀ σ ∈ Iner q, χ σ ^ N = 1

private lemma unram {A : AV ℚ} {N : ℕ} (u : Uniform A N)
    {F : Type} [Field F] {χ : 𝒢 →* Fˣ} (s : Shadow A p χ)
    (κ : 𝒢 →* Fˣ) (hκ : ∀ q ≠ p, Iner q ≤ κ.ker)
    (k : ℤ) :
    ∀ q ≠ p, Iner q ≤ ((χ / κ ^ k)^N).ker := by
  intro q hq σ hσ
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply, MonoidHom.div_apply,
    MonoidHom.zpow_apply, (hκ q hq hσ : κ σ = 1), one_zpow, div_one]
  exact u _ _ hq _ χ s σ hσ

private lemma unram_result
    {F : Type} [Field F] (χ κ : 𝒢 →* Fˣ)
    (hκ : ∀ q ≠ p, (κ (Fr q)).val = q.val)
    (k : ℤ) (N : ℕ)
    (hu : ∀ q, Iner q ≤ ((χ / κ ^ k)^N).ker)
    (hc : IsClosed (((χ / κ ^ k)^N).ker : Set 𝒢)) :
    ∀ q ≠ p, (χ (Fr q)).val ^ N = ((q.val : F)^k)^N := by
  intro q hq
  have := fr_unram _ hc hu q
  rw [MonoidHom.pow_apply, MonoidHom.div_apply, MonoidHom.zpow_apply,
    div_pow, div_eq_one] at this
  rw [← hκ q hq, ← Units.val_pow_eq_pow_val, this, Units.val_pow_eq_pow_val,
    Units.val_zpow_eq_zpow_val]

private lemma mod_result {A : AV ℚ} {N : ℕ} (u : Uniform A N)
    (χ : 𝒢 →* (ZMod p)ˣ) (s : Shadow A p χ)
    (hc : ∀ᶠ τ in nhds (1 : 𝒢), χ 1 = χ τ)
    (k : ℤ) (ki : ∀ σ ∈ Iner p, χ σ = cycMod ℚ p σ ^ k) :
    ∀ q ≠ p, (χ (Fr q)).val ^ N = ((q.val : ZMod p)^k)^N := by
  have nd (q) (h : q ≠ p) : ¬ (ratPlace q).p.val ∣ p.val :=
    mt ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp)
      (mt Subtype.ext h)
  apply unram_result p χ (cycMod ℚ p)
  · intro q h
    exact cycMod_arithFrob (ratPlace q) (nd q h)
  · intro q
    obtain rfl|ne := eq_or_ne q p
    · intro σ hσ
      rw [MonoidHom.mem_ker, MonoidHom.pow_apply, MonoidHom.div_apply,
        MonoidHom.zpow_apply, ki _ hσ, div_self', one_pow]
    exact unram p u s _ (fun q hq _ => cycMod_inertia (ratPlace q) (nd q hq)) k q ne
  apply Subgroup.isClosed_of_isOpen
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [hc, (cycMod_open_ker ℚ p).mem_nhds (cycMod ℚ p).ker.one_mem]
    with σ h (e : cycMod ℚ p σ = 1)
  change ((χ / cycMod ℚ p ^ k)^N) σ = 1
  rw [MonoidHom.pow_apply, MonoidHom.div_apply, MonoidHom.zpow_apply,
    ← h, map_one, e, one_zpow, div_one, one_pow]

lemma eventually_no {A : AV ℚ} {N : ℕ} (u : Uniform A N) (hN : N ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ x : Points A,
    p.val • x = 0 → (∀ σ : 𝒢, ∃ a : ℕ, σ • x = a • x) → x = 0 := by
  have good : ∀ᶠ p : Nat.Primes in cofinite, A.GoodAt p := A.eventually_goodAt
  filter_upwards [good, no_mod A 0 N hN, no_mod A 1 N hN] with p hp h₀ h₁ x px h
  by_contra hx
  obtain ⟨χ,c,e⟩ := exists_chi_mod A p x hx px h
  have s := shadow_mod A p x hx px χ e
  rcases hp.inertia_eigenline x px hx χ e with i|i
  · exact h₀ χ s (mod_result p u χ s (c 1) 0 (fun σ hσ => by rw [i σ hσ, zpow_zero]))
  · exact h₁ χ s (mod_result p u χ s (c 1) 1 (fun σ hσ => by rw [i σ hσ, zpow_one]))

/-- Local cyclotomic argument. -/
private lemma inertia_finite (χ : 𝒢 →* ℚ_[p]ˣ)
    (c : IsClosed (χ.ker : Set 𝒢))
    (u : ∀ q ≠ p, Iner q ≤ χ.ker)
    (x : Cp p) (ne : x ≠ 0)
    (h : ∀ g : Gp p, g • x = (χ (loc p g)).val • x) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ q, Iner q ≤ (χ ^ m).ker := by
  let η := (Units.coeHom _).comp (χ.comp (loc p).toMonoidHom)
  obtain ⟨m,mpos,r⟩ := Cp.eigen_finite η
    (fun g hg => congrArg Units.val (loc_ker_cyc χ c p u g hg)) ne h
  refine ⟨m,mpos.ne',fun q σ hσ => ?_⟩
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply]
  obtain rfl|d := eq_or_ne q p
  · obtain ⟨g,-,rfl⟩ := hσ
    exact Units.ext (r g)
  rw [(u q d hσ : χ σ = 1), one_pow]

lemma no {A : AV ℚ} {N : ℕ} (u : Uniform A N) (hN : N ≠ 0)
    (x : A.Vp p) (h : ∀ σ, ∃ a : ℚ_[p], A.ρV p σ x = a • x) :
    x = 0 := by
  by_contra hx
  obtain ⟨χ,c,e⟩ := exists_chi_vp A p x hx h
  have s := shadow_vp A p x hx χ e
  obtain ⟨k,z,nz,hz⟩ := eigen p A x hx χ e
  let ψ := χ / kap p ^ k
  have closed (n : ℕ) : IsClosed ((ψ ^ n).ker : Set 𝒢) := by
    have ck : Continuous (kap p) :=
      (Units.continuous_map continuous_subtype_val).comp (cyc_continuous ℚ p)
    have cont : Continuous ψ := c.div' (ck.zpow k)
    exact isClosed_eq (cont.pow n) continuous_const
  have un : ∀ q ≠ p, Iner q ≤ (ψ ^ N).ker := unram p u s (kap p) (by
    intro q d σ hσ
    rw [MonoidHom.mem_ker, kap, MonoidHom.comp_apply,
      cyc_inertia (ratPlace q) d hσ, map_one]) k
  obtain ⟨m,hm,hu⟩ := inertia_finite p (ψ ^ N) (closed N) un
    (z ^ N) (pow_ne_zero _ nz) (by
      intro g
      rw [smul_pow', hz, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
        Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow])
  apply no_vp A p χ s k (N*m) (mul_ne_zero hN hm)
  apply unram_result p χ (kap p) _ k (N*m) _ (closed _)
  · intro q d
    change algebraMap ℤ_[p] ℚ_[p] (cyc ℚ p (ratPlace q).arithFrob).val = _
    rw [cyc_arithFrob (ratPlace q) d, map_natCast]
    rfl
  · rw [← pow_mul ψ] at hu; exact hu

open scoped BSD.ModuleTop in
private lemma local_uniform (q : Nat.Primes) (B : AV ℚ_[q]) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ≠ q, ∀ g ∈ localInertia ℚ_[q],
      IsNilpotent (B.ρV p (g ^ n) - 1) := by
  obtain ⟨S,hS,nS,H⟩ := uniform_monodromy (fun ℓ => B.VpRep ℓ) B.finrank_inertia_eq
  have := Subgroup.quotient_finite_of_isOpen S hS
  refine ⟨Nat.card (GalAbs ℚ_[q] ⧸ S), Nat.card_pos.ne', ?_⟩
  intro p hp g hg
  apply H
  · have : CharP (LocalRes ℚ_[q]) q.val := (ratPlace q).charP_localRes
    rw [Ne, CharP.cast_eq_zero_iff _ q, Nat.prime_dvd_prime_iff_eq q.property p.property]
    exact mt Subtype.ext hp.symm
  · refine ⟨(QuotientGroup.eq_one_iff _).mp ?_, (localInertia _).pow_mem hg _⟩
    rw [QuotientGroup.mk_pow, pow_card_eq_one']

private lemma global_uniform (A : AV ℚ) (q : Nat.Primes) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ≠ q, ∀ g ∈ Iner q,
      IsNilpotent (A.ρV p (g ^ n) - 1) := by
  let B := A.bc (algebraMap ℚ ℚ_[q])
  obtain ⟨n,hn,H⟩ := local_uniform q B
  refine ⟨n,hn,?_⟩
  rintro p hp _ ⟨g,hg,rfl⟩
  change IsNilpotent (A.ρV p ((loc q g)^n) - 1)
  let e := A.resVp (L := ℚ_[q]) p (ratPlace q).prolong
  let f := e.toLinearEquiv
  let c := f.symm.conjAlgEquiv ℚ_[p]
  have t : c (B.ρV p (g ^ n)) = A.ρV p (loc q (g ^ n)) := by
    refine LinearMap.ext (fun x => f.injective ?_)
    change f (f.symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    exact (e.comm _ _).symm
  rw [← map_pow, ← t, ← map_one c, ← map_sub]
  exact (H _ hp _ hg).map c

theorem uniform (A : AV ℚ) : ∃ N : ℕ, N ≠ 0 ∧ Uniform A N := by
  choose n hn H using global_uniform A
  have ev : Set.Finite {q : Nat.Primes | A.GoodAt q}ᶜ := A.eventually_goodAt
  let S := ev.toFinset
  refine ⟨∏ q ∈ S, n q, Finset.prod_ne_zero_iff.mpr (fun _ _ => hn _), ?_⟩
  intro q p hp F _ χ s σ hσ
  by_cases h : A.GoodAt q
  · have e : A.ρV p σ = 1 := A.unram_ρV q h p hp.symm hσ
    rw [s.unipotent σ (by rw [e, sub_self]; exact IsNilpotent.zero), one_pow]
  have hq : q ∈ S := ev.mem_toFinset.mpr h
  obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem n hq
  rw [hm, pow_mul, ← map_pow χ, s.unipotent _ (H _ p hp.symm σ hσ), one_pow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore

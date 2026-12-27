module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Half weight of residual determinants

As in the exclusion of eigenlines (`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore.Consequence`,
where some of the argument/code here stems from), use uniform monodromy
to compute a fixed power of each character by its restriction to inertia at p.
Purity then relates its cyclotomic weight to the dimension.

This file applies to determinants on Galois-stable subspaces of the
residual representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Polynomial

namespace BSD.Common.Faltings

section
open Module Function

lemma shortExact {K X Y Z : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    [Module.Finite K X] [Module.Finite K Y] [Module.Finite K Z]
    (i : X →ₗ[K] Y) (q : Y →ₗ[K] Z) (hi : Injective i) (hq : Surjective q) (h : Exact i q)
    (f : End K X) (g : End K Y) (r : End K Z) (hi' : ∀ x, g (i x) = i (f x))
    (hq' : ∀ y, q (g y) = r (q y)) :
    finrank K Y = finrank K X + finrank K Z ∧ g.det = f.det * r.det ∧
      g.charpoly = f.charpoly * r.charpoly := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨e, rfl, rfl⟩ := h.splitSurjectiveEquiv hi ⟨s, hs⟩
  have hf x : e.conj g (x, 0) = (f x, 0) :=
    e.eq_symm_apply.mp (hi' x)
  have hr v : (e (g (e.symm v))).2 = r v.2 := by simpa using hq' (e.symm v)
  let a := finBasis K X
  let b := finBasis K Z
  let M := LinearMap.toMatrix (a.prod b) (a.prod b) (e.conj g)
  have hM : M = Matrix.fromBlocks (LinearMap.toMatrix a a f) M.toBlocks₁₂
      0 (LinearMap.toMatrix b b r) := by
    ext (u | u) (v | v) <;> simp [M, LinearMap.toMatrix_apply, hf, hr,
      Matrix.toBlocks₁₂]
  unfold M at hM
  refine ⟨by rw [e.finrank_eq, finrank_prod], ?_, ?_⟩
  · rw [← LinearMap.det_conj g e]
    change (e.conj g).det = _
    rw [← LinearMap.det_toMatrix (a.prod b), hM, Matrix.det_fromBlocks_zero₂₁,
      LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  · rw [← e.charpoly_conj, ← LinearMap.charpoly_toMatrix _ (a.prod b), hM,
      Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

end

/-! ## Uniform monodromy on reduction -/

private lemma exists_pow_one {p : Nat.Primes} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (u : V ≃ₗ[ZMod p] V) (h : IsNilpotent (u.toLinearMap - 1)) :
    ∃ n : ℕ, u ^ (p.val ^ n) = 1 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt m p.prop.one_lt
  refine ⟨n, ?_⟩
  let R := Module.End (ZMod p) V
  have he : u.toLinearMap ^ (p.val ^ n) = 1 := by
    cases subsingleton_or_nontrivial R
    · exact Subsingleton.elim (α := R) _ _
    have : CharP R p.val := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) R) _ p.prop.ne_zero
    have hh := pow_eq_zero_of_le hn.le hm
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at hh
    exact hh
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.coe_pow]
  simpa [Module.End.pow_apply] using DFunLike.congr_fun he x

section
variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

theorem unram (v : FPlace K) (hv : A.GoodAt v) (p : Nat.Primes) (hp : p ≠ v.p) :
    v.inertia ≤ (A.ρₙ p).ker := by
  intro σ hσ
  have he : A.ρT p σ = 1 := A.unram_ρT v hv p hp hσ
  apply LinearEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := A.firstLayer_surjective p x
  rw [← GS.firstLayer_ρT, he]
  rfl

omit [Places K] in
private lemma reduce (p : Nat.Primes) (σ : GalAbs K) (h : IsNilpotent (A.ρV p σ - 1)) :
    ∃ n : ℕ, A.ρₙ p σ ^ (p.val ^ n) = 1 := by
  obtain ⟨m, hm⟩ := h
  let b := Module.finBasis ℤ_[p] (A.Tp p)
  let M := LinearMap.toMatrix b b (A.ρT p σ)
  have hM : (M - 1) ^ m = 0 := by
    let t := LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis ℚ_[p] b)
    have he : (algebraMap _ ℚ_[p]).mapMatrix M = t (A.ρV p σ) :=
      (LinearMap.toMatrix_baseChange ℚ_[p] _ b b).symm
    apply (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]).mapMatrix from
      Matrix.map_injective (FaithfulSMul.algebraMap_injective _ _))
    rw [map_pow, map_sub, map_one, map_zero, he, ← map_one t, ← map_sub, ← map_pow, hm, map_zero]
  refine exists_pow_one _ ⟨m, ?_⟩
  let t := LinearMap.toMatrixAlgEquiv (A.basisShort p b)
  have he : PadicInt.toZMod.mapMatrix M = t (A.ρₙ p σ).toLinearMap := A.basisShort_ρₙ p b σ
  apply t.injective
  rw [map_pow, map_sub, map_one, map_zero, ← he, ← map_one PadicInt.toZMod.mapMatrix, ← map_sub,
    ← map_pow, hM, map_zero]

open scoped BSD.ModuleTop in
theorem uniform (v : FPlace K) :
    ∃ S : Subgroup (GalAbs v.Completion), IsOpen (S : Set (GalAbs v.Completion)) ∧
      ∀ p : Nat.Primes, p ≠ v.p →
        ∀ σ ∈ S ⊓ localInertia v.Completion, ∃ n : ℕ, A.ρₙ p (v.loc σ) ^ (p.val ^ n) = 1 := by
  let B := A.bc (algebraMap K v.Completion)
  obtain ⟨S, hS, -, h⟩ := uniform_monodromy (fun p => B.VpRep p) B.finrank_inertia_eq
  refine ⟨S, hS, fun p hp σ hσ => reduce A p _ ?_⟩
  let e := A.resVp (L := v.Completion) p v.prolong
  let c := e.toLinearEquiv.symm.conjAlgEquiv ℚ_[p]
  have he : c (B.ρV p σ) = A.ρV p (v.loc σ) :=
    LinearMap.ext fun x => e.toLinearEquiv.symm_apply_eq.mpr (e.comm σ x).symm
  rw [← he, ← map_one c, ← map_sub]
  apply IsNilpotent.map
  refine h p ?_ σ hσ
  have := v.charP_localRes
  rw [Ne, CharP.cast_eq_zero_iff _ v.p, Nat.prime_dvd_prime_iff_eq v.p.prop p.prop]
  exact mt Subtype.ext hp.symm

end

variable (A : AV ℚ)

/-- A fixed power on any prime-field character factoring through torsion kills
inertia away from p. -/
private lemma exponent :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : Nat.Primes) (χ : GalAbs ℚ →* (ZMod p)ˣ),
      (A.ρₙ p).ker ≤ χ.ker → ∀ v ≠ p, ∀ σ ∈ (ratPlace v).inertia, χ σ ^ N = 1 := by
  choose S hS h using fun v => uniform A (ratPlace v)
  have ev : Set.Finite {v | A.GoodAt (ratPlace v)}ᶜ := A.eventually_goodAt
  let i v := (S v).normalCore.index
  have hi v : i v ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen _ (hS v)
    have : (S v).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.finiteIndex_iff.mp inferInstance
  refine ⟨∏ v ∈ ev.toFinset, i v, Finset.prod_ne_zero_iff.mpr (fun v _ => hi v), ?_⟩
  intro p χ hχ v hv σ hσ
  by_cases good : A.GoodAt (ratPlace v)
  · have e : χ σ = 1 := hχ (unram A _ good p hv.symm hσ)
    rw [e, one_pow]
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem i (show v ∈ ev.toFinset from ev.mem_toFinset.mpr good)
  have e : χ (σ ^ i v) = 1 := by
    obtain ⟨g, hg, rfl⟩ := hσ
    change χ ((ratPlace v).loc g ^ i v) = _
    rw [← map_pow]
    obtain ⟨n, hn⟩ := h v p hv.symm (g ^ i v)
      ⟨(S v).normalCore_le ((S v).normalCore.pow_index_mem g), (localInertia _).pow_mem hg _⟩
    rw [← map_pow] at hn
    have hn' := MonoidHom.mem_ker.mp (hχ hn)
    rw [map_pow] at hn'
    apply Units.ext
    rw [← sub_eq_zero]
    apply eq_zero_of_pow_eq_zero (n := p.val ^ n)
    rw [sub_pow_char_pow, ← Units.val_pow_eq_pow_val, hn', Units.val_one, one_pow, sub_self]
  rw [hk, pow_mul, ← map_pow χ, e, one_pow]


private lemma compute :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : Nat.Primes) (χ : GalAbs ℚ →* (ZMod p)ˣ),
      (A.ρₙ p).ker ≤ χ.ker → ∀ k : ℕ,
      (∀ σ ∈ (ratPlace p).inertia, χ σ = cycMod ℚ p σ ^ k) →
      ∀ v ≠ p, (χ (ratPlace v).arithFrob).val ^ N = (v.val : ZMod p) ^ (k * N) := by
  obtain ⟨N, hN, h⟩ := exponent A
  refine ⟨N, hN, fun p χ hχ k hk v hv => ?_⟩
  have nd q (hq : q ≠ p) : ¬ (ratPlace q).p.val ∣ p.val :=
    mt (Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp (mt Subtype.ext hq)
  let ψ := χ ^ N / cycMod ℚ p ^ (k * N)
  have hc : IsClosed (ψ.ker : Set (GalAbs ℚ)) := by
    apply Subgroup.isClosed_of_isOpen
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (A.lc_ρₙ p) 1,
      (cycMod_open_ker ℚ p).mem_nhds (cycMod ℚ p).ker.one_mem]
      with σ h₁ (h₂ : cycMod ℚ p σ = 1)
    rw [map_one] at h₁
    have : χ σ = 1 := hχ h₁
    change ψ σ = 1
    simp [ψ, this, h₂]
  have un q : (ratPlace q).inertia ≤ ψ.ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker, MonoidHom.div_apply, MonoidHom.pow_apply, MonoidHom.pow_apply, div_eq_one]
    by_cases hq : q = p
    · subst q
      rw [hk _ hσ, pow_mul]
    · rw [cycMod_inertia (ratPlace q) (nd q hq) hσ, one_pow, h p χ hχ q hq σ hσ]
  have e : ψ (ratPlace v).arithFrob = 1 := Bore.fr_unram ψ hc un v
  rw [MonoidHom.div_apply, MonoidHom.pow_apply, MonoidHom.pow_apply, div_eq_one] at e
  rw [← Units.val_pow_eq_pow_val, e, Units.val_pow_eq_pow_val, cycMod_arithFrob _ (nd v hv)]
  rfl

private lemma det_roots {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (f : Module.End K V) (S : Submodule K V) (h : S ≤ S.comap f) :
    ∃ R : Multiset (AlgebraicClosure K),
      R.card = Module.finrank K S ∧ R.prod = algebraMap _ _ (f.restrict h).det ∧
      ∀ x ∈ R, (f.charpoly.map (algebraMap _ _)).IsRoot x := by
  let g := (f.restrict h).baseChange (AlgebraicClosure K)
  have sp := IsAlgClosed.splits g.charpoly
  refine ⟨_, sp.natDegree_eq_card_roots.symm.trans
    ((LinearMap.charpoly_natDegree _).trans Module.finrank_baseChange), ?_, ?_⟩
  · rw [← Module.End.det_eq_prod_roots_charpoly_of_splits sp]
    exact LinearMap.det_baseChange _
  · intro x hx
    have he := shortExact S.subtype S.mkQ Subtype.val_injective S.mkQ_surjective
      (by rw [LinearMap.exact_iff, S.ker_mkQ, S.range_subtype])
      (f.restrict h) f (S.mapQ S f h) (fun _ => rfl) (fun _ => rfl)
    rw [he.2.2, Polynomial.map_mul, ← LinearMap.charpoly_baseChange, IsRoot, eval_mul]
    exact mul_eq_zero_of_left ((mem_roots g.charpoly_monic.ne_zero).mp hx) _

/-- For all large p, if the determinant on a Galois-stable subspace restricts to
cyclotomic to a bounded nonnegative power on inertia, then the dimension is
twice that power. -/
theorem balance :
    ∀ᶠ p : Nat.Primes in cofinite,
    ∀ (S : Submodule (ZMod p) (A.Short p))
      (h : ∀ σ, ∀ ⦃x⦄, x ∈ S → A.ρₙ p σ x ∈ S)
      (k : ℕ), k ≤ Module.finrank (ZMod p) S →
      (∀ σ ∈ (ratPlace p).inertia,
        ((A.ρₙ p σ).toLinearMap.restrict (h σ)).det = (cycMod ℚ p σ).val ^ k) →
      Module.finrank (ZMod p) S = 2 * k := by
  have hg : ∀ᶠ v : Nat.Primes in cofinite, A.GoodAt (ratPlace v) := A.eventually_goodAt
  obtain ⟨v, hv⟩ := hg.exists
  obtain ⟨N, hN, hχ⟩ := compute A
  filter_upwards [eventually_cofinite_ne v, short_pure_aux A v hv (2 * A.dim * N)]
    with p hp hpure S h k hk he
  let ρ : GalAbs ℚ →* Module.End (ZMod p) S := {
    toFun σ := (A.ρₙ p σ).toLinearMap.restrict (h σ)
    map_one' := LinearMap.ext fun x => Subtype.ext (show A.ρₙ p 1 x.val = x.val by simp)
    map_mul' σ τ := LinearMap.ext fun x => Subtype.ext
      (show A.ρₙ p (σ * τ) x.val = A.ρₙ p σ (A.ρₙ p τ x.val) by rw [map_mul]; rfl) }
  let χ := (LinearMap.det.comp ρ).toHomUnits
  have ker : (A.ρₙ p).ker ≤ χ.ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ
    have e : ρ σ = 1 := LinearMap.ext fun x => Subtype.ext
      (show A.ρₙ p σ x.val = x.val by rw [hσ]; rfl)
    apply Units.ext
    change (ρ σ).det = 1
    rw [e, map_one]
  have e := hχ p χ ker k (fun σ hσ => Units.ext (he σ hσ)) v hp.symm
  obtain ⟨R, hR, prod, mem⟩ := det_roots (A.ρₙ p (ratPlace v).arithFrob).toLinearMap S (h _)
  change R.prod = algebraMap _ _ (χ (ratPlace v).arithFrob).val at prod
  have hd : Module.finrank (ZMod p) S ≤ 2 * A.dim :=
    S.finrank_le.trans (A.finrank_short p).le
  have r := hpure (N • R) 0 0 (k * N)
    (fun x hx => mem _ (Multiset.mem_nsmul.mp hx).2) (by simp)
    (by rw [Multiset.card_nsmul, hR, mul_comm]; exact Nat.mul_le_mul_right _ hd) (by simp)
    (Nat.zero_le _) (Nat.mul_le_mul_right _ (hk.trans hd))
    (by rw [Multiset.prod_nsmul, prod, ← map_pow, e, map_pow, map_natCast, Multiset.prod_zero,
      one_mul, pow_zero, mul_one])
  rw [mul_zero, add_zero, Multiset.card_nsmul, hR, mul_comm N, Multiset.card_zero, zero_add,
    ← mul_assoc] at r
  exact mul_right_cancel₀ hN r

end BSD.Common.Faltings

end OAI.NumberTheory.BirchSwinnertonDyer

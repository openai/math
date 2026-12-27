module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Auto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Crystal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Aut
import Mathlib.Analysis.Complex.Cardinality

/-!
# Satake transfer

From realized parameters to integral pure models, and
application of pole control.
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

noncomputable section

open Abelian Filter
open scoped Topology

open BSD BSD.Common

/-! ## Integrality using all finite places -/

private lemma iso (p : Nat.Primes) : Nonempty (PadicAlgCl p ≃+* ℂ) :=
  exists_equivComplex ℚ_[p]

open Cardinal in
private lemma extend {L : Type} [Field L] [NumberField L]
    (p : Nat.Primes) (f : L →+* ℂ) (g : L →+* PadicAlgCl p) :
    ∃ ι : PadicAlgCl p ≃+* ℂ, ∀ x, ι.symm (f x) = g x := by
  have hi : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have he : #ℂ = #(PadicAlgCl p) := mk_congr (iso p).some.symm.toEquiv
  have : Countable L := by
    exact (Module.finBasis ℚ L).equivFun.injective.countable
  obtain ⟨σ, h⟩ := Modular.Geo.exists_equiv_ext hi he f g f.injective g.injective
  exact ⟨σ.symm, h⟩

open NumberField IsDedekindDomain in
private lemma integral_nf {L : Type} [Field L] [NumberField L]
    (f : L →+* ℂ) (x : L)
    (h : ∀ (p : Nat.Primes) (ι : PadicAlgCl p ≃+* ℂ),
      ‖ι.symm (f x)‖ ≤ 1) :
    IsIntegral ℤ x := by
  let := choices L
  have ok (v : FPlace L) : v.toPrime.valuation L x ≤ 1 := by
    rw [← v.norm_le_one_iff]
    let g : v.Completion →ₐ[ℚ_[v.p]] PadicAlgCl v.p := IsAlgClosed.lift
    obtain ⟨ι, e⟩ := extend v.p f (g.toRingHom.comp (algebraMap L v.Completion))
    have bound := h v.p ι
    rw [e] at bound
    rw [← norm_algHom g]
    exact bound
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 L) L x (FPlace.equivPrime.surjective.forall.mpr ok)
  exact y.property

open IntermediateField in
private lemma integral_complex (x : ℂ) (hx : IsAlgebraic ℚ x)
    (h : ∀ (p : Nat.Primes) (ι : PadicAlgCl p ≃+* ℂ), ‖ι.symm x‖ ≤ 1) :
    IsIntegral ℤ x := by
  let L := ℚ⟮x⟯
  have : FiniteDimensional ℚ L := adjoin.finiteDimensional hx.isIntegral
  have : NumberField L := ⟨⟩
  let y : L := ⟨x, mem_adjoin_simple_self _ _⟩
  exact (integral_nf L.val.toRingHom y h).map (L.val.restrictScalars ℤ)

/-! ## Pure spectra -/

variable {E : IntermediateField ℚ ℂ} {l : Multiset ℂ}

open Polynomial in
private lemma algebraic [FiniteDimensional ℚ E]
    (coeffs : ∀ i, (charPoly l).coeff i ∈ E)
    (x : ℂ) (hx : x ∈ l) :
    IsAlgebraic ℚ x := by
  have mem : x ∈ (charPoly l).roots := by
    rwa [charPoly, roots_multiset_prod_X_sub_C]
  have lifts' : charPoly l ∈ lifts (algebraMap E ℂ) :=
    (lifts_iff_coeff_lifts _).mpr (fun i => ⟨⟨_, coeffs i⟩, rfl⟩)
  obtain ⟨p, ep⟩ := (mem_lifts _).mp lifts'
  rw [← ep, mem_roots'] at mem
  have nz : p ≠ 0 := by
    intro eq
    exact mem.1 (by rw [eq, Polynomial.map_zero])
  have alg : IsAlgebraic E x :=
    ⟨p, nz, by rw [← eval_map_algebraMap]; exact mem.2⟩
  exact (isIntegral_trans x alg.isIntegral).isAlgebraic

open Polynomial in
private lemma permutes (coeffs : ∀ i, (charPoly l).coeff i ∈ E)
    (σ : ℂ ≃+* ℂ) (fix : ∀ x ∈ E, σ x = x) :
    l.map σ = l := by
  have e : (charPoly l).map σ.toRingHom = charPoly l := by
    ext i
    rw [coeff_map]
    exact fix _ (coeffs i)
  have e' : charPoly (l.map σ) = charPoly l := by
    refine Eq.trans ?_ e
    simp [charPoly, Polynomial.map_multiset_prod]
  simpa only [charPoly, roots_multiset_prod_X_sub_C] using congrArg roots e'

private lemma pure_scaled [FiniteDimensional ℚ E]
    {q w b : ℕ} (pos : 0 < q)
    (coeffs : ∀ i, (charPoly l).coeff i ∈ E)
    (mag : ∀ x ∈ l, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (q : ℝ) ^ (w/2 - (b : ℝ)))
    (pad : ∀ x ∈ l, ∀ (p : Nat.Primes) (ι : PadicAlgCl p ≃+* ℂ),
      ‖(q : PadicAlgCl p)^b * ι.symm x‖ ≤ 1) :
    PureAt E q w (l.map (fun x => (q : ℂ)^b * x)) where
  integral := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    refine integral_complex _ ((?_ : IsAlgebraic ℚ ((q : ℂ)^b)).mul
      (algebraic coeffs x hx)) ?_
    · exact (isIntegral_natCast (R := ℤ) _).tower_top.isAlgebraic.pow _
    · intro p ι
      rw [map_mul, map_pow, map_natCast]
      exact pad x hx p ι
  norm := by
    intro y hy σ
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, mag _ hx,
      Complex.norm_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    ring_nf
  moment := by
    apply moments_iff.mpr
    intro σ fix
    calc
      _ = (l.map σ).map (fun x => (q : ℂ)^b * x) := by
        simp
      _ = _ := by rw [permutes coeffs σ fix]

variable {K : Type} [Field K] [NumberField K] [Places K]
  {a u : Params (standard K)} {n : ℕ}

local notation "F" => standard K

private lemma Realized.pure (h : Realized F n a) :
    ∃ (E : IntermediateField ℚ ℂ) (w b : ℕ),
      FiniteDimensional ℚ E ∧
      ∀ᶠ v in cofinite, PureAt E ((F).q v) w (twist b a v) := by
  obtain ⟨good, t, J, E, cof, fin, eig, systems⟩ := h
  obtain ⟨j, low⟩ := J.bddBelow
  let b := (max (-j) (-t)).toNat
  let w := (t + 2*b).toNat
  have wt : (w : ℤ) = t + 2*b := Int.toNat_of_nonneg (by dsimp [b]; omega)
  have mag : (w : ℝ)/2 - b = t/2 := by
    have wt' : (w : ℝ) = (t : ℝ) + 2*b := by exact_mod_cast wt
    rw [wt']; ring
  refine ⟨E, w, b, fin, ?_⟩
  filter_upwards [cof] with v hv
  rw [twist, Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  obtain ⟨_, coeffs, weight⟩ := eig v hv
  refine pure_scaled (FPlace.q_pos v) coeffs (mag.symm ▸ weight) ?_
  intro x hx p ι
  obtain ⟨⟨ρ, c, m⟩, data⟩ := systems p ι
  by_cases char : (F).p v = p
  swap
  · exact_mod_cast (m v hv char).bound c x hx (((F).q v)^b)
  let f := FPlace.inertiaDeg ℚ v
  have eq : FPlace.q v = p.val ^ f := by
    rw [← char]
    exact FPlace.q_eq_p_pow v
  rw [eq, Nat.cast_pow]
  refine crystal_bound (data v hv char f eq) b (fun i hi => ?_) x hx
  have : j ≤ i := low hi
  dsimp [b]
  omega

/-! ## Pure model to conclusions -/

variable {p : Nat.Primes}

section
variable [Algebra ℚ_[p] ℂ] {ι : PadicAlgCl p ≃+* ℂ}

private lemma Eligible.model_of_match (h : Eligible F n a)
    (normal : Normalizes a u) (hι : Aligned ι) {ρ : Rep K p n} (c : Continuous ρ)
    (m : ∀ᶠ v in cofinite, Matches F (coh n a) ι ρ v) :
    ∃ V w, Exhibits p V w u ∧ V.dim = n ∧ (V.Irred → Irred ρ) := by
  obtain ⟨E, w, b, _, pure⟩ := h.2.pure
  obtain ⟨V, pv, e, dim, ir⟩ := mirror hι pure c m
  exact ⟨V, w, ⟨⟨_, pv⟩, normal.eq_pure e pv.pureAt⟩, dim, ir⟩

private lemma Eligible.model (h : Eligible F n a)
    (normal : Normalizes a u) (hι : Aligned ι) :
    ∃ V w, Exhibits p V w u := by
  obtain ⟨_, _, _, _, cof, _, _, sys⟩ := h.2
  obtain ⟨ρ, c, m⟩ := (sys p ι).1
  have mm := ((eventually_mem_set.mpr cof).and (away p)).mono fun v hv => m v hv.1 hv.2
  obtain ⟨V, w, v, _⟩ := h.model_of_match normal hι c mm
  exact ⟨_, _, v⟩
end

private lemma Eligible.irred (h : Eligible F n a)
    (normal : Normalizes a u) {Λ} (cΛ : Completion F (pair u (dual u)) Λ)
    (mild : -1 ≤ meromorphicOrderAt Λ 1)
    (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : Rep K p n) (c : Continuous ρ)
    (m : ∀ᶠ v in cofinite, Matches F (coh n a) ι ρ v) :
    Irred ρ := by
  let := (ι.toRingHom.comp (algebraMap ℚ_[p] _)).toAlgebra
  have hι : Aligned ι := fun _ => rfl
  obtain ⟨V, _, showV, dim, ir⟩ := h.model_of_match normal hι c m
  exact ir (showV.irred (dim.symm ▸ h.1) cΛ mild)

private theorem transfer : Transfer F := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨ι⟩ := iso ℓ
  let := (ι.toRingHom.comp (algebraMap ℚ_[ℓ] _)).toAlgebra
  have hι : Aligned ι := fun _ => rfl
  intro n a u h normal
  obtain ⟨_, _, x⟩ := h.model normal hι
  refine ⟨?_, ?_, fun _ c mild _ => h.irred normal c mild⟩
  · exact fun _ _ c d fe => c.rh d fe x.controls x.dual.controls
  · intro _ _ _ h' normal' _ _ c d fe
    obtain ⟨_, _, y⟩ := h'.model normal' hι
    exact c.rh d fe (x.pair y).controls (x.dual.pair y.dual).controls

end

public theorem goal_impl : Goal canonical := by
  refine ⟨reflection, ?_⟩
  intro K _ _
  let := choices K
  exact transfer

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

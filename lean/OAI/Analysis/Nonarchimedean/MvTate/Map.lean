module

public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.Analysis.Nonarchimedean.MvTate.Basic
public import OAI.Analysis.Nonarchimedean.IsometricRingEquiv

/-!
# Changing coefficients and radii of the Tate algebra

Applying a contractive homomorphism to coefficients and restricting to a smaller
polydisc both define contractive homomorphisms. For finitely many radii below
one the monomial weights tend to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.MvTate

open Filter
open scoped Topology

variable {σ R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

variable {r s : σ → Radius}

instance [NormOneLeOne R] : NormOneLeOne (MvTate R r) := ⟨norm_one_eq.trans_le norm_one_le⟩

theorem norm_X_le [NormOneLeOne R] (i : σ) :
    ‖(X i : MvTate R r)‖ ≤ r i :=
  (norm_X_eq _).trans_le <| mul_le_of_le_one_left (r i).2.le norm_one_le

/-- Constant embedding. -/
def C : R →+*₁ MvTate R r :=
  ⟨constantHom, fun a => (norm_constantHom a).le⟩

theorem constantHom_eq_C : (constantHom : R →+* MvTate R r) = C.toRingHom := rfl

theorem algebraMap_eq_C {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    algebraMap A (MvTate R r) a = C (algebraMap A R a) := rfl

theorem C_mul (a : R) (f : MvTate R r) : C a * f = a • f :=
  (Algebra.smul_def a f).symm

@[simp] theorem norm_C (a : R) : ‖(C a : MvTate R r)‖ = ‖a‖ := norm_constantHom a

theorem isometry_C : Isometry (C : R →+*₁ MvTate R r) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr norm_C

theorem C_injective : Function.Injective (C : R →+*₁ MvTate R r) := constantHom_injective

@[simp] theorem toSeries_C (a : R) :
    (C a : MvTate R r).toSeries = MvPowerSeries.C a := rfl

theorem coeff_C [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (C a : MvTate R r) = if d = 0 then a else 0 := coeff_constantHom d a

theorem ofMvPolynomial_C (a : R) :
    ofMvPolynomial r (MvPolynomial.C a) = C a := ofMvPolynomial_C_eq_constantHom a

@[simp] theorem coeff_C_mul (d : σ →₀ ℕ) (a : R) (f : MvTate R r) :
    coeff d (C a * f) = a * coeff d f := by rw [C_mul, coeff_smul, smul_eq_mul]

@[simp] theorem coeff_mul_C (d : σ →₀ ℕ) (a : R) (f : MvTate R r) :
    coeff d (f * C a) = coeff d f * a := by rw [mul_comm, coeff_C_mul, mul_comm]

theorem monomial_eq (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvTate R r) = C a * ∏ i ∈ d.support, X i ^ d i := by
  simpa only [ofMvPolynomial_monomial, map_mul, ofMvPolynomial_C, Finsupp.prod, map_prod,
    map_pow, ofMvPolynomial_X] using
      congrArg (ofMvPolynomial r) (MvPolynomial.monomial_eq (σ := σ) (s := d) (a := a))

/-- Projection to the constant term. -/
def constantCoeff : MvTate R r →+*₁ R :=
  ⟨MvPowerSeries.constantCoeff.comp toSeriesHom, fun f =>
    show ‖coeff 0 f‖ ≤ _ by simpa using norm_coeff_le f 0⟩

theorem coeff_zero_eq (f : MvTate R r) :
    coeff 0 f = constantCoeff f := rfl

@[simp] theorem constantCoeff_toSeries (f : MvTate R r) :
    MvPowerSeries.constantCoeff f.toSeries = constantCoeff f := rfl

@[simp] theorem constantCoeff_ofMvPolynomial (p : MvPolynomial σ R) :
    constantCoeff (ofMvPolynomial r p) = MvPolynomial.constantCoeff p := rfl

@[simp] theorem constantCoeff_C (a : R) :
    constantCoeff (C a : MvTate R r) = a := by
  classical
  rw [← coeff_zero_eq, coeff_C, ite_eq_left rfl]

@[simp] theorem constantCoeff_comp_C :
    constantCoeff.comp (C : R →+*₁ MvTate R r) =
      .id R := ContractiveHom.ext (constantCoeff_C (r := r))

@[simp] theorem constantCoeff_X (i : σ) :
    constantCoeff (X i : MvTate R r) = 0 := by
  classical
  rw [← coeff_zero_eq, coeff_X, ite_eq_right (Ne.symm (by simp))]

@[simp] theorem constantCoeff_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvTate R r) :
    constantCoeff (a • f) = a • constantCoeff f := rfl

@[simp] theorem constantCoeff_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    constantCoeff (algebraMap A (MvTate R r) a) = algebraMap A R a :=
  constantCoeff_C _

theorem weight_mono (d : σ →₀ ℕ) : Monotone (fun r => weight r d) :=
  fun r _ h => Finset.prod_le_prod₀
    (fun i _ => pow_nonneg (r i).2.le _)
    fun i _ => pow_le_pow_left₀ (r i).2.le (h i) _

/-- Build a contracting homomorphism into the Tate algebra, from series data. -/
def mkHom {D : Type*} [SeminormedRing D] (f : D →+* MvPowerSeries σ R)
    (hb : ∀ a d, ‖MvPowerSeries.coeff d (f a)‖ * weight r d ≤ ‖a‖)
    (ht : ∀ a, Tendsto (fun d => ‖MvPowerSeries.coeff d (f a)‖ * weight r d)
      cofinite (𝓝 0)) : D →+*₁ MvTate R r where
  toFun a := ⟨f a, ht a⟩
  map_zero' := toSeries_injective (map_zero f)
  map_one' := toSeries_injective (map_one f)
  map_add' a b := toSeries_injective (map_add f a b)
  map_mul' a b := toSeries_injective (map_mul f a b)
  norm_le' a := norm_le_iff.mpr (hb a)

@[simp] theorem toSeries_mkHom {D : Type*} [SeminormedRing D]
    (f : D →+* MvPowerSeries σ R) (hb ht) (a) :
    (mkHom (r := r) f hb ht a).toSeries = f a := rfl

/-- Restriction to a smaller closed disc. -/
def restrict (h : s ≤ r) : MvTate R r →+*₁ MvTate R s :=
  mkHom toSeriesHom
    (fun f d => (mul_le_mul_of_nonneg_left (weight_mono d h) (norm_nonneg _)).trans
      (norm_coeff_le f d))
    fun f => squeeze_zero (fun d => mul_nonneg (norm_nonneg _) (weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_left (weight_mono d h) (norm_nonneg _)) f.tendsto_norm_coeff_mul_weight

section

variable (h : s ≤ r)

@[simp] theorem toSeries_restrict (f : MvTate R r) :
    (restrict h f).toSeries = f.toSeries := rfl

@[simp] theorem coeff_restrict (f : MvTate R r) (d) :
    coeff d (restrict h f) = coeff d f := rfl

@[simp] theorem constantCoeff_restrict (f : MvTate R r) :
    constantCoeff (restrict h f) = constantCoeff f := rfl

theorem restrict_injective :
    Function.Injective (restrict (R := R) h) :=
  fun _ _ e => toSeries_injective (congrArg (toSeries (r := s)) e)

@[simp] theorem restrict_C (a : R) :
    restrict h (C a) = C a := rfl

@[simp] theorem restrict_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    restrict (R := R) h (algebraMap _ _ a) = algebraMap _ _ a := rfl

@[simp] theorem restrict_monomial (d) (a : R) :
    restrict h (monomial d a) = monomial d a := rfl

@[simp] theorem restrict_X (i : σ) :
    restrict (R := R) h (X i) = X i := rfl

@[simp] theorem restrict_ofMvPolynomial (p : MvPolynomial σ R) :
    restrict h (ofMvPolynomial r p) = ofMvPolynomial s p := rfl

@[simp] theorem restrict_smul {A : Type*} [CommSemiring A] [Algebra A R]
    (a : A) (f : MvTate R r) :
    restrict h (a • f) = a • restrict h f := rfl

@[simp] theorem restrict_refl :
    restrict (R := R) (le_refl r) = .id _ := rfl

@[simp] theorem restrict_comp {t} (h' : t ≤ s) :
    (restrict h').comp (restrict (R := R) h) = restrict (h'.trans h) := rfl

end

variable (φ : R →+*₁ S)

/-- Map coefficients. -/
def map : MvTate R r →+*₁ MvTate S r :=
  mkHom ((MvPowerSeries.map φ.toRingHom).comp toSeriesHom)
    (fun f d => (mul_le_mul_of_nonneg_right (φ.norm_le (coeff d f))
      (weight_pos _ _).le).trans (norm_coeff_le f d))
    fun f => squeeze_zero (fun d => mul_nonneg (norm_nonneg _) (weight_pos _ d).le)
      (fun d => mul_le_mul_of_nonneg_right (φ.norm_le (coeff d f)) (weight_pos _ _).le)
      f.tendsto_norm_coeff_mul_weight

@[simp] theorem toSeries_map (f : MvTate R r) :
    (map φ f).toSeries = MvPowerSeries.map φ.toRingHom f.toSeries := rfl

@[simp] theorem coeff_map (f : MvTate R r) (d) :
    coeff d (map φ f) = φ (coeff d f) := rfl

@[simp] theorem constantCoeff_map (f : MvTate R r) :
    constantCoeff (map φ f) = φ (constantCoeff f) := rfl

@[simp] theorem map_C (a : R) :
    map (r := r) φ (C a) = C (φ a) :=
  toSeries_injective (MvPowerSeries.map_C ..)

@[simp] theorem map_algebraMap {A : Type*} [CommSemiring A] [Algebra A R] (a : A) :
    map (r := r) φ (algebraMap _ _ a) = C (φ (algebraMap _ _ a)) := map_C φ _

@[simp] theorem map_monomial (d) (a : R) :
    map (r := r) φ (monomial d a) = monomial d (φ a) :=
  toSeries_injective (MvPowerSeries.map_monomial ..)

@[simp] theorem map_X (i : σ) :
    map (r := r) φ (X i) = X i :=
  toSeries_injective (MvPowerSeries.map_X ..)

@[simp] theorem map_ofMvPolynomial (p : MvPolynomial σ R) :
    map φ (ofMvPolynomial r p) =
      ofMvPolynomial r (MvPolynomial.map φ.toRingHom p) := by ext; simp [MvPolynomial.coeff_map]

@[simp] theorem map_smulₛₗ (a : R) (f : MvTate R r) :
    map φ (a • f) = φ a • map φ f := by rw [← C_mul, map_mul, map_C, C_mul]

theorem map_restrict (h : s ≤ r) (f : MvTate R r) :
    map φ (restrict h f) = restrict h (map φ f) := rfl

@[simp] theorem map_id : map (r := r) (ContractiveHom.id R) = .id _ := rfl

theorem map_comp (ψ : S →+*₁ T) :
    map (r := r) (ψ.comp φ) = (map ψ).comp (map φ) := rfl

variable {φ}

theorem map_injective (h : Function.Injective φ) :
    Function.Injective (map (r := r) φ) := by
  intro f g he
  ext d
  apply h
  rw [← coeff_map, ← coeff_map, he]

theorem isometry_map (h : Isometry φ) :
    Isometry (map (r := r) φ) := by
  rw [AddMonoidHomClass.isometry_iff_norm] at h ⊢
  intro f
  simp only [norm_eq, coeff_map, h]

theorem denseRange_map (h : DenseRange φ) :
    DenseRange (map (r := r) φ) := by
  intro f
  refine denseRange_ofMvPolynomial.induction_on f isClosed_closure ?_
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [ofMvPolynomial_C]
    refine h.induction_on a (isClosed_closure.preimage C.continuous) fun b => ?_
    exact subset_closure ⟨C b, map_C ..⟩
  | add p q hp hq =>
    rw [map_add]
    exact (map φ).toRingHom.range.topologicalClosure.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, ofMvPolynomial_X]
    exact (map φ).toRingHom.range.topologicalClosure.mul_mem hp
      (subset_closure ⟨X i, map_X ..⟩)

/-- Map an isometric isomorphism. -/
def mapEquiv (φ : R ≃+*₁ S) : MvTate R r ≃+*₁ MvTate S r :=
  .ofHomInv (map φ.hom) (map φ.symm.hom)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

@[simp] theorem mapEquiv_apply (φ : R ≃+*₁ S) (f : MvTate R r) :
    mapEquiv φ f = map φ.hom f := rfl

@[simp] theorem mapEquiv_symm (φ : R ≃+*₁ S) :
    (mapEquiv (r := r) φ).symm = mapEquiv φ.symm := rfl

/-! ## Decay of monomial weights -/

theorem weight_const (r : Radius) (d : σ →₀ ℕ) :
    weight (fun _ => r) d = (r : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

variable [Finite σ]

/-- Choose a common upper bound below one. -/
theorem exists_radius_lt_one {x : σ → ℝ} (h : ∀ i, x i < 1) :
    ∃ t : Radius, t < 1 ∧ ∀ i, x i ≤ t := by
  let s := insert (0:ℝ) (Set.range x)
  obtain ⟨a, ha, hm⟩ := Set.exists_max_image s id ((Set.finite_range _).insert 0)
    ⟨0, Set.mem_insert _ _⟩
  have : a < 1 := by
    rcases ha with rfl | ⟨i, rfl⟩
    · exact one_pos
    · exact h i
  obtain ⟨b, hb, hb'⟩ := exists_between this
  exact ⟨⟨b, lt_of_le_of_lt (hm _ (Set.mem_insert _ _)) hb⟩,
    hb', fun i => (hm _ (Or.inr ⟨i, rfl⟩)).trans hb.le⟩

private theorem tendsto_degree :
    Tendsto (Finsupp.degree : (σ →₀ ℕ) → ℕ) cofinite atTop :=
  tendsto_atTop.2 fun n =>
    (Finsupp.finite_of_degree_le n).subset (fun d h => show d.degree ≤ n from le_of_not_ge h)

theorem tendsto_weight (hr : ∀ i, r i < 1) :
    Tendsto (weight r) cofinite (𝓝 0) := by
  obtain ⟨t, ht, h⟩ := exists_radius_lt_one (x := fun i => r i) hr
  refine squeeze_zero (fun d => (weight_pos _ d).le)
    (fun d => weight_mono d (show r ≤ (fun _ => t) from h)) ?_
  simp only [weight_const]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one t.2.le ht).comp tendsto_degree

end OAI.Analysis.Nonarchimedean.MvTate

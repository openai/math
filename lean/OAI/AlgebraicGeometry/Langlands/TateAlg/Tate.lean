module

public import Mathlib.RingTheory.MvPowerSeries.Restricted
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Tate algebras

`TateAlg σ A` is the strict Tate algebra in variables indexed by `σ` over an
ultrametric normed ring. We set up its algebra, coefficient access and
Gauss norm via restricted multivariate formal power series.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands

open Filter Topology

/-- Strict Tate algebra, as a subring of formal power series. -/
def TateAlg (σ A : Type*) [NormedCommRing A] [IsUltrametricDist A] : Type _ :=
  ↥(MvPowerSeries.IsRestricted.subring (R := A) (1 : σ → ℝ))

namespace TateAlg

variable {σ A : Type*} [NormedCommRing A] [IsUltrametricDist A]

instance : CommRing (TateAlg σ A) := inferInstanceAs (CommRing ↥(_ : Subring _))

/-- Inclusion in formal power series. -/
def series : TateAlg σ A →+* MvPowerSeries σ A := Subring.subtype _

lemma series_injective : Function.Injective (series (σ := σ) (A := A)) :=
  Subtype.val_injective

section Algebra

variable (R : Type*) [CommSemiring R] [Algebra R A]

def subalgebra : Subalgebra R (MvPowerSeries σ A) where
  __ := MvPowerSeries.IsRestricted.subring (1 : σ → ℝ)
  algebraMap_mem' _ := by rw [MvPowerSeries.algebraMap_apply]; exact MvPowerSeries.isRestricted_C ..

instance : Algebra R (TateAlg σ A) :=
  inferInstanceAs (Algebra R ↥(subalgebra (A := A) (σ := σ) R))

variable {R} in
@[simp]
lemma series_algebraMap (r : R) :
    series (algebraMap R (TateAlg σ A) r) = MvPowerSeries.C (algebraMap R A r) :=
  MvPowerSeries.algebraMap_apply

instance {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S A] [IsScalarTower R S A] :
    IsScalarTower R S (TateAlg σ A) :=
  .of_algebraMap_eq fun r => series_injective (by simp [IsScalarTower.algebraMap_apply R S A])

variable {R} in
@[simp] lemma series_smul (r : R) (x : TateAlg σ A) :
    series (r • x) = r • series x := rfl

end Algebra

/-- Coefficient of a strict series. -/
def coeff (n : σ →₀ ℕ) : TateAlg σ A →ₗ[A] A :=
  (MvPowerSeries.coeff n).comp (subalgebra A).val.toLinearMap

@[simp] lemma coeff_series (x : TateAlg σ A) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (series x) = coeff n x := rfl

@[ext]
lemma ext {x y : TateAlg σ A} (h : ∀ n, coeff n x = coeff n y) : x = y :=
  series_injective (MvPowerSeries.ext h)

lemma coeff_mul [DecidableEq σ] (n : σ →₀ ℕ) (x y : TateAlg σ A) :
    coeff n (x * y) = ∑ i ∈ Finset.antidiagonal n, coeff i.1 x * coeff i.2 y := by
  simp only [← coeff_series, map_mul, MvPowerSeries.coeff_mul]

lemma coeff_algebraMap [DecidableEq σ] {R : Type*} [CommSemiring R] [Algebra R A]
    (n : σ →₀ ℕ) (r : R) :
    coeff n (algebraMap R (TateAlg σ A) r) = if n = 0 then algebraMap R A r else 0 := by
  rw [← coeff_series, series_algebraMap, MvPowerSeries.coeff_C]

lemma tendsto_coeff (x : TateAlg σ A) : Tendsto (fun n => coeff n x) cofinite (𝓝 0) := by
  have : MvPowerSeries.IsRestricted 1 (series x) := x.property
  simpa [MvPowerSeries.IsRestricted, tendsto_zero_iff_norm_tendsto_zero, Finsupp.prod] using this

instance : Norm (TateAlg σ A) := ⟨fun x => ⨆ n, ‖coeff n x‖⟩

lemma norm_eq (x : TateAlg σ A) : ‖x‖ = ⨆ n, ‖coeff n x‖ := rfl

lemma norm_coeff_le (x : TateAlg σ A) (n : σ →₀ ℕ) : ‖coeff n x‖ ≤ ‖x‖ :=
  le_ciSup x.tendsto_coeff.norm.bddAbove_range_of_cofinite n

lemma norm_le_iff {x : TateAlg σ A} {r : ℝ} : ‖x‖ ≤ r ↔ ∀ n, ‖coeff n x‖ ≤ r :=
  ⟨fun h n => (norm_coeff_le x n).trans h, fun h => ciSup_le h⟩

lemma nonneg (x : TateAlg σ A) : 0 ≤ ‖x‖ :=
  (norm_nonneg _).trans (norm_coeff_le x 0)

lemma ultra (x y : TateAlg σ A) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine norm_le_iff.mpr fun n => ?_
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (x.norm_coeff_le n) (y.norm_coeff_le n))

def ringNorm : RingNorm (TateAlg σ A) where
  toFun := norm
  map_zero' := by simp [norm_eq]
  add_le' x y := (ultra x y).trans (max_le (le_add_of_nonneg_right (nonneg y))
    (le_add_of_nonneg_left (nonneg x)))
  neg' := by simp [norm_eq]
  mul_le' x y := by
    classical
    refine norm_le_iff.mpr fun n => ?_
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (nonneg x) (nonneg y)) fun i _ => ?_
    exact (norm_mul_le ..).trans
      (mul_le_mul (x.norm_coeff_le _) (y.norm_coeff_le _) (norm_nonneg _) (nonneg x))
  eq_zero_of_map_eq_zero' x h := by
    change ‖x‖ = 0 at h
    ext n
    simpa using (x.norm_coeff_le n).trans h.le

instance : NormedCommRing (TateAlg σ A) where
  toNormedRing := { ringNorm.toNormedRing with toNorm := inferInstance }
  mul_comm := mul_comm

instance : IsUltrametricDist (TateAlg σ A) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ultra

instance {K : Type*} [NormedField K] [NormedAlgebra K A] :
    NormedAlgebra K (TateAlg σ A) where
  norm_smul_le c x := by
    refine norm_le_iff.mpr fun n => ?_
    rw [LinearMap.map_smul_of_tower, norm_smul]
    exact mul_le_mul_of_nonneg_left (x.norm_coeff_le n) (norm_nonneg _)

lemma norm_coeff_sub_le (x y : TateAlg σ A) (n : σ →₀ ℕ) :
    dist (coeff n x) (coeff n y) ≤ dist x y := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
  exact norm_coeff_le ..

lemma lipschitz_coeff (n : σ →₀ ℕ) : LipschitzWith 1 (coeff (A := A) n) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using norm_coeff_sub_le x y n

@[fun_prop]
lemma continuous_coeff (n : σ →₀ ℕ) : Continuous (coeff (A := A) n) := (lipschitz_coeff n).continuous

/-- Construct a Tate series from coefficients tending to zero. -/
def mk (f : (σ →₀ ℕ) → A) (h : Tendsto f cofinite (𝓝 0)) : TateAlg σ A :=
  ⟨f, by
    change Tendsto (fun n => ‖f n‖ * _) _ _
    simpa [Finsupp.prod] using h.norm⟩

@[simp] lemma coeff_mk (f : (σ →₀ ℕ) → A) (h) (n : σ →₀ ℕ) :
    coeff n (mk f h) = f n := rfl

instance [CompleteSpace A] : CompleteSpace (TateAlg σ A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have cauchy (n : σ →₀ ℕ) : CauchySeq (fun i => coeff n (u i)) :=
    hu.map (lipschitz_coeff n).uniformContinuous
  choose f hf using fun n => cauchySeq_tendsto_of_complete (cauchy n)
  have uniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ n, dist (coeff n (u i)) (f n) ≤ ε := by
    obtain ⟨i, hi⟩ := Metric.cauchySeq_iff.mp hu ε hε
    filter_upwards [eventually_ge_atTop i] with j hj n
    apply le_of_tendsto (tendsto_const_nhds.dist (hf n))
    filter_upwards [eventually_ge_atTop i] with k hk
    exact (norm_coeff_sub_le (u j) (u k) n).trans (hi _ hj _ hk).le
  have null : Tendsto f cofinite (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨i, hi⟩ := (uniform _ (half_pos hε)).exists
    filter_upwards [Metric.tendsto_nhds.mp (u i).tendsto_coeff ε hε] with n hn
    refine (IsUltrametricDist.dist_triangle_max _ (coeff n (u i)) _).trans_lt (max_lt ?_ hn)
    rw [dist_comm]
    exact (hi _).trans_lt (half_lt_self hε)
  refine ⟨mk f null, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [uniform _ (half_pos hε)] with i hi
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt (norm_le_iff.mpr ?_) (half_lt_self hε)
  simpa [dist_eq_norm_sub] using hi

omit [IsUltrametricDist A] in
lemma restricted_coe (p : MvPolynomial σ A) :
    MvPowerSeries.IsRestricted 1 (p : MvPowerSeries σ A) := by
  refine tendsto_const_nhds.congr' ?_
  have hs : (↑p.support : Set (σ →₀ ℕ))ᶜ ∈ cofinite := by simp [Filter.mem_cofinite]
  filter_upwards [hs] with n hn
  have : p.coeff n = 0 := not_not.mp (mt MvPolynomial.mem_support_iff.mpr hn)
  simp [this]

/-- Inclusion of polynomials. -/
def ofPoly : MvPolynomial σ A →ₐ[A] TateAlg σ A where
  toFun p := ⟨p, restricted_coe p⟩
  map_zero' := series_injective MvPolynomial.coe_zero
  map_one' := series_injective MvPolynomial.coe_one
  map_add' p q := series_injective (MvPolynomial.coe_add p q)
  map_mul' p q := series_injective (MvPolynomial.coe_mul p q)
  commutes' a := series_injective (MvPolynomial.coe_C a)

@[simp] lemma series_ofPoly (p : MvPolynomial σ A) : series (ofPoly p) = p := rfl

@[simp] lemma coeff_ofPoly (p : MvPolynomial σ A) (n : σ →₀ ℕ) :
    coeff n (ofPoly p) = p.coeff n := rfl

lemma ofPoly_injective : Function.Injective (ofPoly (σ := σ) (A := A)) := by
  intro x y h
  ext n
  rw [← coeff_ofPoly, ← coeff_ofPoly, h]

def monomial (n : σ →₀ ℕ) : A →ₗ[A] TateAlg σ A :=
  ofPoly.toLinearMap.comp (MvPolynomial.monomial n)

@[simp]
lemma ofPoly_monomial (n : σ →₀ ℕ) (a : A) :
    ofPoly (MvPolynomial.monomial n a) = monomial n a := rfl

lemma coeff_monomial [DecidableEq σ] (n m : σ →₀ ℕ) (a : A) :
    coeff n (monomial m a) = if m = n then a else 0 :=
  MvPolynomial.coeff_monomial n m a

@[simp]
lemma coeff_monomial_same (n : σ →₀ ℕ) (a : A) :
    coeff n (monomial n a) = a := by
  classical
  simp [coeff_monomial]

@[simp]
lemma norm_monomial (n : σ →₀ ℕ) (a : A) : ‖monomial n a‖ = ‖a‖ := by
  classical
  apply le_antisymm
  · refine norm_le_iff.mpr fun m => ?_
    rw [coeff_monomial]
    split <;> simp
  · simpa using norm_coeff_le (monomial n a) n

lemma monomial_zero (a : A) :
    monomial (σ := σ) 0 a = algebraMap A (TateAlg σ A) a :=
  ofPoly.commutes a

@[simp]
lemma norm_algebraMap (a : A) : ‖algebraMap A (TateAlg σ A) a‖ = ‖a‖ := by
  rw [← monomial_zero, norm_monomial]

def X (i : σ) : TateAlg σ A := ofPoly (MvPolynomial.X i)

lemma norm_X (i : σ) : ‖X (A := A) i‖ = ‖(1 : A)‖ :=
  norm_monomial _ _

@[simp]
lemma ofPoly_X (i : σ) : ofPoly (A := A) (MvPolynomial.X i) = X i := rfl

lemma hasSum_monomial (x : TateAlg σ A) : HasSum (fun n => monomial n (coeff n x)) x := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ n in cofinite, ‖coeff n x‖ < ε / 2 :=
    x.tendsto_coeff.norm.eventually (gt_mem_nhds (by simpa using half_pos hε))
  have hf : {n | ¬ ‖coeff n x‖ < ε / 2}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt (norm_le_iff.mpr fun n => ?_) (half_lt_self hε)
  rw [map_sub, map_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split
  · simpa using (half_pos hε).le
  · rename_i hn
    have : ‖coeff n x‖ < ε / 2 := by
      by_contra h'
      exact hn (hs (hf.mem_toFinset.mpr h'))
    simpa using this.le

lemma denseRange_ofPoly : DenseRange (ofPoly (σ := σ) (A := A)) := by
  intro x
  refine mem_closure_of_tendsto (hasSum_monomial x) ?_
  refine Eventually.of_forall fun s => ?_
  exact ⟨∑ n ∈ s, MvPolynomial.monomial n (coeff n x), map_sum ..⟩

instance [NormOneClass A] : NormOneClass (TateAlg σ A) where
  norm_one := by simpa only [map_one, norm_one] using norm_algebraMap (σ := σ) (1 : A)

@[simp] lemma norm_X_of_normOneClass [NormOneClass A] (i : σ) : ‖X (A := A) i‖ = 1 := by
  rw [norm_X, norm_one]

instance [Nontrivial A] : Nontrivial (TateAlg σ A) :=
  ofPoly_injective.nontrivial

instance [NoZeroDivisors A] : NoZeroDivisors (TateAlg σ A) :=
  series_injective.noZeroDivisors _ (map_zero series) (map_mul series)

instance [IsDomain A] : IsDomain (TateAlg σ A) :=
  NoZeroDivisors.to_isDomain _

end TateAlg
end OAI.AlgebraicGeometry.Langlands

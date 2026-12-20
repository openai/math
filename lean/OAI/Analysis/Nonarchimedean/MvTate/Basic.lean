module

public import OAI.Analysis.Nonarchimedean.Basic
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.RingTheory.MvPowerSeries.Restricted
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.Data.Finsupp.Lex

/-!
# The Tate algebra of a closed polydisc

The algebra `MvTate R r` consists of multivariate power series whose weighted
coefficient norms tend to zero. Its norm is the Gauss norm at the radii `r`.
Polynomials are dense. Completeness and multiplicativity of the norm each pass
from `R` to the Tate algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- Series with term sizes tending to zero. -/
structure MvTate (R : Type*) [NormedCommRing R] [IsUltrametricDist R]
    {σ : Type*} (r : σ → Radius) where
  toSeries : MvPowerSeries σ R
  isRestricted : toSeries.IsRestricted (fun i => (r i : ℝ))

namespace MvTate

open Filter
open scoped Topology

variable {σ R : Type*} {r : σ → Radius} [NormedCommRing R] [IsUltrametricDist R]

theorem toSeries_injective : Function.Injective
    (toSeries : MvTate R r → MvPowerSeries σ R) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : Zero (MvTate R r) :=
  ⟨⟨0, MvPowerSeries.isRestricted_zero _⟩⟩

instance : Add (MvTate R r) := ⟨fun x y =>
  ⟨_, MvPowerSeries.isRestricted.add _ x.isRestricted y.isRestricted⟩⟩

instance : Neg (MvTate R r) := ⟨fun x =>
  ⟨_, MvPowerSeries.isRestricted.neg _ x.isRestricted⟩⟩

instance : Sub (MvTate R r) := ⟨fun x y =>
  ⟨_, (MvPowerSeries.IsRestricted.subring _).sub_mem x.isRestricted y.isRestricted⟩⟩

instance : One (MvTate R r) :=
  ⟨⟨1, MvPowerSeries.isRestricted_one _⟩⟩

instance : NatCast (MvTate R r) :=
  ⟨fun n => ⟨_, MvPowerSeries.isRestricted_C _ (n : R)⟩⟩

instance : IntCast (MvTate R r) :=
  ⟨fun n => ⟨_, MvPowerSeries.isRestricted_C _ (n : R)⟩⟩

instance : Mul (MvTate R r) := ⟨fun x y =>
  ⟨_, MvPowerSeries.isRestricted.mul _ x.isRestricted y.isRestricted⟩⟩

instance : Pow (MvTate R r) ℕ := ⟨fun x n =>
  ⟨_, (MvPowerSeries.IsRestricted.subring _).pow_mem x.isRestricted n⟩⟩

variable {A : Type*} [CommSemiring A] [Algebra A R]

instance (priority := low) : SMul A (MvTate R r) := ⟨fun a x => ⟨a • x.toSeries, by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  exact MvPowerSeries.isRestricted.mul _ (MvPowerSeries.isRestricted_C ..) x.isRestricted⟩⟩

instance : CommRing (MvTate R r) := fast_instance%
  Function.Injective.commRing toSeries toSeries_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => map_natCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
    (fun _ => map_intCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)

/-- Forget the norm condition on a series. -/
def toSeriesHom : MvTate R r →+* MvPowerSeries σ R where
  toFun := toSeries
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem toSeriesHom_apply (f : MvTate R r) : toSeriesHom f = f.toSeries := rfl

/-- The ring homomorphism taking a coefficient to the corresponding constant series. -/
def constantHom : R →+* MvTate R r where
  toFun a := ⟨_, MvPowerSeries.isRestricted_C _ a⟩
  map_one' := toSeries_injective (map_one (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_mul' _ _ := toSeries_injective (map_mul (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)
  map_zero' := toSeries_injective (map_zero (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_add' _ _ := toSeries_injective (map_add (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)

instance : Algebra A (MvTate R r) where
  algebraMap := constantHom.comp (algebraMap A R)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := toSeries_injective (show
       a • x.toSeries = MvPowerSeries.C (algebraMap A R a) * x.toSeries by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply])

theorem algebraMap_apply (a : A) :
    algebraMap A (MvTate R r) a = constantHom (algebraMap A R a) := rfl

theorem constantHom_eq_algebraMap :
    (constantHom : R →+* MvTate R r) = algebraMap R (MvTate R r) := rfl

instance {D : Type*} [CommSemiring D] [Algebra D R] [SMul A D] [IsScalarTower A D R] :
    IsScalarTower A D (MvTate R r) :=
  ⟨fun a d x => toSeries_injective (smul_assoc a d x.toSeries)⟩

instance : Inhabited (MvTate R r) := ⟨0⟩

@[simp] theorem toSeries_zero : (0 : MvTate R r).toSeries = 0 := rfl
@[simp] theorem toSeries_one : (1 : MvTate R r).toSeries = 1 := rfl
@[simp] theorem toSeries_add (x y : MvTate R r) : (x + y).toSeries = x.toSeries + y.toSeries := rfl
@[simp] theorem toSeries_neg (x : MvTate R r) : (-x).toSeries = -x.toSeries := rfl
@[simp] theorem toSeries_sub (x y : MvTate R r) : (x - y).toSeries = x.toSeries - y.toSeries := rfl
@[simp] theorem toSeries_mul (x y : MvTate R r) : (x * y).toSeries = x.toSeries * y.toSeries := rfl
@[simp] theorem toSeries_pow (x : MvTate R r) (n : ℕ) : (x ^ n).toSeries = x.toSeries ^ n := rfl

@[simp] theorem toSeries_smul (a : A) (x : MvTate R r) :
    (a • x).toSeries = a • x.toSeries := rfl

@[simp] theorem toSeries_constantHom (a : R) :
    (constantHom a : MvTate R r).toSeries = MvPowerSeries.C a := rfl

@[simp] theorem toSeries_algebraMap (a : A) :
    (algebraMap A (MvTate R r) a).toSeries = MvPowerSeries.C (algebraMap A R a) := rfl

instance : Norm (MvTate R r) :=
  ⟨fun f => MvPowerSeries.gaussNorm norm (fun i => r i) f.toSeries⟩

theorem norm_eq_gaussNorm (f : MvTate R r) :
    ‖f‖ = MvPowerSeries.gaussNorm norm (fun i => r i) f.toSeries := rfl

theorem hasGaussNorm (f : MvTate R r) :
    MvPowerSeries.HasGaussNorm norm (fun i => r i) f.toSeries :=
  Tendsto.bddAbove_range_of_cofinite f.isRestricted

theorem isNonarchimedean_norm (f g : MvTate R r) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  MvPowerSeries.gaussNorm_add_le_max _ _ _ _ (fun i => (r i).2.le)
    norm_nonneg IsUltrametricDist.norm_add_le_max f.hasGaussNorm g.hasGaussNorm

theorem gaussNorm_nonneg (f : MvTate R r) : 0 ≤ ‖f‖ :=
  MvPowerSeries.gaussNorm_nonneg _ _ _ norm_nonneg

/-- The norm on series, bundled as a ring norm. -/
def ringNorm : RingNorm (MvTate R r) where
  toFun := norm
  map_zero' := MvPowerSeries.gaussNorm_zero _ _ norm_zero
  add_le' f g := (isNonarchimedean_norm f g).trans (max_le (le_add_of_nonneg_right (gaussNorm_nonneg g))
    (le_add_of_nonneg_left (gaussNorm_nonneg f)))
  neg' _ := MvPowerSeries.gaussNorm_neg _ _ norm_neg _
  mul_le' f g := MvPowerSeries.gaussNorm_mul_le _ _ _ _ (fun i => (r i).2.le)
    norm_nonneg norm_mul_le IsUltrametricDist.isNonarchimedean_norm norm_zero
    f.hasGaussNorm g.hasGaussNorm
  eq_zero_of_map_eq_zero' f h := toSeries_injective
    ((MvPowerSeries.gaussNorm_eq_zero_iff _ _ _ norm_zero norm_nonneg
      (fun _ => norm_eq_zero.mp) (fun i => (r i).2) f.hasGaussNorm).mp h)

instance : NormedCommRing (MvTate R r) := fast_instance%
  { (inferInstance : CommRing (MvTate R r)) with
    __ := ringNorm.toNormedRing }

instance : IsUltrametricDist (MvTate R r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_norm

/-- Radius factor in term norm. -/
def weight (r : σ → Radius) (d : σ →₀ ℕ) : ℝ :=
  d.prod (fun i n => (r i : ℝ)^n)

theorem weight_pos (r : σ → Radius) (d : σ →₀ ℕ) : 0 < weight r d :=
  Finset.prod_pos fun i _ => pow_pos (r i).2 _

@[simp] theorem weight_single (i : σ) (n : ℕ) :
    weight r (Finsupp.single i n) = (r i : ℝ)^n := by simp [weight]

@[simp] theorem weight_zero : weight r 0 = 1 := by simp [weight]

theorem weight_add (d e : σ →₀ ℕ) :
    weight r (d + e) = weight r d * weight r e := by
  classical
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])

@[simp] theorem weight_one (d : σ →₀ ℕ) :
    weight 1 d = 1 := by simp [weight]

theorem norm_coeff_toSeries_mul_weight_le (f : MvTate R r) (d : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff d f.toSeries‖ * weight r d ≤ ‖f‖ :=
  MvPowerSeries.le_gaussNorm _ _ _ f.hasGaussNorm d

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (d : σ →₀ ℕ) : MvTate R r →L[R] R :=
  LinearMap.mkContinuous
    { toFun := fun f => MvPowerSeries.coeff d f.toSeries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (weight r d)⁻¹ fun f =>
      (le_inv_mul_iff₀ (weight_pos _ _)).mpr ((mul_comm ..).trans_le (norm_coeff_toSeries_mul_weight_le f d))

theorem coeff_def (f : MvTate R r) (d : σ →₀ ℕ) :
    coeff d f = MvPowerSeries.coeff d f.toSeries := rfl

@[ext] theorem ext {f g : MvTate R r} (h : ∀ d, coeff d f = coeff d g) : f = g :=
  toSeries_injective (MvPowerSeries.ext h)

theorem tendsto_norm_coeff_mul_weight (f : MvTate R r) :
    Tendsto (fun d => ‖coeff d f‖ * weight r d) cofinite (𝓝 0) :=
  f.isRestricted

theorem norm_coeff_le (f : MvTate R r) (d : σ →₀ ℕ) :
    ‖coeff d f‖ * weight r d ≤ ‖f‖ :=
  f.norm_coeff_toSeries_mul_weight_le d

theorem norm_eq (f : MvTate R r) :
    ‖f‖ = ⨆ d, ‖coeff d f‖ * weight r d := rfl

theorem norm_le_iff {f : MvTate R r} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖coeff d f‖ * weight r d ≤ c :=
  ciSup_le_iff f.hasGaussNorm

theorem exists_norm_coeff_mul_weight_eq (f : MvTate R r) : ∃ d, ‖coeff d f‖ * weight r d = ‖f‖ := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  obtain ⟨c, hc, h⟩ := exists_between (norm_pos_iff.mpr hf)
  let F d := ‖coeff d f‖ * weight r d
  have hfin : {d | c ≤ F d}.Finite := by
    simpa [Filter.eventually_cofinite, F] using
      f.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds hc)
  obtain ⟨d₀, hd₀⟩ := not_forall.mp (mt norm_le_iff.mpr h.not_ge)
  obtain ⟨d, hd, hm⟩ := Set.exists_max_image _ F hfin ⟨d₀, le_of_not_ge hd₀⟩
  exact ⟨d, le_antisymm (norm_coeff_le f d) (norm_le_iff.mpr fun j =>
    (le_total c (F j)).elim (hm j) fun h => h.trans hd)⟩

theorem norm_lt_iff {f : MvTate R r} {c : ℝ} :
    ‖f‖ < c ↔ ∀ d, ‖coeff d f‖ * weight r d < c := by
  constructor
  · exact fun h d => lt_of_le_of_lt (norm_coeff_le f d) h
  · obtain ⟨d, hd⟩ := f.exists_norm_coeff_mul_weight_eq
    exact fun h => hd ▸ h d

@[simp] theorem coeff_smul (a : A) (f : MvTate R r) (d : σ →₀ ℕ) :
    coeff d (a • f) = a • coeff d f := rfl

instance {D : Type*} [SeminormedCommRing D] [Algebra D R] [IsBoundedSMul D R] :
    IsBoundedSMul D (MvTate R r) :=
  IsBoundedSMul.of_norm_smul_le fun a f => norm_le_iff.mpr fun d =>
    calc
      _ = ‖a • coeff d f‖ * weight r d := rfl
      _ ≤ (‖a‖ * ‖coeff d f‖) * weight r d :=
        mul_le_mul_of_nonneg_right (norm_smul_le ..) (weight_pos _ _).le
      _ ≤ ‖a‖ * ‖f‖ := (mul_assoc ..).trans_le
        (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (norm_nonneg _))

instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (MvTate R r) :=
  .mk (fun _ _ => norm_smul_le ..)

instance [Nontrivial R] : Nontrivial (MvTate R r) :=
  toSeriesHom.domain_nontrivial

theorem constantHom_injective : Function.Injective (constantHom : R →+* MvTate R r) :=
  fun _ _ h => MvPowerSeries.C_injective (σ := σ) (congrArg toSeries h)

instance (p : ℕ) [CharP R p] : CharP (MvTate R r) p := by
  constructor
  intro n
  rw [← map_natCast (constantHom : R →+* MvTate R r) n,
    map_eq_zero_iff _ constantHom_injective, CharP.cast_eq_zero_iff R p]

/-- Series with given coefficients. -/
def ofCoeff (a : (σ →₀ ℕ) → R)
    (ha : Tendsto (fun d => ‖a d‖ * weight r d) cofinite (𝓝 0)) :
    MvTate R r :=
  ⟨a, ha⟩

@[simp] theorem coeff_ofCoeff (a : (σ →₀ ℕ) → R) (ha) (d : σ →₀ ℕ) :
    coeff d (ofCoeff (r := r) a ha) = a d := rfl

theorem coeff_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : MvTate R r) :
    coeff d (f * g) = ∑ p ∈ Finset.antidiagonal d, coeff p.1 f * coeff p.2 g :=
  MvPowerSeries.coeff_mul ..

theorem coeff_constantHom [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (constantHom a : MvTate R r) = if d = 0 then a else 0 :=
  MvPowerSeries.coeff_C ..

/-- Monomial as a linear map. -/
def monomial (d : σ →₀ ℕ) : R →ₗ[R] MvTate R r where
  toFun a := ⟨_, MvPowerSeries.isRestricted_monomial _ d a⟩
  map_add' a b := toSeries_injective (map_add (MvPowerSeries.monomial d) a b)
  map_smul' a b := toSeries_injective (map_smul (MvPowerSeries.monomial d) a b)

@[simp] theorem toSeries_monomial (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvTate R r).toSeries = MvPowerSeries.monomial d a := rfl

theorem coeff_monomial [DecidableEq σ] (d e : σ →₀ ℕ) (a : R) :
    coeff d (monomial e a : MvTate R r) = if d = e then a else 0 :=
  MvPowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (d : σ →₀ ℕ) (a : R) :
    ‖(monomial d a : MvTate R r)‖ = ‖a‖ * weight r d := by
  classical
  let f : MvTate R r := monomial d a
  apply le_antisymm
  · rw [norm_le_iff]
    intro e
    rw [coeff_monomial]
    split
    · subst e; exact le_rfl
    · simpa using (mul_nonneg (norm_nonneg a) (weight_pos r d).le)
  · simpa [f, coeff_monomial] using norm_coeff_le f d

theorem monomial_zero (a : R) : (monomial 0 a : MvTate R r) = constantHom a := rfl

theorem norm_constantHom (a : R) : ‖(constantHom a : MvTate R r)‖ = ‖a‖ := by
  rw [← monomial_zero, norm_monomial, weight_zero, mul_one]

theorem norm_one_eq : ‖(1 : MvTate R r)‖ = ‖(1 : R)‖ :=
  norm_constantHom (r := r) 1

instance [NormOneClass R] : NormOneClass (MvTate R r) :=
  ⟨norm_one_eq.trans norm_one⟩

def X (i : σ) : MvTate R r :=
  monomial (Finsupp.single i 1) 1

@[simp] theorem toSeries_X (i : σ) :
    (X i : MvTate R r).toSeries = MvPowerSeries.X i := rfl

theorem coeff_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    coeff d (X i : MvTate R r) = if d = Finsupp.single i 1 then 1 else 0 :=
  coeff_monomial d _ _

theorem norm_X_eq (i : σ) :
    ‖(X i : MvTate R r)‖ = ‖(1 : R)‖ * (r i : ℝ) := by simp [X]

@[simp] theorem norm_X [NormOneClass R] (i : σ) :
    ‖(X i : MvTate R r)‖ = (r i : ℝ) := by simp [norm_X_eq]

instance [CompleteSpace R] : CompleteSpace (MvTate R r) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h (d) : ∃ a, Tendsto (fun n => coeff d (u n)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete
      ((coeff d : MvTate R r →L[R] R).uniformContinuous.comp_cauchySeq hu)
  choose a ha using h
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ d, ‖coeff d (u n) - a d‖ * weight r d ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn d => le_of_tendsto
      ((tendsto_const_nhds.sub (ha d)).norm.mul tendsto_const_nhds) ?_⟩
    exact (eventually_ge_atTop N).mono fun m hm =>
      (norm_coeff_le (u n - u m) d).trans (by rw [← dist_eq_norm_sub]; exact (hN n hn m hm).le)
  have ah : Tendsto (fun d => ‖a d‖ * weight r d) cofinite (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := near _ (half_pos hε)
    filter_upwards [(u N).tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds (half_pos hε))] with d hd
    change ‖coeff d (u N)‖ * weight r d < ε / 2 at hd
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_pos r d).le)]
    calc
      _ ≤ (‖coeff d (u N)‖ + ‖coeff d (u N) - a d‖) * weight r d :=
        mul_le_mul_of_nonneg_right
          (by simpa using norm_sub_le (coeff d (u N)) (coeff d (u N) - a d))
          (weight_pos r d).le
      _ < ε / 2 + ε / 2 := by rw [add_mul]; exact add_lt_add_of_lt_of_le hd (hN N le_rfl d)
      _ = ε := add_halves _
  refine ⟨ofCoeff a ah, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (norm_le_iff.mpr (hN n hn)) (half_lt_self hε)

theorem hasSum (f : MvTate R r) :
    HasSum (fun d => monomial d (coeff d f)) f := by
  classical
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hfin : {d | ¬ ‖coeff d f‖ * weight r d < ε}.Finite :=
    f.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs
  rw [dist_comm, dist_eq_norm_sub, norm_lt_iff]
  intro d
  by_cases hd : d ∈ s
  · simpa [map_sub, map_sum, coeff_monomial, hd] using hε
  · have : ‖coeff d f‖ * weight r d < ε :=
      by_contra fun h => hd (hs (hfin.mem_toFinset.mpr h))
    simpa [map_sub, map_sum, coeff_monomial, hd] using this

section Multiplicative

variable [NormMulClass R]

/-- Products of (lexicographically) maximum leading terms cannot cancel in a product. -/
theorem product_lead (f g : MvTate R r) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ d, ‖coeff d (f * g)‖ * weight r d = ‖f‖ * ‖g‖ ∧
      (d = 0 → ∀ i ≠ 0, ‖coeff i f‖ * weight r i < ‖f‖) := by
  let : LinearOrder σ := IsWellOrder.linearOrder WellOrderingRel
  let w (a : MvTate R r) d := ‖coeff d a‖ * weight r d
  have h (a : MvTate R r) (ha : a ≠ 0) :
      ∃ i, w a i = ‖a‖ ∧ ∀ u, w a u = ‖a‖ → toLex u ≤ toLex i := by
    have hfin : {d | ‖a‖ ≤ w a d}.Finite := by
      simpa [eventually_cofinite, w] using
        a.tendsto_norm_coeff_mul_weight.eventually (gt_mem_nhds (norm_pos_iff.mpr ha))
    exact Set.exists_max_image {d | w a d = ‖a‖} toLex
      (hfin.subset fun _ h => le_of_eq (Eq.symm h)) a.exists_norm_coeff_mul_weight_eq
  obtain ⟨i, hi, hi'⟩ := h f hf
  obtain ⟨j, hj, hj'⟩ := h g hg
  have pair (u v) (h : u + v = i + j) :
      ‖coeff u f * coeff v g‖ * weight r (i + j) = w f u * w g v := by
    rw [← h, weight_add, norm_mul, mul_mul_mul_comm]
  refine ⟨i + j, ?_, ?_⟩
  · rw [coeff_mul, IsNonarchimedean.apply_sum_eq_of_lt _
      IsUltrametricDist.isNonarchimedean_norm (by simp)
      (k := (i, j)) (Finset.mem_antidiagonal.mpr rfl)]
    · exact (pair i j rfl).trans (congrArg₂ _ hi hj)
    · rintro ⟨u, v⟩ huv hne
      have h : u + v = i + j := Finset.mem_antidiagonal.mp huv
      apply (mul_lt_mul_iff_left₀ (weight_pos r (i + j))).mp
      change ‖coeff u f * coeff v g‖ * _ < ‖coeff i f * coeff j g‖ * _
      rw [pair u v h, pair i j rfl, hi, hj]
      have huv' := mul_le_mul_of_nonneg_left (g.norm_coeff_le v)
        (show 0 ≤ w f u from mul_nonneg (norm_nonneg _) (weight_pos r u).le)
      rcases (show w f u ≤ ‖f‖ from f.norm_coeff_le u).lt_or_eq with hu|hu
      · exact lt_of_le_of_lt huv' (mul_lt_mul_of_pos_right hu (norm_pos_iff.mpr hg))
      rw [hu]
      apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr hf)
      apply lt_of_le_of_ne (g.norm_coeff_le v)
      intro hv
      have h' : toLex u + toLex v = toLex i + toLex j := congrArg toLex h
      rcases (hi' _ hu).lt_or_eq with hu' | hu'
      · exact (add_lt_add_of_lt_of_le hu' (hj' _ hv)).ne h'
      have hui := toLex.injective hu'
      subst u
      exact hne (Prod.ext rfl (add_left_cancel h))
  · intro he u hu
    obtain ⟨rfl, _⟩ := add_eq_zero_iff_of_nonneg (show 0 ≤ i from fun _ => Nat.zero_le _)
      (show 0 ≤ j from fun _ => Nat.zero_le _) |>.mp he
    exact lt_of_le_of_ne (f.norm_coeff_le u) fun h =>
      hu (toLex.injective (le_antisymm (hi' _ h)
        (Finsupp.toLex_monotone (fun _ => Nat.zero_le _))))

instance : NormMulClass (MvTate R r) where
  norm_mul f g := by
    apply le_antisymm (norm_mul_le ..)
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨d, hd, _⟩ := product_lead f g hf hg
    rw [← hd]
    exact norm_coeff_le ..

variable [Nontrivial R]

theorem coeff_lt_of_isUnit {f : MvTate R r} (hf : IsUnit f)
    {i : σ →₀ ℕ} (hi : i ≠ 0) :
    ‖coeff i f‖ * weight r i < ‖f‖ := by
  classical
  rcases hf with ⟨u, rfl⟩
  obtain ⟨d, hd, hm⟩ := product_lead (u : MvTate R r) ↑u⁻¹ u.ne_zero u⁻¹.ne_zero
  rw [← norm_mul, Units.mul_inv] at hd
  have : d = 0 := by
    by_contra h
    have hz : coeff d (1 : MvTate R r) = 0 := by
      rw [← map_one (constantHom : R →+* MvTate R r), coeff_constantHom, ite_eq_right h]
    rw [hz, norm_zero, zero_mul] at hd
    exact (norm_ne_zero_iff.mpr one_ne_zero) hd.symm
  exact hm this i hi

end Multiplicative

/-- Canonical embedding. We do not add an instance, avoiding
algebra diamonds when coefficients themselves are algebras. -/
def ofMvPolynomial (r : σ → Radius) :
    MvPolynomial σ R →ₐ[R] MvTate R r where
  toFun p := ⟨p, by
    apply tendsto_nhds_of_eventually_eq
    simp only [eventually_cofinite]
    refine p.support.finite_toSet.subset ?_
    intro d hd
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro he
    apply hd
    simp [he]⟩
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' f g := toSeries_injective (MvPolynomial.coe_mul f g)
  map_one' := toSeries_injective MvPolynomial.coe_one
  commutes' a := toSeries_injective (MvPolynomial.coe_C a)

@[simp] theorem toSeries_ofMvPolynomial (p : MvPolynomial σ R) :
    (ofMvPolynomial r p).toSeries = p := rfl

@[simp] theorem coeff_ofMvPolynomial (p : MvPolynomial σ R) (d) :
    coeff d (ofMvPolynomial r p) = p.coeff d := rfl

theorem ofMvPolynomial_C_eq_constantHom (a : R) :
    ofMvPolynomial r (MvPolynomial.C a) = constantHom a :=
  toSeries_injective (MvPolynomial.coe_C a)

@[simp] theorem ofMvPolynomial_X (i : σ) :
    ofMvPolynomial (R := R) r (MvPolynomial.X i) = X i :=
  toSeries_injective (MvPolynomial.coe_X i)

@[simp] theorem ofMvPolynomial_monomial (d : σ →₀ ℕ) (a : R) :
    ofMvPolynomial r (MvPolynomial.monomial d a) = monomial d a :=
  toSeries_injective (MvPolynomial.coe_monomial d a)

theorem ofMvPolynomial_injective :
    Function.Injective (ofMvPolynomial (R := R) r) :=
  fun _ _ h => MvPolynomial.coe_injective σ R (congrArg toSeries h)

theorem denseRange_ofMvPolynomial : DenseRange (ofMvPolynomial (R := R) r) := by
  intro f
  refine mem_closure_of_tendsto f.hasSum (Eventually.of_forall fun s => ?_)
  exact ⟨∑ d ∈ s, MvPolynomial.monomial d (coeff d f), by simp⟩

theorem norm_ofMvPolynomial_le_iff {p : MvPolynomial σ R} {c : ℝ} :
    ‖ofMvPolynomial r p‖ ≤ c ↔ ∀ d, ‖p.coeff d‖ * weight r d ≤ c := norm_le_iff

end MvTate

end OAI.Analysis.Nonarchimedean

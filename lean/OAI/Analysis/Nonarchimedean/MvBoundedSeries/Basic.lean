module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Multivariate power series with bounded coefficients

The supremum of the coefficient norms makes these series a normed algebra
over the coefficient ring. Completeness follows by taking coefficientwise
limits of Cauchy sequences.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean

/-- A formal power series with uniformly bounded coefficient norms. -/
structure MvBoundedSeries (σ R : Type*) [NormedCommRing R] [IsUltrametricDist R] where
  toSeries : MvPowerSeries σ R
  bound : ∃ c, ∀ d, ‖MvPowerSeries.coeff d toSeries‖ ≤ c

namespace MvBoundedSeries

open Filter
open scoped Topology

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R]

theorem toSeries_injective : Function.Injective
    (toSeries : MvBoundedSeries σ R → MvPowerSeries σ R) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : Norm (MvBoundedSeries σ R) :=
  ⟨fun f => ⨆ d, ‖MvPowerSeries.coeff d f.toSeries‖⟩

theorem bddAbove_norm_coeff (f : MvBoundedSeries σ R) :
    BddAbove (Set.range fun d => ‖MvPowerSeries.coeff d f.toSeries‖) := by
  obtain ⟨c, hc⟩ := f.bound
  exact ⟨c, by rintro _ ⟨i, rfl⟩; exact hc i⟩

theorem norm_coeff_toSeries_le (f : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d f.toSeries‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_norm_coeff d

theorem supNorm_nonneg (f : MvBoundedSeries σ R) : 0 ≤ ‖f‖ :=
  (norm_nonneg _).trans (f.norm_coeff_toSeries_le 0)

theorem norm_le_iff_coeff_toSeries {f : MvBoundedSeries σ R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖MvPowerSeries.coeff d f.toSeries‖ ≤ c :=
  ciSup_le_iff f.bddAbove_norm_coeff

/-- The coefficient norms of a formal series have a common upper bound. -/
def HasBoundedCoefficients (f : MvPowerSeries σ R) : Prop :=
  ∃ c, ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ c

omit [IsUltrametricDist R] in
theorem HasBoundedCoefficients.monomial (d : σ →₀ ℕ) (a : R) :
    HasBoundedCoefficients (MvPowerSeries.monomial d a) := by
  classical
  refine ⟨‖a‖, fun i => ?_⟩
  rw [MvPowerSeries.coeff_monomial]
  split
  · exact le_rfl
  · simp

omit [IsUltrametricDist R] in
theorem HasBoundedCoefficients.C (a : R) :
    HasBoundedCoefficients (MvPowerSeries.C (σ := σ) a) :=
  HasBoundedCoefficients.monomial ..

theorem add_bound (f g : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (f.toSeries + g.toSeries)‖ ≤ max ‖f‖ ‖g‖ :=
  (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (f.norm_coeff_toSeries_le d) (g.norm_coeff_toSeries_le d))

theorem neg_bound (f : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (-f.toSeries)‖ ≤ ‖f‖ :=
  (norm_neg _).trans_le (f.norm_coeff_toSeries_le d)

theorem mul_bound (f g : MvBoundedSeries σ R) (d) :
    ‖MvPowerSeries.coeff d (f.toSeries * g.toSeries)‖ ≤ ‖f‖ * ‖g‖ := by
  classical
  rw [MvPowerSeries.coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg)
  exact fun _ _ => (norm_mul_le ..).trans
    (mul_le_mul (f.norm_coeff_toSeries_le _) (g.norm_coeff_toSeries_le _) (norm_nonneg _) f.supNorm_nonneg)

/-- The subring of multivariate formal series with bounded coefficients. -/
def subring : Subring (MvPowerSeries σ R) where
  carrier := { f | HasBoundedCoefficients f }
  zero_mem' := ⟨0, by simp⟩
  add_mem' hf hg := ⟨_, add_bound ⟨_, hf⟩ ⟨_, hg⟩⟩
  neg_mem' hf := ⟨_, neg_bound ⟨_, hf⟩⟩
  one_mem' := HasBoundedCoefficients.C ..
  mul_mem' hf hg := ⟨_, mul_bound ⟨_, hf⟩ ⟨_, hg⟩⟩

theorem mem_subring (f : MvBoundedSeries σ R) : f.toSeries ∈ subring := f.bound

instance : Zero (MvBoundedSeries σ R) :=
  ⟨⟨_, subring.zero_mem⟩⟩

instance : One (MvBoundedSeries σ R) :=
  ⟨⟨_, subring.one_mem⟩⟩

instance : Add (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.add_mem x.mem_subring y.mem_subring⟩⟩

instance : Mul (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.mul_mem x.mem_subring y.mem_subring⟩⟩

instance : Neg (MvBoundedSeries σ R) :=
  ⟨fun x => ⟨_, subring.neg_mem x.mem_subring⟩⟩

instance : Sub (MvBoundedSeries σ R) :=
  ⟨fun x y => ⟨_, subring.sub_mem x.mem_subring y.mem_subring⟩⟩

instance : Pow (MvBoundedSeries σ R) ℕ := ⟨fun x n =>
  ⟨_, subring.pow_mem x.mem_subring n⟩⟩

instance : NatCast (MvBoundedSeries σ R) :=
  ⟨fun n => ⟨_, HasBoundedCoefficients.C (n : R)⟩⟩

instance : IntCast (MvBoundedSeries σ R) :=
  ⟨fun n => ⟨_, HasBoundedCoefficients.C (n : R)⟩⟩

variable {A : Type*} [CommSemiring A] [Algebra A R]

instance (priority := low) : SMul A (MvBoundedSeries σ R) := ⟨fun a x => ⟨a • x.toSeries, by
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply]
  exact subring.mul_mem (HasBoundedCoefficients.C ..) x.mem_subring⟩⟩

instance : CommRing (MvBoundedSeries σ R) := fast_instance%
  Function.Injective.commRing toSeries toSeries_injective
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => map_natCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)
    (fun _ => map_intCast (MvPowerSeries.C : R →+* MvPowerSeries σ R) _)

/-- Forget the norm condition on a series. -/
def toSeriesHom : MvBoundedSeries σ R →+* MvPowerSeries σ R where
  toFun := toSeries
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem toSeriesHom_apply (f : MvBoundedSeries σ R) : toSeriesHom f = f.toSeries := rfl

/-- The ring homomorphism taking a coefficient to the corresponding constant series. -/
def constantHom : R →+* MvBoundedSeries σ R where
  toFun a := ⟨_, HasBoundedCoefficients.C a⟩
  map_one' := toSeries_injective (map_one (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_mul' _ _ := toSeries_injective (map_mul (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)
  map_zero' := toSeries_injective (map_zero (MvPowerSeries.C : R →+* MvPowerSeries σ R))
  map_add' _ _ := toSeries_injective (map_add (MvPowerSeries.C : R →+* MvPowerSeries σ R) _ _)

instance : Algebra A (MvBoundedSeries σ R) where
  algebraMap := constantHom.comp (algebraMap A R)
  commutes' _ _ := mul_comm _ _
  smul_def' a x := toSeries_injective (show
       a • x.toSeries = MvPowerSeries.C (algebraMap A R a) * x.toSeries by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply])

theorem algebraMap_apply (a : A) :
    algebraMap A (MvBoundedSeries σ R) a = constantHom (algebraMap A R a) := rfl

theorem constantHom_eq_algebraMap :
    (constantHom : R →+* MvBoundedSeries σ R) = algebraMap R (MvBoundedSeries σ R) := rfl

instance {D : Type*} [CommSemiring D] [Algebra D R] [SMul A D] [IsScalarTower A D R] :
    IsScalarTower A D (MvBoundedSeries σ R) :=
  ⟨fun a d x => toSeries_injective (smul_assoc a d x.toSeries)⟩

instance : Inhabited (MvBoundedSeries σ R) := ⟨0⟩

@[simp] theorem toSeries_zero : (0 : MvBoundedSeries σ R).toSeries = 0 := rfl
@[simp] theorem toSeries_one : (1 : MvBoundedSeries σ R).toSeries = 1 := rfl
@[simp] theorem toSeries_add (x y : MvBoundedSeries σ R) :
    (x + y).toSeries = x.toSeries + y.toSeries := rfl
@[simp] theorem toSeries_neg (x : MvBoundedSeries σ R) : (-x).toSeries = -x.toSeries := rfl
@[simp] theorem toSeries_sub (x y : MvBoundedSeries σ R) :
    (x - y).toSeries = x.toSeries - y.toSeries := rfl
@[simp] theorem toSeries_mul (x y : MvBoundedSeries σ R) :
    (x * y).toSeries = x.toSeries * y.toSeries := rfl
@[simp] theorem toSeries_pow (x : MvBoundedSeries σ R) (n : ℕ) :
    (x ^ n).toSeries = x.toSeries ^ n := rfl

@[simp] theorem toSeries_smul (a : A) (x : MvBoundedSeries σ R) :
    (a • x).toSeries = a • x.toSeries := rfl

@[simp] theorem toSeries_constantHom (a : R) :
    (constantHom a : MvBoundedSeries σ R).toSeries = MvPowerSeries.C a := rfl

@[simp] theorem toSeries_algebraMap (a : A) :
    (algebraMap A (MvBoundedSeries σ R) a).toSeries = MvPowerSeries.C (algebraMap A R a) := rfl

theorem neg_le (f : MvBoundedSeries σ R) : ‖-f‖ ≤ ‖f‖ :=
  norm_le_iff_coeff_toSeries.mpr (neg_bound f)

theorem isNonarchimedean_norm (f g : MvBoundedSeries σ R) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  norm_le_iff_coeff_toSeries.mpr (add_bound f g)

/-- The norm on series, bundled as a ring norm. -/
def ringNorm : RingNorm (MvBoundedSeries σ R) where
  toFun := norm
  map_zero' := le_antisymm (norm_le_iff_coeff_toSeries.mpr (by simp)) (supNorm_nonneg _)
  add_le' f g := (isNonarchimedean_norm f g).trans (max_le (le_add_of_nonneg_right (supNorm_nonneg g))
    (le_add_of_nonneg_left (supNorm_nonneg f)))
  neg' f := le_antisymm (neg_le f) (by simpa only [neg_neg] using neg_le (-f))
  mul_le' f g := norm_le_iff_coeff_toSeries.mpr (mul_bound f g)
  eq_zero_of_map_eq_zero' f h := toSeries_injective (MvPowerSeries.ext fun d =>
    norm_le_zero_iff.mp ((f.norm_coeff_toSeries_le d).trans h.le))

instance : NormedCommRing (MvBoundedSeries σ R) := fast_instance%
  { (inferInstance : CommRing (MvBoundedSeries σ R)) with
    __ := ringNorm.toNormedRing }

instance : IsUltrametricDist (MvBoundedSeries σ R) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm isNonarchimedean_norm

/-- Evaluate a coefficient as a continuous linear function of the series. -/
def coeff (d : σ →₀ ℕ) : MvBoundedSeries σ R →L[R] R :=
  LinearMap.mkContinuous
    { toFun := fun f => MvPowerSeries.coeff d f.toSeries
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f =>
      (f.norm_coeff_toSeries_le d).trans (one_mul _).ge

theorem coeff_def (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    coeff d f = MvPowerSeries.coeff d f.toSeries := rfl

@[ext] theorem ext {f g : MvBoundedSeries σ R} (h : ∀ d, coeff d f = coeff d g) : f = g :=
  toSeries_injective (MvPowerSeries.ext h)

theorem norm_coeff_le (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    ‖coeff d f‖ ≤ ‖f‖ :=
  f.norm_coeff_toSeries_le d

theorem norm_eq (f : MvBoundedSeries σ R) :
    ‖f‖ = ⨆ d, ‖coeff d f‖ := rfl

theorem norm_le_iff {f : MvBoundedSeries σ R} {c : ℝ} :
    ‖f‖ ≤ c ↔ ∀ d, ‖coeff d f‖ ≤ c :=
  norm_le_iff_coeff_toSeries

@[simp] theorem coeff_smul (a : A) (f : MvBoundedSeries σ R) (d : σ →₀ ℕ) :
    coeff d (a • f) = a • coeff d f := rfl

instance {D : Type*} [SeminormedCommRing D] [Algebra D R] [IsBoundedSMul D R] :
    IsBoundedSMul D (MvBoundedSeries σ R) :=
  IsBoundedSMul.of_norm_smul_le fun a f => norm_le_iff.mpr fun d =>
    (norm_smul_le a (coeff d f)).trans
      (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (norm_nonneg _))

instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (MvBoundedSeries σ R) :=
  .mk (fun _ _ => norm_smul_le ..)

instance [Nontrivial R] : Nontrivial (MvBoundedSeries σ R) :=
  toSeriesHom.domain_nontrivial

theorem constantHom_injective : Function.Injective (constantHom : R →+* MvBoundedSeries σ R) :=
  fun _ _ h => MvPowerSeries.C_injective (σ := σ) (congrArg toSeries h)

instance (p : ℕ) [CharP R p] : CharP (MvBoundedSeries σ R) p := by
  constructor
  intro n
  rw [← map_natCast (constantHom : R →+* MvBoundedSeries σ R) n,
    map_eq_zero_iff _ constantHom_injective, CharP.cast_eq_zero_iff R p]

/-- Series with given coefficients. -/
def ofCoeff (a : (σ →₀ ℕ) → R)
    (ha : ∃ c, ∀ d, ‖a d‖ ≤ c) :
    MvBoundedSeries σ R :=
  ⟨a, ha⟩

@[simp] theorem coeff_ofCoeff (a : (σ →₀ ℕ) → R) (ha) (d : σ →₀ ℕ) :
    coeff d (ofCoeff (σ := σ) a ha) = a d := rfl

theorem coeff_mul [DecidableEq σ] (d : σ →₀ ℕ) (f g : MvBoundedSeries σ R) :
    coeff d (f * g) = ∑ p ∈ Finset.antidiagonal d, coeff p.1 f * coeff p.2 g :=
  MvPowerSeries.coeff_mul ..

theorem coeff_constantHom [DecidableEq σ] (d : σ →₀ ℕ) (a : R) :
    coeff d (constantHom a : MvBoundedSeries σ R) = if d = 0 then a else 0 :=
  MvPowerSeries.coeff_C ..

/-- Monomial as a linear map. -/
def monomial (d : σ →₀ ℕ) : R →ₗ[R] MvBoundedSeries σ R where
  toFun a := ⟨_, HasBoundedCoefficients.monomial d a⟩
  map_add' a b := toSeries_injective (map_add (MvPowerSeries.monomial d) a b)
  map_smul' a b := toSeries_injective (map_smul (MvPowerSeries.monomial d) a b)

@[simp] theorem toSeries_monomial (d : σ →₀ ℕ) (a : R) :
    (monomial d a : MvBoundedSeries σ R).toSeries = MvPowerSeries.monomial d a := rfl

theorem coeff_monomial [DecidableEq σ] (d e : σ →₀ ℕ) (a : R) :
    coeff d (monomial e a : MvBoundedSeries σ R) = if d = e then a else 0 :=
  MvPowerSeries.coeff_monomial ..

@[simp] theorem norm_monomial (d : σ →₀ ℕ) (a : R) :
    ‖(monomial d a : MvBoundedSeries σ R)‖ = ‖a‖ := by
  classical
  let f : MvBoundedSeries σ R := monomial d a
  apply le_antisymm
  · rw [norm_le_iff]
    intro e
    rw [coeff_monomial]
    split
    · subst e; exact le_rfl
    · simp
  · simpa [f, coeff_monomial] using norm_coeff_le f d

theorem monomial_zero (a : R) : (monomial 0 a : MvBoundedSeries σ R) = constantHom a := rfl

theorem norm_constantHom (a : R) : ‖(constantHom a : MvBoundedSeries σ R)‖ = ‖a‖ := by
  rw [← monomial_zero, norm_monomial]

theorem norm_one_eq : ‖(1 : MvBoundedSeries σ R)‖ = ‖(1 : R)‖ :=
  norm_constantHom (σ := σ) 1

instance [NormOneClass R] : NormOneClass (MvBoundedSeries σ R) :=
  ⟨norm_one_eq.trans norm_one⟩

def X (i : σ) : MvBoundedSeries σ R :=
  monomial (Finsupp.single i 1) 1

@[simp] theorem toSeries_X (i : σ) :
    (X i : MvBoundedSeries σ R).toSeries = MvPowerSeries.X i := rfl

theorem coeff_X [DecidableEq σ] (d : σ →₀ ℕ) (i : σ) :
    coeff d (X i : MvBoundedSeries σ R) = if d = Finsupp.single i 1 then 1 else 0 :=
  coeff_monomial d _ _

theorem norm_X_eq (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ = ‖(1 : R)‖ := by simp [X]

@[simp] theorem norm_X [NormOneClass R] (i : σ) :
    ‖(X i : MvBoundedSeries σ R)‖ = 1 := by simp [norm_X_eq]

instance [CompleteSpace R] : CompleteSpace (MvBoundedSeries σ R) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have h (d) : ∃ a, Tendsto (fun n => coeff d (u n)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete
      ((coeff d : MvBoundedSeries σ R →L[R] R).uniformContinuous.comp_cauchySeq hu)
  choose a ha using h
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, ∀ d, ‖coeff d (u n) - a d‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn d => le_of_tendsto
      (tendsto_const_nhds.sub (ha d)).norm ?_⟩
    exact (eventually_ge_atTop N).mono fun m hm =>
      (norm_coeff_le (u n - u m) d).trans (by rw [← dist_eq_norm_sub]; exact (hN n hn m hm).le)
  have ah : ∃ c, ∀ d, ‖a d‖ ≤ c := by
    obtain ⟨N, hN⟩ := near 1 one_pos
    refine ⟨‖u N‖ + 1, fun d => ?_⟩
    rw [← sub_sub_cancel (coeff d (u N)) (a d)]
    exact (norm_sub_le ..).trans (add_le_add (norm_coeff_le ..) (hN N le_rfl d))
  refine ⟨ofCoeff a ah, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := near _ (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm_sub]
  exact lt_of_le_of_lt (norm_le_iff.mpr (hN n hn)) (half_lt_self hε)

end MvBoundedSeries

end OAI.Analysis.Nonarchimedean

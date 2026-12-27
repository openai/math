module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.RelTB
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The disk algebra and its Gauss norm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open scoped PowerSeries
open Common

variable {q : Nat.Primes}

namespace MakeDisk

/-- Abstract characterization of the disk algebra. -/
structure Package (q : Nat.Primes) where
  D : Type
  [ring : CommRing D]
  [algebra : Algebra (Cp q) D]
  series : D →ₐ[Cp q] (Cp q)⟦X⟧
  injective : Function.Injective series
  image (f : (Cp q)⟦X⟧) :
    (∃ x, series x = f) ↔ RelTB (Set.range fun i => PowerSeries.coeff i f)

open PowerSeries


private def model (q : Nat.Primes) : Subalgebra (Cp q) ((Cp q)⟦X⟧) where
  carrier := {f | RelTB (Set.range fun i => coeff i f)}
  add_mem' := by
    intro f g hf hg
    refine (RelTB.union hf hg).addClosure.subset ?_
    rintro _ ⟨i, rfl⟩
    show coeff i _ ∈ AddSubgroup.closure _
    rw [map_add]
    exact add_mem (AddSubgroup.subset_closure (.inl ⟨i,rfl⟩))
      (AddSubgroup.subset_closure (.inr ⟨i,rfl⟩))
  mul_mem' := by
    intro f g hf hg
    refine (RelTB.mul hf hg).addClosure.subset ?_
    rintro _ ⟨i,rfl⟩
    show coeff i _ ∈ AddSubgroup.closure _
    rw [coeff_mul]
    exact sum_mem (fun _ _ => AddSubgroup.subset_closure (Set.mul_mem_mul ⟨_,rfl⟩ ⟨_,rfl⟩))
  algebraMap_mem' a := by
    refine (RelTB.finite (Set.toFinite {a,0})).subset ?_
    rintro _ ⟨i,rfl⟩
    simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]; split <;> simp

/-- Choose a witness opaquely. -/
opaque pack (q : Nat.Primes) : Package q := {
  D := model q
  series := (model q).val
  injective := Subtype.val_injective
  image _ := ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨_,h⟩, rfl⟩⟩
}

end MakeDisk

open MakeDisk

/-- Bounded series with relatively-TB coefficients (over Cp). -/
def Disk (q : Nat.Primes) : Type := (pack q).D

namespace Disk

instance : CommRing (Disk q) := (pack q).ring
instance : Algebra (Cp q) (Disk q) := (pack q).algebra
instance : Algebra ℂ (Disk q) := archAlgebra q _
instance : IsScalarTower ℂ (Cp q) (Disk q) := archTower q _

/-- The power series expansion map. -/
def series : Disk q →ₐ[Cp q] (Cp q)⟦X⟧ := (pack q).series

lemma series_injective : Function.Injective (series (q := q)) := (pack q).injective

lemma range_series {f : (Cp q)⟦X⟧} :
    (∃ x, series x = f) ↔ RelTB (Set.range fun i => PowerSeries.coeff i f) :=
  (pack q).image f

/-- Coefficients. -/
def coeff (n : ℕ) : Disk q →ₗ[Cp q] Cp q :=
  (PowerSeries.coeff n).comp series.toLinearMap

@[simp] lemma coeff_series (x : Disk q) (n : ℕ) :
    PowerSeries.coeff n (series x) = coeff n x := rfl

@[ext]
lemma ext {x y : Disk q} (h : ∀ n, coeff n x = coeff n y) : x = y :=
  series_injective (PowerSeries.ext h)

lemma relTB (x : Disk q) : RelTB (Set.range fun n => coeff n x) :=
  range_series.mp ⟨x,rfl⟩

/-- Construct from a sequence of coefficients. -/
@[no_expose]
def mk (f : ℕ → Cp q) (hf : RelTB (Set.range f)) : Disk q :=
  ((range_series (f := PowerSeries.mk f)).mpr (by simpa using hf)).choose

lemma series_mk (f : ℕ → Cp q) (hf : RelTB (Set.range f)) :
    series (mk f hf) = PowerSeries.mk f :=
  ((range_series (f := PowerSeries.mk f)).mpr (by simpa using hf)).choose_spec

@[simp] lemma coeff_mk (f : ℕ → Cp q) (hf : RelTB (Set.range f)) (n : ℕ) :
    coeff n (mk f hf) = f n := by
  rw [← coeff_series, series_mk, PowerSeries.coeff_mk]

lemma series_algebraMap (a : Cp q) :
    series (algebraMap _ (Disk q) a) = PowerSeries.C a := by
  rw [series.commutes, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]

lemma coeff_algebraMap (a : Cp q) (n : ℕ) :
    coeff n (algebraMap _ (Disk q) a) = if n = 0 then a else 0 := by
  rw [← coeff_series, series_algebraMap, PowerSeries.coeff_C]

lemma coeff_one (n : ℕ) : coeff n (1 : Disk q) = if n = 0 then 1 else 0 := by
  rw [← map_one (algebraMap (Cp q) _), coeff_algebraMap]

lemma coeff_mul (x y : Disk q) (n : ℕ) :
    coeff n (x * y) = ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 x * coeff ij.2 y := by
  rw [← coeff_series, map_mul, PowerSeries.coeff_mul]; rfl

instance : Nontrivial (Disk q) := series.domain_nontrivial

instance : CharZero (Disk q) :=
  ⟨fun _ _ h => Nat.cast_injective (R := ℂ)
    ((algebraMap ℂ (Disk q)).injective (by rwa [map_natCast,map_natCast]))⟩

/-- The coordinate. -/
def X : Disk q := mk (fun i => if i = 1 then 1 else 0) <| by
  refine (RelTB.finite (Set.toFinite {1,0})).subset ?_
  rintro _ ⟨i,rfl⟩; by_cases h : i = 1 <;> simp [h]

lemma coeff_X (n : ℕ) : coeff n (X (q := q)) = if n = 1 then 1 else 0 :=
  coeff_mk _ _ _

@[simp] lemma series_X : series (X (q := q)) = PowerSeries.X :=
  PowerSeries.ext (fun i => by rw [coeff_series, coeff_X, PowerSeries.coeff_X])

/-! ### The norm -/

opaque sizePack (x : Disk q) : {r : ℝ // ∃ i, ‖coeff i x‖ = r ∧ ∀ j, ‖coeff j x‖ ≤ r} :=
  ⟨‖coeff x.relTB.max_exists.choose x‖, _, rfl, x.relTB.max_exists.choose_spec⟩

private def N (x : Disk q) := (sizePack x).val

private lemma bound (x : Disk q) (i : ℕ) : ‖coeff i x‖ ≤ x.N :=
  (sizePack x).property.choose_spec.2 i

private lemma Nnonneg (x : Disk q) : 0 ≤ x.N :=
  (norm_nonneg _).trans (bound x 0)

private lemma Nle {x : Disk q} {r : ℝ} (h : ∀ i, ‖coeff i x‖ ≤ r) : x.N ≤ r :=
  ((sizePack x).property.choose_spec.1).symm.trans_le (h _)

private lemma Nadd (x y : Disk q) : N (x+y) ≤ max x.N y.N :=
  Nle fun i => by
    rw [map_add]
    exact NA.add ((bound x i).trans (le_max_left _ _)) ((bound y i).trans (le_max_right _ _))

@[no_expose]
def ringNorm : RingNorm (Disk q) where
  toFun := N
  map_zero' := le_antisymm (Nle fun _ => by rw [map_zero,norm_zero]) (Nnonneg _)
  eq_zero_of_map_eq_zero' x h := by
    ext i
    rw [map_zero]
    exact norm_le_zero_iff.mp ((bound x i).trans_eq h)
  add_le' x y := (Nadd x y).trans
    (max_le (le_add_of_nonneg_right (Nnonneg y)) (le_add_of_nonneg_left (Nnonneg x)))
  neg' x := by
    apply le_antisymm
    · exact Nle fun i => by rw [map_neg,norm_neg]; exact bound x i
    · exact Nle fun i => by simpa using bound (-x) i
  mul_le' x y := by
    apply Nle
    intro i
    rw [coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (Nnonneg x) (Nnonneg y))
    intro ij _
    rw [norm_mul]
    exact mul_le_mul (bound x _) (bound y _) (norm_nonneg _) (Nnonneg x)

instance : NormedCommRing (Disk q) := { ringNorm.toNormedRing with mul_comm := mul_comm }

instance : IsUltrametricDist (Disk q) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm Nadd

lemma norm_coeff_le (x : Disk q) (n : ℕ) : ‖coeff n x‖ ≤ ‖x‖ := bound x n

lemma exists_norm_coeff (x : Disk q) : ∃ n, ‖coeff n x‖ = ‖x‖ :=
  ⟨_, (sizePack x).property.choose_spec.1⟩

lemma norm_le {x : Disk q} {r : ℝ} : ‖x‖ ≤ r ↔ ∀ i, ‖coeff i x‖ ≤ r :=
  ⟨fun h i => (norm_coeff_le _ i).trans h, Nle⟩

lemma norm_lt {x : Disk q} {r : ℝ} : ‖x‖ < r ↔ ∀ i, ‖coeff i x‖ < r :=
  ⟨fun h i => (norm_coeff_le _ i).trans_lt h,
    fun h => x.exists_norm_coeff.choose_spec ▸ h _⟩

instance : NormOneClass (Disk q) where
  norm_one := by
    apply le_antisymm (norm_le.mpr (fun i => by rw [coeff_one]; split <;> simp))
    simpa [coeff_one] using norm_coeff_le (1 : Disk q) 0

@[simp] lemma norm_X : ‖X (q := q)‖ = 1 := by
  apply le_antisymm (norm_le.mpr (fun i => by rw [coeff_X]; split <;> simp))
  simpa [coeff_X] using norm_coeff_le (X (q := q)) 1

instance : NormedAlgebra (Cp q) (Disk q) where
  norm_smul_le b x := by
    apply norm_le.mpr
    intro i
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le _ _) (norm_nonneg _)

/-- Normalize using a coefficient, also for zero. -/
lemma normalize (x : Disk q) :
    ∃ n : ℕ, ∃ y : Disk q, coeff n x • y = x ∧ ‖y‖ = 1 ∧ ‖coeff n x‖ = ‖x‖ := by
  obtain ⟨n,h⟩ := x.exists_norm_coeff
  by_cases hx : x = 0
  · exact ⟨n, 1, by simp [hx], norm_one, h⟩
  have hb : coeff n x ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne (norm_ne_zero_iff.mpr hx))
  exact ⟨n, (coeff n x)⁻¹ • x, smul_inv_smul₀ hb _,
    by rw [norm_smul,norm_inv,← h,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)], h⟩

lemma lipschitz_coeff (n : ℕ) : LipschitzWith 1 (coeff (q := q) n) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,← map_sub,NNReal.coe_one,one_mul,dist_eq_norm]
    exact norm_coeff_le _ _

lemma continuous_coeff (n : ℕ) : Continuous (coeff (q := q) n) :=
  (lipschitz_coeff n).continuous

open Filter in
instance : CompleteSpace (Disk q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose f hf using fun i => cauchySeq_tendsto_of_complete ((lipschitz_coeff i).cauchySeq_comp hu)
  have close {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ i, ‖f i - coeff i (u j)‖ < ε := by
    obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp hu ε hε
    filter_upwards [eventually_ge_atTop N] with j hj i
    obtain ⟨k,hk,hki⟩ := ((eventually_ge_atTop N).and (Metric.tendsto_nhds.mp (hf i) ε hε)).exists
    rw [dist_comm, dist_eq_norm] at hki
    refine NA.trans_lt hki ?_
    rw [Function.comp_apply,← map_sub]
    exact (norm_coeff_le _ _).trans_lt (by rw [← dist_eq_norm]; exact h _ hk _ hj)
  have good : RelTB (Set.range f) := by
    apply RelTB.of_approx
    intro ε hε
    obtain ⟨j,hj⟩ := (close hε).exists
    refine ⟨_,(u j).relTB,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,hj i⟩
  refine ⟨mk f good, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [close hε] with j hj
  rw [dist_comm, dist_eq_norm, norm_lt]
  exact fun i => by rw [map_sub, coeff_mk]; exact hj i

/-! ### Galois action -/

@[no_expose]
instance : SMul (Gq q) (Disk q) where
  smul σ x := mk (fun i => σ • coeff i x)
    ((x.relTB.gq σ).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩))

@[simp] lemma coeff_gq (σ : Gq q) (x : Disk q) (i : ℕ) :
    coeff i (σ • x) = σ • coeff i x :=
  coeff_mk _ _ _

lemma series_gq (σ : Gq q) (x : Disk q) :
    series (σ • x) = PowerSeries.map (MulSemiringAction.toRingHom _ _ σ) (series x) :=
  PowerSeries.ext fun i => by rw [PowerSeries.coeff_map, coeff_series, coeff_gq]; rfl

lemma gq_algebraMap (σ : Gq q) (b : Cp q) :
    σ • algebraMap _ (Disk q) b = algebraMap _ _ (σ • b) := by
  ext i
  rw [coeff_gq,coeff_algebraMap,coeff_algebraMap]
  split <;> simp

instance : MulSemiringAction (Gq q) (Disk q) where
  one_smul x := by ext; simp
  mul_smul _ _ _ := by ext; simp only [coeff_gq,mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_one _ := by apply series_injective; rw [series_gq,map_one,map_one]
  smul_mul _ _ _ := by
    apply series_injective
    rw [series_gq,map_mul,map_mul,map_mul,series_gq,series_gq]

lemma norm_gq (σ : Gq q) (x : Disk q) : ‖σ • x‖ = ‖x‖ :=
  eq_of_forall_ge_iff fun r => by simp only [norm_le, coeff_gq, Geo.norm_gq]

@[simp] lemma gq_X (σ : Gq q) : σ • (X : Disk q) = X := by
  apply series_injective
  rw [series_gq,series_X,PowerSeries.map_X]

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

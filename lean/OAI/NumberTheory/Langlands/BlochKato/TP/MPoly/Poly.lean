module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Marker polynomial convention

We use max(1, L¹ coefficient mass at every archimedean embedding) for
the multiplicative height bound. Shared by Twist and Binomial. Affine
polynomials; a degree box $W$ only has to bound the actual degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MPoly
open MvPolynomial

abbrev K := AlgClosure ℚ
abbrev Poly (μ : Type) := MvPolynomial μ K

variable {μ ν : Type}

def Integral (f : Poly μ) : Prop := ∀ i, IsIntegral ℤ (f.coeff i)

/-- Real width in each coordinate. -/
def width (f : Poly μ) (i : μ) : ℝ := f.degreeOf i

def mass (f : Poly μ) (σ : K →+* ℂ) : ℝ :=
  ∑ i ∈ f.support, ‖σ (f.coeff i)‖

def maxMass (f : Poly μ) : ℝ := max 1 (⨆ σ, mass f σ)
def h (f : Poly μ) : ℝ := Real.log (maxMass f)


variable {f g : Poly μ}

lemma Integral.add (hf : Integral f) (hg : Integral g) : Integral (f + g) :=
  fun i => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact (hf i).add (hg i)

lemma Integral.neg (hf : Integral f) : Integral (-f) :=
  fun i => by rw [coeff_neg]; exact (hf i).neg

lemma Integral.sub (hf : Integral f) (hg : Integral g) : Integral (f - g) :=
  by rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Integral.mul (hf : Integral f) (hg : Integral g) : Integral (f * g) := by
  classical
  intro i
  rw [coeff_mul]
  exact IsIntegral.sum _ fun _ _ => (hf _).mul (hg _)

lemma integral_zero : Integral (0 : Poly μ) := fun i => by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact isIntegral_zero

lemma integral_monomial {a : K} (ha : IsIntegral ℤ a) (i : μ →₀ ℕ) :
    Integral (monomial i a) := by
  classical
  intro j
  rw [coeff_monomial]
  split
  · exact ha
  · exact isIntegral_zero

lemma integral_C {a : K} (ha : IsIntegral ℤ a) : Integral (C a : Poly μ) :=
  integral_monomial ha 0

lemma integral_one : Integral (1 : Poly μ) :=
  integral_C isIntegral_one

lemma integral_X (i : μ) : Integral (X i) :=
  integral_monomial isIntegral_one _

/-- Subring spelling. -/
def integral (μ : Type) : Subring (Poly μ) where
  carrier := {f | Integral f}
  zero_mem' := integral_zero
  one_mem' := integral_one
  add_mem' := Integral.add
  neg_mem' := Integral.neg
  mul_mem' := Integral.mul

lemma Integral.pow (hf : Integral f) (n : ℕ) : Integral (f ^ n) :=
  (integral μ).pow_mem hf _

lemma integral_natCast (n : ℕ) : Integral (n : Poly μ) :=
  natCast_mem (integral μ) n

lemma integral_intCast (n : ℤ) : Integral (n : Poly μ) :=
  intCast_mem (integral μ) n

lemma integral_sum {ι : Type*} (s : Finset ι) (f : ι → Poly μ)
    (hf : ∀ i ∈ s, Integral (f i)) : Integral (∑ i ∈ s, f i) :=
  (integral μ).sum_mem hf

lemma Integral.rename (hf : Integral f) (e : μ → ν) : Integral (rename e f) := by
  rw [f.as_sum, map_sum]
  exact integral_sum _ _ fun i _ => by rw [rename_monomial]; exact integral_monomial (hf i) _

section width

lemma width_nonneg (f : Poly μ) : 0 ≤ width f := by
  intro i; exact Nat.cast_nonneg _

lemma width_zero : width (0 : Poly μ) = 0 := by ext; simp [width]

lemma width_neg (f : Poly μ) : width (-f) = width f := by ext; simp [width, degreeOf_neg]

lemma width_add_le (f g : Poly μ) : width (f + g) ≤ width f ⊔ width g := by
  intro i
  change width _ i ≤ max _ _
  unfold width
  rw [← Nat.cast_max]
  exact Nat.cast_le.mpr (degreeOf_add_le ..)

lemma width_mul_le (f g : Poly μ) : width (f * g) ≤ width f + width g := by
  intro i
  rw [Pi.add_apply]
  unfold width
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (degreeOf_mul_le ..)

lemma width_C (a : K) : width (C a : Poly μ) = 0 := by ext; simp [width]

lemma width_one : width (1 : Poly μ) = 0 := width_C 1

lemma width_natCast (n : ℕ) : width (n : Poly μ) = 0 := by
  rw [← map_natCast C]; exact width_C (n : K)

lemma width_intCast (n : ℤ) : width (n : Poly μ) = 0 := by
  rw [← map_intCast (C : K →+* Poly μ)]; exact width_C (n : K)

lemma width_X [DecidableEq μ] (i j : μ) : width (X i) j = if j = i then 1 else 0 := by
  simp [width, degreeOf_X]

lemma width_rename {e : μ → ν} (he : Function.Injective e) (f : Poly μ) (i : μ) :
    width (rename e f) (e i) = width f i := by
  unfold width
  suffices degreeOf (e i) (rename e f) = degreeOf i f from congrArg _ this
  apply le_antisymm
  · rw [degreeOf_le_iff]
    intro m hm
    obtain ⟨u,rfl,hu⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hm)
    rw [Finsupp.mapDomain_apply_of_injective he]
    exact degreeOf_le_iff.mp le_rfl u (mem_support_iff.mpr hu)
  · rw [degreeOf_le_iff]
    intro m hm
    rw [← Finsupp.mapDomain_apply_of_injective he]
    apply degreeOf_le_iff.mp le_rfl
    rw [mem_support_iff, coeff_rename_mapDomain e he]
    exact mem_support_iff.mp hm

lemma width_rename_fresh {e : μ → ν} (f : Poly μ) {i : ν} (hi : i ∉ Set.range e) :
    width (rename e f) i = 0 := by
  unfold width
  rw [Nat.cast_eq_zero, ← Nat.le_zero, degreeOf_le_iff]
  intro m hm
  obtain ⟨u,rfl,_⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hm)
  exact (Finsupp.mapDomain_of_notMem_range u i hi).le

end width

section mass

lemma mass_nonneg (f : Poly μ) (σ : K →+* ℂ) : 0 ≤ mass f σ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma mass_zero (σ : K →+* ℂ) : mass (0 : Poly μ) σ = 0 := by simp [mass]

lemma mass_neg (f : Poly μ) (σ : K →+* ℂ) : mass (-f) σ = mass f σ := by
  simp only [mass, support_neg, coeff_neg, map_neg, norm_neg]

lemma mass_monomial (i : μ →₀ ℕ) (a : K) (σ : K →+* ℂ) :
    mass (monomial i a) σ = ‖σ a‖ := by
  classical
  by_cases ha : a = 0
  · simp [ha, mass_zero]
  simp [mass, support_monomial, ha, coeff_monomial]

lemma mass_C (a : K) (σ : K →+* ℂ) : mass (C a : Poly μ) σ = ‖σ a‖ :=
  mass_monomial 0 a σ

lemma mass_X (i : μ) (σ : K →+* ℂ) : mass (X i) σ = 1 := by
  change mass (monomial (Finsupp.single i 1) 1) σ = 1
  rw [mass_monomial, map_one, norm_one]

lemma mass_eq_sum (σ : K →+* ℂ) {s : Finset (μ →₀ ℕ)} (hs : f.support ⊆ s) :
    mass f σ = ∑ i ∈ s, ‖σ (f.coeff i)‖ := by
  apply Finset.sum_subset hs
  intro i _ hi
  rw [notMem_support_iff.mp hi, map_zero, norm_zero]

lemma mass_add_le (f g : Poly μ) (σ : K →+* ℂ) :
    mass (f + g) σ ≤ mass f σ + mass g σ := by
  classical
  let s := (f + g).support ∪ f.support ∪ g.support
  have h : (f + g).support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hf : f.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  rw [mass_eq_sum _ h, mass_eq_sum _ hf, mass_eq_sum _ hg, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]; exact norm_add_le ..

lemma mass_sum_le {ι : Type*} (s : Finset ι) (f : ι → Poly μ) (σ : K →+* ℂ) :
    mass (∑ i ∈ s, f i) σ ≤ ∑ i ∈ s, mass (f i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mass_add_le ..).trans (add_le_add le_rfl ih)

lemma mass_mul_le (f g : Poly μ) (σ : K →+* ℂ) :
    mass (f * g) σ ≤ mass f σ * mass g σ := by
  conv_lhs =>
    rw [f.as_sum, g.as_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    simp only [mass, Finset.sum_mul, Finset.mul_sum]
  refine (mass_sum_le ..).trans (Finset.sum_le_sum fun _ _ => (mass_sum_le ..).trans ?_)
  exact Finset.sum_le_sum fun _ _ => by rw [monomial_mul_monomial, mass_monomial, map_mul, norm_mul]

lemma mass_rename {e : μ → ν} (he : Function.Injective e) (f : Poly μ) (σ : K →+* ℂ) :
    mass (rename e f) σ = mass f σ := by
  unfold mass
  refine (Finset.sum_bij (fun i _ => Finsupp.mapDomain e i)
    (fun i hi => ?_) (fun _ _ _ _ hij => Finsupp.mapDomain_injective he hij)
    (fun j hj => ?_) (fun i _ => by rw [coeff_rename_mapDomain e he])).symm
  · rw [mem_support_iff, coeff_rename_mapDomain e he]
    exact mem_support_iff.mp hi
  · obtain ⟨u,rfl,hu⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hj)
    exact ⟨u, mem_support_iff.mpr hu, rfl⟩

end mass

section maxMass

lemma emb_nonempty : Nonempty (K →+* ℂ) :=
  ⟨(IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom⟩

attribute [local instance] emb_nonempty

lemma emb_finite_range (a : K) : (Set.range fun σ : K →+* ℂ => σ a).Finite := by
  refine ((minpoly ℚ a).aroots ℂ).finite_toSet.subset ?_
  rintro _ ⟨σ,rfl⟩
  apply Polynomial.mem_aroots.mpr
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  change Polynomial.aeval (σ.toRatAlgHom a) _ = _
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

lemma mass_finite_range (f : Poly μ) : (Set.range (mass f)).Finite := by
  classical
  unfold mass
  generalize f.support = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    refine (((emb_finite_range (f.coeff i)).image (‖·‖)).add ih).subset ?_
    rintro _ ⟨σ,rfl⟩
    dsimp only
    rw [Finset.sum_insert hi]
    exact Set.add_mem_add (Set.mem_image_of_mem _ (Set.mem_range_self σ)) (Set.mem_range_self σ)

lemma one_le_maxMass (f : Poly μ) : 1 ≤ maxMass f := le_max_left ..

lemma maxMass_nonneg (f : Poly μ) : 0 ≤ maxMass f :=
  zero_le_one.trans (one_le_maxMass f)

lemma mass_le (f : Poly μ) (σ : K →+* ℂ) : mass f σ ≤ maxMass f :=
  (le_ciSup (mass_finite_range f).bddAbove σ).trans (le_max_right ..)

lemma maxMass_le {a : ℝ} (ha : 1 ≤ a) (hf : ∀ σ, mass f σ ≤ a) : maxMass f ≤ a :=
  max_le ha (ciSup_le hf)

lemma maxMass_add_le (f g : Poly μ) :
    maxMass (f + g) ≤ maxMass f + maxMass g := by
  refine maxMass_le ((one_le_maxMass f).trans (le_add_of_nonneg_right (maxMass_nonneg g))) fun σ => ?_
  exact (mass_add_le ..).trans (add_le_add (mass_le ..) (mass_le ..))

lemma maxMass_mul_le (f g : Poly μ) :
    maxMass (f * g) ≤ maxMass f * maxMass g := by
  refine maxMass_le (one_le_mul_of_one_le_of_one_le (one_le_maxMass f) (one_le_maxMass g)) fun σ => ?_
  exact (mass_mul_le ..).trans
    (mul_le_mul (mass_le ..) (mass_le ..) (mass_nonneg ..) (maxMass_nonneg ..))

lemma maxMass_neg (f : Poly μ) : maxMass (-f) = maxMass f := by simp [maxMass, mass_neg]
lemma maxMass_rename {e : μ → ν} (he : Function.Injective e) (f : Poly μ) :
    maxMass (rename e f) = maxMass f := by simp [maxMass, mass_rename he]

lemma maxMass_monomial (i : μ →₀ ℕ) (a : K) :
    maxMass (monomial i a) = max 1 (⨆ σ : K →+* ℂ, ‖σ a‖) := by
  simp only [maxMass, mass_monomial]
lemma maxMass_C (a : K) :
    maxMass (C a : Poly μ) = max 1 (⨆ σ : K →+* ℂ, ‖σ a‖) :=
  maxMass_monomial 0 a

lemma maxMass_zero : maxMass (0 : Poly μ) = 1 := by simp [maxMass, mass_zero]
lemma maxMass_one : maxMass (1 : Poly μ) = 1 := by
  change maxMass (C 1 : Poly μ) = _
  rw [maxMass_C]; simp
lemma maxMass_X (i : μ) : maxMass (X i) = 1 := by simp [maxMass, mass_X]
lemma maxMass_natCast (n : ℕ) : maxMass (n : Poly μ) = max 1 (n : ℝ) := by
  rw [← map_natCast (C : K →+* Poly μ), maxMass_C]
  simp
lemma maxMass_intCast (n : ℤ) : maxMass (n : Poly μ) = max 1 |(n : ℝ)| := by
  rw [← map_intCast (C : K →+* Poly μ), maxMass_C]
  simp

end maxMass

section height

lemma h_nonneg (f : Poly μ) : 0 ≤ h f := Real.log_nonneg (one_le_maxMass f)
lemma exp_h (f : Poly μ) : Real.exp (h f) = maxMass f :=
  Real.exp_log (zero_lt_one.trans_le (one_le_maxMass f))
lemma h_rename {e : μ → ν} (he : Function.Injective e) (f : Poly μ) :
    h (rename e f) = h f := congrArg Real.log (maxMass_rename he f)
lemma h_neg (f : Poly μ) : h (-f) = h f := congrArg Real.log (maxMass_neg f)
lemma h_zero : h (0 : Poly μ) = 0 := by rw [h, maxMass_zero, Real.log_one]
lemma h_one : h (1 : Poly μ) = 0 := by rw [h, maxMass_one, Real.log_one]
lemma h_X (i : μ) : h (X i) = 0 := by rw [h, maxMass_X, Real.log_one]
lemma h_natCast (n : ℕ) : h (n : Poly μ) = Real.log n := by
  rw [h, maxMass_natCast]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  · rw [max_eq_right (by exact_mod_cast hn)]
lemma h_mul_le (f g : Poly μ) : h (f * g) ≤ h f + h g := by
  rw [← Real.exp_le_exp, Real.exp_add, exp_h, exp_h, exp_h]
  exact maxMass_mul_le ..

lemma h_add_le (f g : Poly μ) : h (f + g) ≤ max (h f) (h g) + 1 := by
  rw [← Real.exp_le_exp, Real.exp_add, exp_h]
  set r := max (h f) (h g)
  calc
    _ ≤ maxMass f + maxMass g := maxMass_add_le ..
    _ ≤ Real.exp r + Real.exp r := by
      rw [← exp_h, ← exp_h]
      exact add_le_add (Real.exp_le_exp.mpr (le_max_left ..))
        (Real.exp_le_exp.mpr (le_max_right ..))
    _ = Real.exp r * (1+1) := by rw [mul_add, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos _).le

end height

end OAI.NumberTheory.Langlands.BlochKato.TP.MPoly

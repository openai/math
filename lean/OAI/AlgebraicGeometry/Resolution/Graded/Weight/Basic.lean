module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import OAI.RingTheory.LogValuation.Basic
public import OAI.RingTheory.ValueField.Ultrapower

/-!
# Degree grading by real weights

A real weight on a graded subalgebra determines the leading degree and
homogeneous components of each element. We extend these operations to the
fraction field by embedding it in a Hahn series field.

* `valuation` records the largest degree as a real value inside `ValueField`.
* `lead` gives the multiplicative leading part.
* `coeff d` projects linearly onto the component of weight `d`.

Every element of the subalgebra is a finite sum of homogeneous components.
The leading part and component maps extend to arbitrary rational functions,
whose Hahn expansions may have infinite support.
-/

open OAI.RingTheory

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

/-- Real degree grading, with coefficient extraction extended to the field. -/
structure Weight {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) where
  valuation : LogValuation K ValueField
  lead : K →*₀ K
  coeff : ValueField → K →ₗ[k] K
  value_real (f : K) : valuation.value f ∈ Set.range (algebraMap ℝ ValueField)
  valuation_trivial : valuation.Trivial k
  lead_algebraMap (a : k) : lead (algebraMap k K a) = algebraMap k K a
  coeff_value (f : K) : coeff (valuation.value f) f = lead f
  coeff_of_lt {f : K} {d : ValueField} : valuation f < ↑d → coeff d f = 0
  coeff_lead (d : ValueField) (f : K) :
    coeff d (lead f) = if valuation f = ↑d then lead f else 0
  coeff_lead_mul (d : ValueField) (f g : K) :
    coeff d (lead f * g) = lead f * coeff (d - valuation.value f) g
  coeff_mem {d : ValueField} {f : K} : f ∈ A → coeff d f ∈ A
  coeff_coeff (d e : ValueField) {f : K} (hf : f ∈ A) :
    coeff d (coeff e f) = if e = d then coeff e f else 0
  exists_sum_coeff {f : K} : f ∈ A → ∃ s : Finset ValueField, ∑ d ∈ s, coeff d f = f

namespace Weight

attribute [instance] valuation_trivial

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable (W : Weight A) {f g : K} {d : ValueField}

/-- A pure-degree (or zero) field element. -/
def Homogeneous (f : K) : Prop := W.lead f = f

/-! ### Leading terms -/

@[simp]
theorem lead_eq_zero : W.lead f = 0 ↔ f = 0 := map_eq_zero W.lead

theorem lead_ne_zero (hf : f ≠ 0) : W.lead f ≠ 0 := W.lead_eq_zero.not.mpr hf

theorem coeff_eq_lead (hf : W.valuation f = ↑d) : W.coeff d f = W.lead f :=
  W.valuation.value_eq hf ▸ W.coeff_value f

theorem coeff_of_le (hf : W.valuation f ≤ ↑d) :
    W.coeff d f = if W.valuation f = ↑d then W.lead f else 0 := by
  rcases hf.eq_or_lt with h | h
  · rw [ite_eq_left h, W.coeff_eq_lead h]
  · rw [ite_eq_right h.ne, W.coeff_of_lt h]

/-- If coefficient support is restricted to one degree, then this is the
value (unless zero) and the element is homogeneous. -/
theorem of_coeff_single {d : WithBot ValueField}
    (hf : ∀ e, W.coeff e f = if d = ↑e then f else 0) :
    W.Homogeneous f ∧ (f ≠ 0 → W.valuation f = d) := by
  by_cases h : f = 0
  · simp [h, Homogeneous]
  have hc := hf (W.valuation.value f)
  rw [W.coeff_value] at hc
  split at hc
  next he => exact ⟨hc, fun _ => (W.valuation.eq_value h).trans he.symm⟩
  next => exact (W.lead_ne_zero h hc).elim

theorem homogeneous_lead (f : K) : W.Homogeneous (W.lead f) :=
  (W.of_coeff_single (fun e => W.coeff_lead e f)).1

@[simp]
theorem lead_lead (f : K) : W.lead (W.lead f) = W.lead f := W.homogeneous_lead f

@[simp]
theorem valuation_lead (f : K) : W.valuation (W.lead f) = W.valuation f := by
  by_cases h : f = 0
  · simp [h]
  exact (W.of_coeff_single (fun e => W.coeff_lead e f)).2 (W.lead_ne_zero h)

@[simp]
theorem value_lead (f : K) : W.valuation.value (W.lead f) = W.valuation.value f := by
  simp only [LogValuation.value, W.valuation_lead]

theorem valuation_lt_of_coeff_eq_zero (h : W.valuation f ≤ ↑d) (h' : W.coeff d f = 0) :
    W.valuation f < ↑d := by
  refine h.lt_of_ne fun he => ?_
  rw [W.coeff_eq_lead he, W.lead_eq_zero] at h'
  simp [h'] at he

theorem sub_lead (h : f ≠ 0) : W.valuation (f - W.lead f) < W.valuation f := by
  rw [W.valuation.eq_value h]
  apply W.valuation_lt_of_coeff_eq_zero
  · apply W.valuation.map_sub_le (W.valuation.le_value f)
    rw [W.valuation_lead]; exact W.valuation.le_value f
  · rw [map_sub, W.coeff_value, W.coeff_lead, ite_eq_left (W.valuation.eq_value h), sub_self]

theorem lead_mem (h : f ∈ A) : W.lead f ∈ A :=
  W.coeff_value f ▸ W.coeff_mem h

theorem lead_sum {ι : Type*} (s : Finset ι) (x : ι → K)
    (h : ∀ i ∈ s, W.valuation (x i) ≤ W.valuation (∑ j ∈ s, x j)) :
    W.lead (∑ i ∈ s, x i) =
      ∑ i ∈ s, if W.valuation (x i) = W.valuation (∑ j ∈ s, x j) then W.lead (x i) else 0 := by
  rw [← W.coeff_value, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases (h i hi).eq_or_lt with he | hl
  · have hv : W.valuation.value (x i) = W.valuation.value (∑ j ∈ s, x j) := by
      unfold LogValuation.value
      rw [he]
    rw [← hv, W.coeff_value, ite_eq_left he]
  · rw [W.coeff_of_lt (hl.trans_le (W.valuation.le_value _)), ite_eq_right hl.ne]

theorem lead_mem_span_tight {s : Set K} (hf : f ∈ Submodule.span k s)
    (h : ∀ x ∈ s, W.valuation x ≤ W.valuation f) :
    W.lead f ∈ Submodule.span k (W.lead '' {x ∈ s | W.valuation x = W.valuation f}) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  let M := Submodule.span k (W.lead '' {x ∈ s | W.valuation x = W.valuation f})
  have incl : Submodule.span k s ≤ M.comap (W.coeff (W.valuation.value f)) := by
    refine Submodule.span_le.mpr fun x hx => ?_
    change W.coeff _ x ∈ M
    rcases (h x hx).eq_or_lt with he | hl
    · rw [W.coeff_eq_lead (he.trans (W.valuation.eq_value hf0))]
      exact Submodule.subset_span ⟨x, ⟨hx, he⟩, rfl⟩
    · rw [W.coeff_of_lt (hl.trans_le (W.valuation.le_value _))]
      exact M.zero_mem
  rw [← W.coeff_value]
  exact incl hf

theorem lead_mem_span {s : Set K} (hf : f ∈ Submodule.span k s)
    (h : ∀ x ∈ s, W.valuation x ≤ W.valuation f) :
    W.lead f ∈ Submodule.span k (W.lead '' s) :=
  Submodule.span_mono (Set.image_mono (fun _ hx => hx.1)) (W.lead_mem_span_tight hf h)

/-! ### Homogeneous elements -/

@[simp] theorem homogeneous_zero : W.Homogeneous 0 := map_zero W.lead

@[simp] theorem homogeneous_one : W.Homogeneous 1 := map_one W.lead

theorem homogeneous_algebraMap (a : k) : W.Homogeneous (algebraMap k K a) := W.lead_algebraMap a

private theorem coeff_coeff' (hf : f ∈ A) (d e : ValueField) :
    W.coeff e (W.coeff d f) =
      if (d : WithBot ValueField) = ↑e then W.coeff d f else 0 := by
  simp only [W.coeff_coeff _ _ hf, WithBot.coe_eq_coe]

theorem homogeneous_coeff (hf : f ∈ A) : W.Homogeneous (W.coeff d f) :=
  (W.of_coeff_single (W.coeff_coeff' hf d)).1

theorem valuation_coeff (hf : f ∈ A) (hd : W.coeff d f ≠ 0) : W.valuation (W.coeff d f) = ↑d :=
  (W.of_coeff_single (W.coeff_coeff' hf d)).2 hd

@[simp]
theorem lead_smul (a : k) (f : K) : W.lead (a • f) = a • W.lead f := by
  rw [Algebra.smul_def, map_mul, W.lead_algebraMap, Algebra.smul_def]

@[simp]
theorem lead_neg (f : K) : W.lead (-f) = -W.lead f := by
  simpa using W.lead_smul (-1) f

theorem homogeneous_prod {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, W.Homogeneous (f i)) : W.Homogeneous (∏ i ∈ s, f i) := by
  rw [Homogeneous, map_prod]
  exact Finset.prod_congr rfl h

namespace Homogeneous

variable {W}

theorem lead_eq (hf : W.Homogeneous f) : W.lead f = f := hf

theorem coeff (hf : W.Homogeneous f) (d : ValueField) :
    W.coeff d f = if W.valuation f = ↑d then f else 0 := by
  simpa only [hf.lead_eq] using W.coeff_lead d f

theorem coeff_mul (hf : W.Homogeneous f) (g : K) (d : ValueField) :
    W.coeff d (f * g) = f * W.coeff (d - W.valuation.value f) g := by
  simpa only [hf.lead_eq] using W.coeff_lead_mul d f g

theorem mul (hf : W.Homogeneous f) (hg : W.Homogeneous g) : W.Homogeneous (f * g) := by
  rw [Homogeneous, map_mul, hf.lead_eq, hg.lead_eq]

theorem inv (hf : W.Homogeneous f) : W.Homogeneous f⁻¹ := by
  rw [Homogeneous, map_inv₀, hf.lead_eq]

theorem div (hf : W.Homogeneous f) (hg : W.Homogeneous g) : W.Homogeneous (f / g) := by
  rw [Homogeneous, map_div₀, hf.lead_eq, hg.lead_eq]

theorem pow (hf : W.Homogeneous f) (n : ℕ) : W.Homogeneous (f ^ n) := by
  rw [Homogeneous, map_pow, hf.lead_eq]

theorem zpow (hf : W.Homogeneous f) (n : ℤ) : W.Homogeneous (f ^ n) := by
  rw [Homogeneous, map_zpow₀, hf.lead_eq]

theorem neg (hf : W.Homogeneous f) : W.Homogeneous (-f) := by
  rw [Homogeneous, W.lead_neg, hf.lead_eq]

theorem smul (hf : W.Homogeneous f) (a : k) : W.Homogeneous (a • f) := by
  rw [Homogeneous, W.lead_smul, hf.lead_eq]

end Homogeneous

end Weight

end OAI.AlgebraicGeometry.Resolution.Graded

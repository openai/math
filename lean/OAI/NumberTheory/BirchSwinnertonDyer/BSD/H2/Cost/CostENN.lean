module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.SumCost
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Nonnegative cost arithmetic

`Cost.ofENN`, `Cost.enn` convert continuously between extended costs
and nonnegative extended costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Cost
open scoped NNReal ENNReal

def ofENN (e : ℝ≥0∞) : WithTop ℝ := WithTop.map (fun x : ℝ≥0 => (x : ℝ)) e

def enn (x : WithTop ℝ) : ℝ≥0∞ := WithTop.map Real.toNNReal x

variable {e f : ℝ≥0∞} {x y : WithTop ℝ} {r : ℝ}

@[simp] theorem ofENN_top : ofENN ∞ = ⊤ := rfl
@[simp] theorem ofENN_coe (a : ℝ≥0) : ofENN a = ↑(a : ℝ) := rfl
@[simp] theorem ofENN_zero : ofENN 0 = 0 := rfl

theorem ofENN_ofReal (hr : 0 ≤ r) : ofENN (ENNReal.ofReal r) = ↑r := by
  rw [ENNReal.ofReal, ofENN_coe, Real.coe_toNNReal r hr]

theorem ofENN_eq_coe (he : e ≠ ∞) : ofENN e = ↑e.toReal := by
  lift e to ℝ≥0 using he
  simp

theorem strictMono_ofENN : StrictMono ofENN := by
  intro e f h
  cases e <;> cases f <;> simp_all

theorem monotone_ofENN : Monotone ofENN := strictMono_ofENN.monotone
theorem injective_ofENN : Function.Injective ofENN := strictMono_ofENN.injective
@[simp] theorem ofENN_le_ofENN : ofENN e ≤ ofENN f ↔ e ≤ f := strictMono_ofENN.le_iff_le
@[simp] theorem ofENN_lt_ofENN : ofENN e < ofENN f ↔ e < f := strictMono_ofENN.lt_iff_lt
@[simp] theorem ofENN_inj : ofENN e = ofENN f ↔ e = f := injective_ofENN.eq_iff

@[simp] theorem ofENN_nonneg (e : ℝ≥0∞) : 0 ≤ ofENN e :=
  ofENN_zero ▸ monotone_ofENN (zero_le (a := e))

@[simp] theorem ofENN_eq_top : ofENN e = ⊤ ↔ e = ∞ := ofENN_inj (f := ∞)

@[simp] theorem ofENN_add (e f : ℝ≥0∞) : ofENN (e + f) = ofENN e + ofENN f := by
  cases e <;> cases f <;> simp [← ENNReal.coe_add]

theorem ofENN_mul (a : ℝ≥0) (e : ℝ≥0∞) : ofENN (a * e) = a • ofENN e := by
  cases e with
  | top =>
    by_cases h : a = 0
    · simp [h]
    rw [ENNReal.mul_top (by simpa), ofENN_top, smul_top h]
  | coe b => rw [← ENNReal.coe_mul, ofENN_coe, ofENN_coe, NNReal.coe_mul, smul_coe]

theorem ofENN_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ofENN (∑ i ∈ s, f i) = ∑ i ∈ s, ofENN (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem enn_top : enn ⊤ = ∞ := rfl
@[simp] theorem enn_coe (r : ℝ) : enn r = ENNReal.ofReal r := rfl
@[simp] theorem enn_zero : enn 0 = 0 := by simpa using enn_coe 0

@[simp] theorem enn_ofENN (e : ℝ≥0∞) : enn (ofENN e) = e := by
  cases e <;> simp

theorem ofENN_enn_max (x : WithTop ℝ) : ofENN (enn x) = max x 0 := by
  cases x
  · simp
  rw [enn_coe, ENNReal.ofReal, ofENN_coe, Real.coe_toNNReal', WithTop.coe_max, WithTop.coe_zero]

theorem ofENN_enn (hx : 0 ≤ x) : ofENN (enn x) = x := by rw [ofENN_enn_max, max_eq_left hx]

theorem enn_le : enn x ≤ e ↔ x ≤ ofENN e := by
  rw [← ofENN_le_ofENN, ofENN_enn_max, max_le_iff, and_iff_left (ofENN_nonneg _)]

theorem enn_le_enn (hy : 0 ≤ y) : enn x ≤ enn y ↔ x ≤ y := by rw [enn_le, ofENN_enn hy]

theorem enn_le_ofReal (hr : 0 ≤ r) : enn x ≤ ENNReal.ofReal r ↔ x ≤ ↑r := by
  rw [enn_le, ofENN_ofReal hr]

theorem monotone_enn : Monotone enn :=
  fun _ _ h => enn_le.mpr (h.trans (enn_le.mp le_rfl))

@[simp] theorem enn_eq_top : enn x = ∞ ↔ x = ⊤ := by cases x <;> simp

theorem enn_add (hx : 0 ≤ x) (hy : 0 ≤ y) : enn (x + y) = enn x + enn y := by
  apply injective_ofENN
  rw [ofENN_add, ofENN_enn (add_nonneg hx hy), ofENN_enn hx, ofENN_enn hy]

theorem enn_add_le (x y : WithTop ℝ) : enn (x + y) ≤ enn x + enn y := by
  rw [enn_le, ofENN_add, ofENN_enn_max, ofENN_enn_max]
  exact add_le_add (le_max_left ..) (le_max_left ..)

theorem enn_smul (a : ℝ≥0) (x : WithTop ℝ) : enn (a • x) = a * enn x := by
  cases x with
  | top =>
    by_cases h : a = 0
    · simp [h]
    rw [smul_top h, enn_top, ENNReal.mul_top (by simpa)]
  | coe r => rw [smul_coe, enn_coe, ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal, enn_coe]

theorem enn_sum {ι : Type*} {s : Finset ι} {f : ι → WithTop ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    enn (∑ i ∈ s, f i) = ∑ i ∈ s, enn (f i) := by
  apply injective_ofENN
  rw [ofENN_sum, ofENN_enn (Finset.sum_nonneg hf)]
  exact Finset.sum_congr rfl fun i hi => (ofENN_enn (hf i hi)).symm

theorem enn_sum_le {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) :
    enn (∑ i ∈ s, f i) ≤ ∑ i ∈ s, enn (f i) := by
  rw [enn_le, ofENN_sum]
  exact Finset.sum_le_sum fun _ _ => enn_le.mp le_rfl

theorem surjective_enn : Function.Surjective enn := fun e => ⟨_, enn_ofENN e⟩

/-- The extended nonnegative reals are the nonnegative costs. -/
def ennIso : ℝ≥0∞ ≃o Set.Ici (0 : WithTop ℝ) where
  toFun e := ⟨_, ofENN_nonneg e⟩
  invFun x := enn x.val
  left_inv := enn_ofENN
  right_inv x := Subtype.ext (ofENN_enn x.property)
  map_rel_iff' := ofENN_le_ofENN

@[fun_prop] theorem continuous_enn : Continuous enn :=
  monotone_enn.continuous_of_surjective surjective_enn

@[fun_prop] theorem continuous_ofENN : Continuous ofENN :=
  continuous_subtype_val.comp ennIso.continuous

variable {X : Type*} [TopologicalSpace X]

theorem lsc_enn {f : X → WithTop ℝ} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x => enn (f x)) :=
  continuous_enn.comp_lowerSemicontinuous hf monotone_enn

theorem lsc_ofENN {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x => ofENN (f x)) :=
  continuous_ofENN.comp_lowerSemicontinuous hf monotone_ofENN

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Cost

module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.QuadraticDiscriminant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Positivity

/-!
# Loose metric consequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}


lemma dist_sq_shift_right (t : ℝ) (x y : X) :
    dist x (shift t y) ^ 2 = dist x y ^ 2 + 2*t*(vol y - vol x) + t^2 * mass X := by
  rw [dist_comm, dist_sq_shift, dist_comm]

@[simp] lemma dist_shift_shift (t : ℝ) (x y : X) :
    dist (shift t x) (shift t y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_shift, dist_sq_shift_right, vol_shift]
  ring

lemma isometry_shift (t : ℝ) : Isometry (shift t : X → X) :=
  Isometry.of_dist_eq (dist_shift_shift t)

lemma dist_shift_self (t : ℝ) (x : X) :
    dist (shift t x) x = |t| * √(mass X) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_shift, mul_pow, sq_abs,
    Real.sq_sqrt mass_nonneg]
  simp

lemma dist_shift_line (x : X) (s t : ℝ) :
    dist (shift s x) (shift t x) = |s-t| * √(mass X) := by
  rw [← dist_shift_shift (-t)]
  simp [dist_shift_self, neg_add_eq_sub]

lemma vol_sq_le (x y : X) : (vol x - vol y)^2 ≤ mass X * dist x y ^ 2 := by
  have h : discrim (mass X) (2*(vol x-vol y)) (dist x y ^ 2) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    linarith only [sq_nonneg (dist (shift t x) y), dist_sq_shift t x y]
  unfold discrim at h
  linarith only [h]

lemma abs_vol_sub_le (x y : X) :
    |vol x - vol y| ≤ √(mass X) * dist x y := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg), sq_abs,
    mul_pow, Real.sq_sqrt mass_nonneg]
  exact vol_sq_le ..

lemma lipschitz_vol : LipschitzWith (√(mass X)).toNNReal (vol : X → ℝ) :=
  LipschitzWith.of_dist_le' (abs_vol_sub_le (X := X))

@[fun_prop] lemma continuous_vol : Continuous (vol : X → ℝ) := lipschitz_vol.continuous

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.h2Vol {ι : Type*} {l : Filter ι} {f : ι → X}
    (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => vol (f i)) l (𝓝 (vol x)) :=
  (continuous_vol.tendsto x).comp hf

lemma dist_shift_le (s t : ℝ) (x y : X) :
    dist (shift s x) (shift t y) ≤ dist x y + |s-t| * √(mass X) := by
  simpa [dist_shift_line] using dist_triangle (shift s x) (shift s y) (shift t y)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.h2Shift {ι : Type*} {l : Filter ι} {f : ι → X} {g : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i => shift (g i) (f i)) l (𝓝 (shift t x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_shift_le (g i) t (f i) x) ?_
  simpa using (hf.dist (tendsto_const_nhds (x := x))).add ((hg.sub_const t).abs.mul_const √(mass X))

@[fun_prop] lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.h2Shift {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => shift (g i) (f i)) :=
  continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).h2Shift (hg.tendsto i)

lemma dist_sq_clip_le (x y z : X) :
    dist (x ⊓ z) (y ⊓ z)^2 + dist (x ⊔ z) (y ⊔ z)^2 ≤ dist x y ^ 2 := by
  simpa using dist_sq_sort x z y z

lemma dist_sq_sort_self_le (x y : X) :
    dist x (x ⊓ y) ^ 2 + dist x (x ⊔ y) ^ 2 ≤ dist x y ^ 2 := by
  simpa [inf_comm y, sup_comm y] using dist_sq_clip_le x y x

lemma dist_sup_right_le (x y z : X) : dist (x ⊔ z) (y ⊔ z) ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp <|
    (le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_clip_le x y z)

lemma dist_inf_right_le (x y z : X) : dist (x ⊓ z) (y ⊓ z) ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp <|
    (le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_clip_le x y z)

lemma dist_sup_left_le (z x y : X) : dist (z ⊔ x) (z ⊔ y) ≤ dist x y := by
  rw [sup_comm z x, sup_comm z y]
  exact dist_sup_right_le ..

lemma dist_inf_left_le (z x y : X) : dist (z ⊓ x) (z ⊓ y) ≤ dist x y := by
  rw [inf_comm z x, inf_comm z y]
  exact dist_inf_right_le ..

lemma dist_sup_le (x y z w : X) :
    dist (x ⊔ y) (z ⊔ w) ≤ dist x z + dist y w :=
  (dist_triangle _ _ _).trans (add_le_add (dist_sup_right_le x z y) (dist_sup_left_le ..))

lemma dist_inf_le (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ≤ dist x z + dist y w :=
  (dist_triangle _ _ _).trans (add_le_add (dist_inf_right_le x z y) (dist_inf_left_le ..))

lemma lipschitz_sup : LipschitzWith 2 fun p : X × X => p.1 ⊔ p.2 := by
  refine LipschitzWith.of_dist_le_mul fun p q => (dist_sup_le ..).trans ?_
  rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma lipschitz_inf : LipschitzWith 2 fun p : X × X => p.1 ⊓ p.2 := by
  refine LipschitzWith.of_dist_le_mul fun p q => (dist_inf_le ..).trans ?_
  rw [NNReal.coe_ofNat, two_mul, Prod.dist_eq]
  exact add_le_add (le_max_left ..) (le_max_right ..)

instance (priority := 80) Loose.topologicalLattice : TopologicalLattice X where
  continuous_sup := lipschitz_sup.continuous
  continuous_inf := lipschitz_inf.continuous

instance (priority := 80) Loose.orderClosedTopology : OrderClosedTopology X where
  isClosed_le' := by simpa only [inf_eq_left] using (isClosed_eq
    (continuous_inf : Continuous fun p : X × X => p.1 ⊓ p.2) continuous_fst)

lemma dist_sq_add_of_le (h : x ≤ y) (k : y ≤ z) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  simpa [h,k] using dist_sq_clip_le x z y

lemma dist_le_of_le (h : x ≤ y) (k : y ≤ z) : dist x y ≤ dist x z := by
  simpa [h,k] using dist_inf_right_le x z y

lemma dist_le_of_le' (h : x ≤ y) (k : y ≤ z) : dist y z ≤ dist x z := by
  simpa [h,k] using dist_sup_right_le x z y

lemma dist_sup_self_le (x y : X) : dist x (x ⊔ y) ≤ dist x y := by
  simpa using dist_sup_left_le x x y

lemma dist_inf_self_le (x y : X) : dist x (x ⊓ y) ≤ dist x y := by
  simpa using dist_inf_left_le x x y

lemma dist_sup_nearest (x : X) (h : y ≤ z) : dist x (x ⊔ y) ≤ dist x z :=
  (dist_le_of_le le_sup_left (sup_le_sup le_rfl h)).trans (dist_sup_self_le ..)

lemma dist_inf_nearest (x : X) (h : z ≤ y) : dist x (x ⊓ y) ≤ dist x z := by
  rw [dist_comm]
  refine (dist_le_of_le' (inf_le_inf le_rfl h) inf_le_left).trans ?_
  rw [dist_comm]
  exact dist_inf_self_le ..

lemma gap_le_dist (x y : X) : gap x y ≤ √(mass X) * dist x y := by
  rw [gap_inf]
  exact (le_abs_self _).trans ((abs_vol_sub_le ..).trans <|
    mul_le_mul_of_nonneg_left (dist_inf_self_le ..) (Real.sqrt_nonneg _))

lemma dist_sq_le_vol (h : x ≤ y) (k : y ≤ shift t x) :
    dist x y ^ 2 ≤ t * (vol y - vol x) := by
  have hz := dist_sq_add_of_le h k
  rw [dist_comm y, dist_sq_shift, dist_sq_shift_right, dist_self] at hz
  linarith only [hz]

lemma dist_sq_le_vol_window (ha : shift s z ≤ x) (h : x ≤ y) (hb : y ≤ shift t z) :
    dist x y ^ 2 ≤ (t - s) * (vol y - vol x) := by
  refine dist_sq_le_vol h <| hb.trans ?_
  simpa using monotone_shift (t-s) ha

lemma Bound.eq_of_vol (h : Bound x y) (hle : x ≤ y) (hv : vol x = vol y) : x = y := by
  obtain ⟨r,-,-,k⟩ := h
  have e : dist x y ^ 2 = 0 :=
    le_antisymm (by simpa [hv] using dist_sq_le_vol hle k) (sq_nonneg _)
  simpa using e

lemma dist_le_shift (ht : 0 ≤ t) (h : x ≤ y) (k : y ≤ shift t x) :
    dist x y ≤ t * √(mass X) := by
  refine (dist_le_of_le h k).trans_eq ?_
  rw [dist_comm, dist_shift_self, abs_of_nonneg ht]

instance : Loose Xᵒᵈ where
  dist_sq_sort x y z w := by
    rw [add_comm]
    exact dist_sq_sort (X := X) x y z w
  dist_sq_shift t x y := by
    change dist (shift (-t) (OrderDual.ofDual x)) (OrderDual.ofDual y)^2 = _
    rw [dist_sq_shift]
    change _ = dist (OrderDual.ofDual x) (OrderDual.ofDual y)^2 +
      2*t*(-vol (OrderDual.ofDual x) - -vol (OrderDual.ofDual y)) + t^2 * mass X
    ring

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.h2Gap {ι : Type*} {l : Filter ι} {f g : ι → X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => gap (f i) (g i)) l (𝓝 (gap x y)) :=
  (hf.sup_nhds hg).h2Vol.sub hg.h2Vol

@[fun_prop] lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.h2Gap {ι : Type*} [TopologicalSpace ι]
    {f g : ι → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => gap (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).h2Gap (hg.tendsto i)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Filter.Tendsto.h2Crop {ι : Type*} {l : Filter ι} {f g : ι → X} {r : ι → ℝ}
    (hf : Tendsto f l (𝓝 x)) (hr : Tendsto r l (𝓝 t)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => crop (f i) (r i) (g i)) l (𝓝 (crop x t y)) :=
  (hg.sup_nhds (hf.h2Shift hr.neg)).inf_nhds (hf.h2Shift hr)

@[fun_prop] lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Continuous.h2Crop {ι : Type*} [TopologicalSpace ι]
    {f g : ι → X} {r : ι → ℝ} (hf : Continuous f) (hr : Continuous r) (hg : Continuous g) :
    Continuous (fun i => crop (f i) (r i) (g i)) := by
  unfold crop; fun_prop

lemma dist_crop_right (x : X) (t : ℝ) (y z : X) :
    dist (crop x t y) (crop x t z) ≤ dist y z :=
  (dist_inf_right_le ..).trans (dist_sup_right_le ..)

lemma dist_crop_le (x y z w : X) (t : ℝ) :
    dist (crop x t y) (crop z t w) ≤ dist y w + 2 * dist x z := by
  refine (dist_inf_le ..).trans ((add_le_add (dist_sup_le ..) le_rfl).trans_eq ?_)
  rw [dist_shift_shift, dist_shift_shift]
  ring

lemma dist_crop_left (x z : X) (t : ℝ) (y : X) :
    dist (crop x t y) (crop z t y) ≤ 2 * dist x z := by
  simpa using dist_crop_le x y z y t

lemma dist_crop_self_le (x y : X) (ht : 0 ≤ t) :
    dist x (crop x t y) ≤ dist x y := by
  simpa [crop_self x ht] using dist_crop_right x t x y

/-- Monotone nonexpanding map reflects order on each pair with no length loss. -/
lemma le_reflect {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
    {f : X → Y} (mf : Monotone f) {c : ℝ} (hc : 0 < c)
    (df : ∀ x y, dist (f x) (f y) ≤ c * dist x y)
    (dxy : dist (f x) (f y) = c * dist x y)
    (h : f x ≤ f y) : x ≤ y := by
  have K : dist x y ≤ dist x (x ⊔ y) :=
    (mul_le_mul_iff_right₀ hc).mp <| dxy.symm.trans_le <|
      (dist_le_of_le h (mf le_sup_right)).trans (df ..)
  have e : dist x (x ⊓ y)^2 = 0 :=
    le_antisymm (by linarith only [dist_sq_sort_self_le x y,
      (sq_le_sq₀ dist_nonneg dist_nonneg).mpr K]) (sq_nonneg _)
  have : x = x ⊓ y := by simpa using e
  exact inf_eq_left.mp this.symm

section Based
variable [Zero X] [Based X]

lemma dist_sq_le_vol_unit (h : 0 ≤ x) (k : x ≤ shift 1 0) : dist 0 x ^ 2 ≤ vol x := by
  simpa using dist_sq_le_vol h k

omit [Loose X] in
lemma isInd_zero : IsInd (0 : X) :=
  ⟨le_rfl, le_shift_self zero_le_one _, by simp⟩

lemma isInd_top : IsInd (shift 1 (0 : X)) :=
  ⟨le_shift_self zero_le_one _, le_rfl, by rw [dist_comm, dist_sq_shift]; simp⟩

end Based

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

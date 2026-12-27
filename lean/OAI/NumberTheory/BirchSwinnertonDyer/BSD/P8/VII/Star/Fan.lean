module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Sky

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open BSDSpec.P8.VII BSD.Common Set Filter
open scoped BSD.Common.Analytic Topology

open scoped ComplexConjugate

abbrev Ray := Fin 2 × Bool

structure Fan where
  ρ : ℂ
  β : Ray → ℂ

namespace Fan
variable (s : Fan)

def root : Option Ray → ℂ
| none => s.ρ
| some i => s.β i

def b (i : Ray) := s.β i - s.ρ

def slope (i : Ray) := (s.b i).im / (s.b i).re

def arm (i : Ray) (u : ℝ) := s.ρ + u • s.b i

structure Good : Prop where
  real : conj s.ρ = s.ρ
  bars (i) : conj (s.β (i, false)) = s.β (i, true)
  eval (x) : (quintic ℂ).eval x = ∏ j, (x - s.root j)
  east (i) : 0 < (s.b i).re
  gap {i j} : i ≠ j → 1/2 ≤ |s.slope i - s.slope j|
  small : ‖s.ρ‖ < 1
  short (i) : ‖s.b i‖ < 1.8
  far {i j} : i ≠ j → ∀ u, 0.4 < ‖s.arm i u - s.β j‖

@[simp] theorem arm_zero (i) : s.arm i 0 = s.ρ := by simp [arm]
@[simp] theorem arm_one (i) : s.arm i 1 = s.β i := by simp [arm, b]

def height (i : Ray) (x : ℂ) : ℝ :=
  let v := x - s.ρ
  (v.re - 4 * |v.im - s.slope i * v.re|) / (s.b i).re

/-- Retract to the four arms by clipped heights on disjoint cones. -/
def tuck (x : ℂ) := s.ρ + ∑ i, min 1 (max 0 (s.height i x)) • s.b i

theorem continuous_tuck : Continuous s.tuck := by
  unfold tuck height
  fun_prop

namespace Good

variable {s} (h : s.Good)
include h

theorem unique {x i j} (hi : 0 < s.height i x) (hj : 0 < s.height j x) : i = j := by
  have wi := (div_pos_iff_of_pos_right (h.east i)).mp hi
  have wj := (div_pos_iff_of_pos_right (h.east j)).mp hj
  generalize (x-s.ρ).im = y, (x-s.ρ).re = z at wi wj
  have hz : 0 < z := by linarith [abs_nonneg (y - s.slope i * z)]
  by_contra w
  have := mul_le_mul_of_nonneg_right (h.gap w) hz.le
  rw [← abs_of_pos hz, ← abs_mul, abs_of_pos hz] at this
  rw [show (s.slope i - s.slope j)*z = (y-s.slope j*z) - (y-s.slope i*z) by ring] at this
  linarith [abs_sub (y-s.slope j*z) (y-s.slope i*z)]

theorem height_ax {a : ℝ} (ha : 0 ≤ a) (i v u) :
    s.height i (s.ρ + (a • v + u • s.b i)) = a * s.height i (s.ρ + v) + (u : ℝ) := by
  have sl : (s.b i).im = s.slope i * (s.b i).re := by
    rw [slope, div_mul_cancel₀ _ (h.east i).ne']
  simp [height, sl]
  rw [show a * v.im + u * (s.slope i * (s.b i).re) - _ =
    a * (v.im - s.slope i * v.re) by ring, abs_mul, abs_of_nonneg ha]
  field_simp [(h.east i).ne']
  ring

theorem height_arm (i u) : s.height i (s.arm i u) = u := by
  simpa [arm] using h.height_ax (a := 0) le_rfl i 0 u

theorem tuck_pos {x i} (hx : 0 < s.height i x) :
    s.tuck x = s.arm i (min 1 (s.height i x)) := by
  rw [tuck, Finset.sum_eq_single i, max_eq_right hx.le]
  · rfl
  · intro j _ hj
    have : s.height j x ≤ 0 := not_lt.mp fun w => hj (h.unique w hx)
    simp [max_eq_left this]
  · simp

omit h in
theorem tuck_neg {x} (hx : ∀ i, s.height i x ≤ 0) : s.tuck x = s.ρ := by
  simp [tuck, max_eq_left (hx _)]

theorem landed (x) : ∃ i u, u ∈ Icc 0 1 ∧ s.tuck x = s.arm i u := by
  by_cases hex : ∃ i, 0 < s.height i x
  · obtain ⟨i, w⟩ := hex
    exact ⟨_, _, ⟨le_min zero_le_one w.le, min_le_left ..⟩, h.tuck_pos w⟩
  push Not at hex
  exact ⟨default, 0, left_mem_Icc.mpr zero_le_one, by rw [tuck_neg hex, arm_zero]⟩

theorem retraction (i) {u} (hu : u ∈ Icc 0 1) : s.tuck (s.arm i u) = s.arm i u := by
  rcases hu.1.eq_or_lt with rfl|pos
  · rw [arm_zero]
    exact tuck_neg fun _ => by simp [height]
  rw [h.tuck_pos (i := i) (by rwa [h.height_arm]), h.height_arm, min_eq_right hu.2]

theorem root_fixed (j) : s.tuck (s.root j) = s.root j := by
  cases j with
  | none => simpa [root] using h.retraction default (left_mem_Icc.mpr zero_le_one)
  | some i => simpa [root] using h.retraction i (right_mem_Icc.mpr zero_le_one)

theorem sunny {a : ℝ} (ha : a ∈ Icc 0 1) (x) :
    s.tuck (a • x + (1-a) • s.tuck x) = s.tuck x := by
  have scale i u :
      s.height i (a • x + (1-a) • s.arm i u) =
      a * s.height i x + (1-a)*u := by
    rw [show a • x + (1-a) • s.arm i u =
      s.ρ + (a • (x-s.ρ) + ((1-a)*u) • s.b i) by unfold arm; module]
    rw [h.height_ax ha.1, add_sub_cancel]
  by_cases hex : ∃ i, 0 < s.height i x
  · obtain ⟨i, w⟩ := hex
    let u := min 1 (s.height i x)
    have p : 0 < u := lt_min zero_lt_one w
    have l : u ≤ a * s.height i x + (1-a)*u := by
      linarith [mul_le_mul_of_nonneg_left (min_le_right 1 (s.height i x)) ha.1]
    rw [h.tuck_pos w, h.tuck_pos (i := i) (by rw [scale]; exact p.trans_le l), scale]
    congr 1
    grind
  push Not at hex
  rw [tuck_neg hex]
  apply tuck_neg
  intro i
  rw [← s.arm_zero i, scale, mul_zero, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos ha.1 (hex i)

end Good
end Fan

/-- If ratio on the cut, segment meets zero. -/
theorem crosses {a c : ℂ} (ha : a ≠ 0) (r : c/a ∉ Complex.slitPlane) :
    ∃ t ∈ Ico (0:ℝ) 1, t • a + (1-t) • c = 0 := by
  obtain ⟨n, z⟩ := not_or.mp r
  let k := (c/a).re
  have hk : k ≤ 0 := not_lt.mp n
  have e : c/a = (k : ℂ) := Complex.ext rfl (not_ne_iff.mp z)
  have w : 0 < 1-k := by linarith
  refine ⟨-k / (1-k), ⟨div_nonneg (neg_nonneg.mpr hk) w.le, (div_lt_one w).mpr (by linarith)⟩, ?_⟩
  have tt : c = k • a := (div_eq_iff ha).mp e
  rw [tt, smul_smul, ← add_smul, show -k/(1-k) + (1- -k/(1-k))*k=0 by field_simp; ring, zero_smul]

namespace Fan

variable (s : Fan)

def slide (a : ℝ) (x : ℂ) := a • x + (1-a) • s.tuck x

def move (a : ℝ) (p : Cpt ℂ) :=
  p.y * ∏ j, ((s.slide a p.x - s.root j)/(p.x - s.root j)).sqrt

namespace Good

variable {s} (h : s.Good)
include h

omit h in
theorem slide_fixed {x} (e : s.tuck x = x) (a) : s.slide a x = x := by
  simp [slide, e]; ring

/-- Lift the retraction homotopy through the branched cover. -/
def retract (a : ℝ) (p : Cpt ℂ) : Cpt ℂ :=
  ⟨s.slide a p.x, s.move a p, by
    rw [move, mul_pow, p.eqn, h.eval, h.eval, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [csq]
    by_cases e : p.x = s.root j
    · rw [e, slide_fixed (h.root_fixed j)]; simp
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr e)]⟩

theorem root_zero (j) : (quintic ℂ).eval (s.root j) = 0 := by
  rw [h.eval]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem avoids {p : Cpt ℂ} (ne : p.y ≠ 0) (j) : p.x ≠ s.root j := fun e =>
  pow_ne_zero 2 ne (by rw [p.eqn, e, h.root_zero])

theorem retract_fixed {a p} (e : s.slide a p.x = p.x) : h.retract a p = p := by
  refine Cpt.ext e ?_
  dsimp [retract, move]
  by_cases k : p.y = 0
  · simp [k]
  simp [e, div_self (sub_ne_zero.mpr (h.avoids k _))]

theorem retract_one (p) : h.retract 1 p = p := h.retract_fixed (by simp [slide])

theorem retract_arm {i u p} (hu : u ∈ Icc 0 1) (e : p.x = s.arm i u) (a) : h.retract a p = p :=
  h.retract_fixed (slide_fixed (by rw [e, h.retraction i hu]) a)

/-- On each fibre of the retraction the segment cannot get past a root. -/
theorem safe {a x j} (ha : a ∈ Icc (0:ℝ) 1) (nx : x ≠ s.root j)
    (ns : s.slide a x ≠ s.root j) :
    (s.slide a x - s.root j)/(x - s.root j) ∈ Complex.slitPlane := by
  by_contra bad
  obtain ⟨t, ht, e⟩ := crosses (sub_ne_zero.mpr nx) bad
  have pos : 0 < t := ht.1.lt_of_ne (by rintro rfl; simp [sub_ne_zero.mpr ns] at e)
  let k := t + (1-t)*a
  have kp : 0 < k := add_pos_of_pos_of_nonneg pos (mul_nonneg (sub_nonneg.mpr ht.2.le) ha.1)
  have kl : k ≤ 1 := by
    unfold k
    nlinarith [ha.2, ht.2]
  have eq : k • x + (1-k) • s.tuck x = s.root j := by
    unfold k
    unfold slide at e
    rw [← sub_eq_zero, ← e]
    module
  have w := h.sunny ⟨kp.le, kl⟩ x
  rw [eq, h.root_fixed] at w
  rw [← w, sub_smul, one_smul] at eq
  exact smul_ne_zero kp.ne' (sub_ne_zero.mpr nx) (by rw [smul_sub]; linear_combination eq)

open Topology

theorem continuous_retract :
    Continuous (fun q : unitInterval × Cpt ℂ => h.retract q.1 q.2) := by
  let f (q : unitInterval × Cpt ℂ) := h.retract q.1 q.2
  have fx : Continuous fun q => (f q).x := by
    have := cx
    have := s.continuous_tuck
    dsimp [f, retract, slide]
    fun_prop
  have fn : Continuous fun q => ‖(f q).y‖ := by
    refine (((quintic ℂ).continuous.comp fx).norm.sqrt).congr fun q => ?_
    rw [Function.comp_apply, ← (f q).eqn, norm_pow, Real.sqrt_sq (by positivity)]
  apply embedXY.continuous_iff.mpr
  change Continuous (fun q => ((f q).x, (f q).y))
  refine fx.prodMk (continuous_iff_continuousAt.mpr fun q => ?_)
  by_cases zero : (f q).y = 0
  · have := fn.continuousAt (x := q)
    simpa [ContinuousAt, zero, tendsto_zero_iff_norm_tendsto_zero] using this
  have ne : q.2.y ≠ 0 := fun z => zero (by simp [f, retract, move, z])
  dsimp [f, retract, move]
  apply (cy.comp continuous_snd).continuousAt.mul
  refine tendsto_finsetProd _ fun j _ => ?_
  have r := h.safe q.1.prop (h.avoids ne j) (h.avoids zero j)
  exact (Complex.hasDerivAt_sqrt r).continuousAt.tendsto.comp
    ((fx.continuousAt.sub (continuousAt_const (y := s.root j))).div
      ((cx.comp continuous_snd).continuousAt.sub continuousAt_const)
      (sub_ne_zero.mpr (h.avoids ne j)))

theorem arm_eq {i j u v} (hu : 0 ≤ u) (hv : 0 ≤ v) (e : s.arm i u = s.arm j v) :
    u = v ∧ (i = j ∨ u = 0) := by
  have inj (i) : Function.Injective (s.arm i) := (show Function.LeftInverse _ _ from
    h.height_arm i).injective
  rcases hu.eq_or_lt with rfl|hu
  · exact ⟨inj j (by rw [← e, arm_zero, arm_zero]), Or.inr rfl⟩
  rcases hv.eq_or_lt with rfl|hv
  · exact False.elim (hu.ne' (inj i (by rw [e, arm_zero, arm_zero])))
  obtain rfl : i = j := h.unique (x := s.arm i u) (by rwa [h.height_arm])
    (by rw [e, h.height_arm]; exact hv)
  exact ⟨inj i e, Or.inl rfl⟩

theorem arm_nonzero {p : Cpt ℂ} {i u} (hu : u ∈ Ioo 0 1) (e : p.x = s.arm i u) : p.y ≠ 0 := by
  suffices p.y ^ 2 ≠ 0 from fun e => this (by simp [e])
  rw [p.eqn, e, h.eval]
  rw [Finset.prod_ne_zero_iff]
  rintro (_|j) _
  · rw [root, ← s.arm_zero i]
    exact sub_ne_zero.mpr fun k => hu.1.ne' (h.arm_eq hu.1.le le_rfl k).1
  · rw [root, ← s.arm_one j]
    exact sub_ne_zero.mpr fun k => hu.2.ne (h.arm_eq hu.1.le zero_le_one k).1

end Good
end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

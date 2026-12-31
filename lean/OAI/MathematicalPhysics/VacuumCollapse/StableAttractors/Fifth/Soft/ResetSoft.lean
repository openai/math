module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import Mathlib.Analysis.Complex.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCollision

/-!
# Detector polarization test

The soft factor in the detector reading (Bus.6), in abstract gate Minkowski
coordinates. We test rank with probing covector along the positive third
spatial axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

/-- Contraction against a ray tangent. -/
def stress (p : X 4) (H : Ten ℂ) : ℂ :=
  ∑ i, ∑ j, (p i : ℂ) * p j * unpack H i j

/-- One leg in the soft factor. -/
def leg (k p : X 4) (H : Ten ℂ) : ℂ :=
  stress p H / dotProduct k p

/-- Row soft factor. The third ray is conjugated, the fourth outgoing. -/
def row (k : X 4) (p : Fin 4 → X 4) (H : Ten ℂ) : ℂ :=
  leg k (p 0) H + leg k (p 1) H - leg k (p 2) H - leg k (p 3) H

/-- Reference probing covector. -/
def pole : X 4 := ![-1, 0, 0, 1]

/-- Plus and cross polarizations for pole. -/
def basis (b : Bool) : Ten ℂ :=
  if b then (Pi.single s(1, 2) 1) else (Pi.single s(1, 1) 1 - Pi.single s(2, 2) 1)

/-- Two-by-two determinant of probe responses to basis polarizations. -/
def det (k : X 4) (p : Bool → Fin 4 → X 4) : ℂ :=
  row k (p false) (basis false) * row k (p true) (basis true) -
    row k (p false) (basis true) * row k (p true) (basis false)

/-- Both rows noncharacteristic with full polarization rank, at pole. -/
def Good (p : Bool → Fin 4 → X 4) : Prop :=
  (∀ i j, dotProduct pole (p i j) ≠ 0) ∧ det pole p ≠ 0

lemma row_add (k : X 4) (p : Fin 4 → X 4) (H H' : Ten ℂ) :
    row k p (H + H') = row k p H + row k p H' := by
  have h (x : X 4) : leg k x (H + H') = leg k x H + leg k x H' := by
    simp only [leg, stress, unpack, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  simp only [row, h]
  abel

lemma row_smul (k : X 4) (p : Fin 4 → X 4) (z : ℂ) (H : Ten ℂ) :
    row k p (z • H) = z * row k p H := by
  have h (x : X 4) : leg k x (z • H) = z * leg k x H := by
    simp only [leg, ← mul_div_assoc, stress, unpack, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..
  simp only [row, h, mul_sub, mul_add]

/-- Cancellation on principal pure gauge. -/
lemma row_gauge {k : X 4} {p : Fin 4 → X 4} (hres : p 0 + p 1 = p 2 + p 3)
    (hk : ∀ i, dotProduct k (p i) ≠ 0) (b : Four ℂ)
    {H : Ten ℂ} (hH : ∀ i j, unpack H i j = k i * b j + k j * b i) :
    row k p H = 0 := by
  let f (x : X 4) : ℂ := ∑ i, (x i : ℂ) * b i
  have hadd (x y : X 4) : f (x + y) = f x + f y := by
    simp only [f, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  have h (i : Fin 4) : leg k (p i) H = f (p i) + f (p i) := by
    rw [leg, div_eq_iff (Complex.ofReal_ne_zero.mpr (hk i)), add_mul]
    conv => rhs; lhs; rw [mul_comm]
    simp only [stress, hH, f, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => by ring
  rw [row, h, h, h, h]
  have hr := congrArg f hres
  rw [hadd, hadd] at hr
  linear_combination 2 * hr

lemma stress_basis (x : X 4) (b : Bool) :
    stress x (basis b) = if b then 2 * (x 1 : ℂ) * x 2
      else (x 1 : ℂ)^2 - (x 2 : ℂ)^2 := by
  cases b <;>
    simp [stress, basis, unpack, Fin.sum_univ_four, Pi.single_apply] <;> ring

lemma row_continuousAt {X : Type*} [TopologicalSpace X] {k : X → StableAttractors.X 4}
    {p : X → Fin 4 → StableAttractors.X 4} {x : X}
    (hk : Continuous k) (hp : Continuous p)
    (hne : ∀ i, dotProduct (k x) (p x i) ≠ 0) (H : Ten ℂ) :
    ContinuousAt (fun y => row (k y) (p y) H) x := by
  have h (i : Fin 4) : ContinuousAt (fun y => leg (k y) (p y i) H) x := by
    unfold leg
    apply ContinuousAt.div
    · unfold stress
      apply Continuous.continuousAt; fun_prop
    · unfold dotProduct
      apply Continuous.continuousAt; fun_prop
    · exact Complex.ofReal_ne_zero.mpr (hne i)
  exact (((h 0).add (h 1)).sub (h 2)).sub (h 3)

lemma Good.isOpen : IsOpen {p | Good p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  apply Filter.Eventually.and
  · simp only [Filter.eventually_all]
    intro i j
    exact (show ContinuousAt (fun p => dotProduct pole (p i j)) p by
      unfold dotProduct; apply Continuous.continuousAt; fun_prop).eventually_ne (hp.1 i j)
  · apply ContinuousAt.eventually_ne _ hp.2
    unfold det
    have h (i : Bool) (H : Ten ℂ) : ContinuousAt (fun p => row pole (p i) H) p :=
      row_continuousAt (X := Bool → Fin 4 → X 4) (x := p) (k := fun _ => pole)
        (p := fun q => q i) continuous_const (continuous_apply i) (hp.1 i) H
    exact ((h ..).mul (h ..)).sub ((h ..).mul (h ..))

lemma row_scale (k : X 4) (p : Fin 4 → X 4) (H : Ten ℂ) (r : ℝ) :
    row (r • k) p H = row k p H / r := by
  have h (x : X 4) : leg (r • k) x H = leg k x H / r := by
    simp only [leg, smul_dotProduct, smul_eq_mul, Complex.ofReal_mul]
    rw [div_div, mul_comm]
  simp only [row, h, add_div, sub_div]

/-- All four rays for a cubic row, output last. -/
def rays (c : Collision 3) : Fin 4 → X 4 :=
  ![(c.leaf 0).ray, (c.leaf 1).ray, (c.leaf 2).ray, c.out.ray]

/-- Row key for pair template. -/
def key (b : Bool) : Addr := if b then [1] else [0]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Soft

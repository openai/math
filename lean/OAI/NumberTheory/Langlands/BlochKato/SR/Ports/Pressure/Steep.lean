module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Final-pressure correction

Modify any campaign pressure correction by:
* add an increasing bounded ramp, to prevent the heat optimizer
  hitting zero;
* average forward over one unit (differentiability along heat).

Both preserve the `credit` rate.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Ports.Pressure

open Set
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Ground} {p : Ports ι G}
variable {K π : ℝ} (P : p.Pressure K π)

lemma smooth {x : G.X} (Kpos : 0 ≤ K) : ContinuousOn (P.corr x) (Ici 0) := by
  apply LipschitzOnWith.continuousOn (K := ⟨K,Kpos⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [Real.dist_eq, Real.dist_eq]
  simpa only [dist_self,zero_add] using! P.lip x x hz hy

variable (D n : ℝ)

/-- Raw correction, with ramp. -/
@[expose] public def raw (x : G.X) (L : ℝ) : ℝ :=
  P.corr x L - D * max (n-L) 0

/-- Smooth version, before centering constant. -/
@[expose] public def blur (x : G.X) (L : ℝ) : ℝ :=
  ∫ t : ℝ in 0..1, P.raw D n x (L+t)

variable {D n} {L M : ℝ}

include P

lemma raw_cont (hK : 0 ≤ K) (x : G.X) :
    ContinuousOn (P.raw D n x) (Ici 0) :=
  (P.smooth hK).sub (by fun_prop)

lemma raw_lip (hd : 0 ≤ D) (x y : G.X) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    P.raw D n y M - P.raw D n x L ≤ (K + D) * (dist y x + |M-L|) := by
  have h : max (n-L) 0 ≤ max (n-M) 0 + |M-L| := by
    apply max_le
    · linear_combination le_max_left (n-M) 0 + le_abs_self (M-L)
    exact add_nonneg (le_max_right ..) (abs_nonneg _)
  unfold raw
  linear_combination (abs_le.mp (P.lip x y hL hM)).2 + D*h + D*(dist_nonneg (x := y) (y := x))

open _root_.MeasureTheory
lemma int (hK : 0 ≤ K) (x : G.X) (hL : 0 ≤ L) :
    IntervalIntegrable (fun t ↦ P.raw D n x (L+t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (P.raw_cont hK x).comp' (by fun_prop)
    (fun _ ht => add_nonneg hL ht.1)

open intervalIntegral

lemma grad (hK : 0 ≤ K) (x : G.X) (hL : 0 < L) :
    HasDerivAt (P.blur D n x) (P.raw D n x (L+1) - P.raw D n x L) L := by
  let f := P.raw D n x
  have hc : ContinuousOn f (Ici 0) := P.raw_cont hK x
  let a (z) := ∫ t in 0..z, f t
  have hi {z} (hz : 0 < z) : IntervalIntegrable f volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.le]
    exact hc.mono Icc_subset_Ici_self
  have hd {z} (hz : 0 < z) : HasDerivAt a (f z) z :=
    integral_hasDerivAt_right (hi hz)
      ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi z hz)
      (hc.continuousAt (Ici_mem_nhds hz))
  have hd' : HasDerivAt (fun t ↦ a (t+1)) (f (L+1)) L := by
    simpa using! (hd (add_pos hL zero_lt_one)).comp L ((hasDerivAt_id' L).add_const 1)
  refine (hd'.sub (hd hL)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hL] with z hz
  rw [blur, integral_comp_add_left, add_zero]
  exact (integral_interval_sub_left (hi (add_pos hz zero_lt_one)) (hi hz)).symm

omit P in
private lemma avg_mono {f g : ℝ → ℝ} {C : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ t ∈ Icc 0 1, f t - g t ≤ C) :
    (∫ t in 0..1, f t) - (∫ t in 0..1, g t) ≤ C := by
  rw [← intervalIntegral.integral_sub hf hg]
  exact (integral_mono_on zero_le_one (hf.sub hg) intervalIntegrable_const h).trans (by simp)

lemma blur_lip (hK : 0 ≤ K) (hd : 0 ≤ D) (x y : G.X) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    P.blur D n y M - P.blur D n x L ≤ (K + D) * (dist y x + |M-L|) := by
  refine avg_mono (P.int hK y hM) (P.int hK x hL) ?_
  intro t ht
  simpa only [add_sub_add_right_eq_sub] using
    P.raw_lip (n := n) hd x y (add_nonneg hL ht.1) (add_nonneg hM ht.1)

public lemma close (hK : 0 ≤ K) (hd : 0 ≤ D) (x : G.X) (hL : 0 ≤ L) :
    |P.blur D n x L - P.raw D n x L| ≤ K + D := by
  let a := P.raw D n x L
  have h : (∫ _ : ℝ in 0..1, a) = a := by simp
  change |P.blur D n x L - a| ≤ _
  rw [← h]
  apply abs_sub_le_iff.mpr
  constructor
  · refine avg_mono (P.int hK x hL) intervalIntegrable_const ?_
    intro t ht
    apply (P.raw_lip hd x x hL (add_nonneg hL ht.1)).trans
    rw [dist_self, zero_add, add_sub_cancel_left, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (add_nonneg hK hd) ht.2
  · refine avg_mono intervalIntegrable_const (P.int hK x hL) ?_
    intro t ht
    apply (P.raw_lip hd x x (add_nonneg hL ht.1) hL).trans
    rw [dist_self, zero_add, abs_sub_comm, add_sub_cancel_left, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (add_nonneg hK hd) ht.2

lemma blur_credit (hK : 0 ≤ K) (hd : 0 ≤ D) (x y : G.X) (hL : 0 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    P.blur D n x L - P.blur D n y (L+δ/2) ≤ dist y x ^ 2 / δ - π/4 * δ := by
  refine avg_mono (P.int hK x hL) (P.int hK y (by positivity)) ?_
  intro t ht
  unfold raw
  rw [add_right_comm L]
  have h : max (n-(L+t+δ/2)) 0 ≤ max (n-(L+t)) 0 := max_le_max (by linarith) le_rfl
  linear_combination P.credit x y (add_nonneg hL ht.1) hδ + D * h

/-- Ramp-smoothed pressure. -/
@[expose] public def steep (hK : 0 ≤ K) (hd : 0 ≤ D) (n : ℝ) : p.Pressure (K+D) π where
  corr x L := P.blur D n x L - P.blur D n G.o 0
  init := sub_self _
  lip x y _ _ hL hM := by
    rw [sub_sub_sub_cancel_right]
    apply abs_sub_le_iff.mpr
    refine ⟨P.blur_lip hK hd x y hL hM, ?_⟩
    rw [dist_comm,abs_sub_comm]
    exact P.blur_lip hK hd y x hM hL
  credit x y _ _ hL hδ := by
    linear_combination P.blur_credit (n := n) hK hd x y hL hδ
  upper {B ε} hB he := by
    obtain ⟨C,hC⟩ := P.upper hB he
    refine ⟨C + (K + D) - P.blur D n G.o 0, ?_⟩
    intro x L t hL ht ht'
    have h := (abs_le.mp (P.close (n := n) hK hd x hL)).2
    unfold raw at h
    linear_combination hC x hL ht ht' + h + D * le_max_right (n-L) 0

public theorem steep_deriv (hK : 0 ≤ K) (hd : 0 ≤ D) (n : ℝ) (x : G.X) (hL : 0 < L) :
    HasDerivAt ((P.steep hK hd n).corr x) (P.raw D n x (L+1) - P.raw D n x L) L :=
  (P.grad hK x hL).sub_const _

end OAI.NumberTheory.Langlands.BlochKato.SR.Ports.Pressure

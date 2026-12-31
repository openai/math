module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
public import OAI.Probability.Langlands.Call
import OAI.Probability.Langlands.CallPair
import OAI.Geometry.Langlands.ClosedMidpointInduction

/-!
# Displacement law at a state

Finite measure in total units. Constructed from the call/put pair, directly on lattices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsState

open Geometry.Langlands Probability.Langlands

open scoped Ac

variable {R : Arith} {v : R.Place} {f : R.C → ℝ} (hf : v.IsState f)
variable {A : R.Bundle}

open _root_.MeasureTheory Set

def call (_hf : v.IsState f) (x y : v.Lat A) (t : ℝ) : ℝ :=
  stateValue f y - stateValue f (BT.shift x t ⊓ y)

variable (x y : v.Lat A)

theorem call_antitone : Antitone (hf.call x y) :=
  fun _ _ h => sub_le_sub_left (hf.value_mono (inf_le_inf (shift_mono (le_refl x) h) (le_refl y))) _

theorem call_nonneg (t : ℝ) : 0 ≤ hf.call x y t :=
  sub_nonneg.mpr (hf.value_mono inf_le_right)

theorem call_parity (t : ℝ) :
    hf.call x y t - hf.call y x (-t) = stateValue f y - stateValue f x - A.rank * t := by
  rw [call, call]
  have h := hf.value_shift (BT.shift y (-t) ⊓ x) t
  rw [shift_inf, shift_shift, neg_add_cancel, shift_zero, inf_comm y] at h
  rw [h]; ring

theorem call_continuous : Continuous (hf.call x y) := by
  have aux (s t : ℝ) (h : s ≤ t) :
      dist (hf.call x y s) (hf.call x y t) ≤ A.rank * dist s t := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf.call_antitone x y h)),
      dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    have k := hf.call_antitone y x (neg_le_neg h)
    linear_combination hf.call_parity x y s - hf.call_parity x y t + k
  refine (LipschitzWith.of_dist_le_mul (K := ⟨A.rank, R.rank_nonneg _⟩) ?_).continuous
  intro s t
  rcases le_total s t with h | h
  · exact aux s t h
  rw [dist_comm, dist_comm s t]
  exact aux t s h

private theorem call_mid (s a : ℝ) (ha : 0 ≤ a) :
    hf.call x y (s + a) ≤ (hf.call x y s + hf.call x y (s + a + a)) / 2 := by
  let z (t : ℝ) := BT.shift x t ⊓ y
  have mono : Monotone z := fun _ _ h => inf_le_inf (shift_mono (le_refl x) h) (le_refl y)
  have h1 : BT.shift (z s) a ⊔ z (s + a + a) ≤ BT.shift (z (s + a)) a := by
    refine sup_le (shift_mono (mono (le_add_of_nonneg_right ha)) le_rfl) ?_
    unfold z
    rw [shift_inf, shift_shift]
    exact inf_le_inf le_rfl (le_shift _ ha)
  have h2 : BT.shift (z s) a ⊓ z (s + a + a) ≤ z (s + a) := by
    unfold z
    rw [shift_inf, shift_shift]
    exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have h := add_le_add (hf.value_mono h1) (hf.value_mono h2)
  rw [hf.value_modular, hf.value_shift, hf.value_shift] at h
  unfold call
  unfold z at h
  linear_combination h / 2

theorem call_convex : ConvexOn ℝ univ (hf.call x y) := by
  have aux (s t : ℝ) (h : s ≤ t) :
      hf.call x y ((s + t) / 2) ≤ (hf.call x y s + hf.call x y t) / 2 := by
    have k := hf.call_mid x y s ((t - s) / 2) (by linarith)
    rwa [show s + (t - s) / 2 + (t - s) / 2 = t by ring, show s + (t - s) / 2 = (s + t) / 2 by ring] at k
  apply convexOn_univ_of_mid (hf.call_continuous x y)
  intro s t
  rcases le_total s t with h | h
  · exact aux s t h
  simpa only [add_comm] using aux t s h

theorem call_eq_zero {t : ℝ} (h : y ≤ BT.shift x t) : hf.call x y t = 0 := by
  rw [call, inf_eq_right.mpr h, sub_self]

theorem call_integrable : IntegrableOn (hf.call x y) (Ioi 0) := by
  obtain ⟨_, t, _, ht⟩ := x.near_pair y
  change y ≤ BT.shift x t at ht
  have hz : IntegrableOn (hf.call x y) (Ioi t) :=
    (integrableOn_zero ..).congr_fun (fun _ h => (hf.call_eq_zero x y
      (ht.trans (shift_mono le_rfl (le_of_lt h)))).symm) measurableSet_Ioi
  refine (((hf.call_continuous x y).integrableOn_Icc (μ := volume)
    (a := 0) (b := t)).union hz).mono_set ?_
  intro r h
  exact (le_or_gt r t).imp (fun k => ⟨le_of_lt h, k⟩) id

theorem disp_exists :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.real univ = A.rank ∧
      MemLp id 2 μ ∧ (∫ t, t ∂μ) = stateValue f y - stateValue f x ∧
      callPayoff μ = hf.call x y ∧ callPayoff (μ.map Neg.neg) = hf.call y x :=
  exists_callPayoff_pair (hf.call_convex ..) (hf.call_convex ..)
    (hf.call_nonneg x y) (hf.call_nonneg y x)
    (hf.call_integrable ..) (hf.call_integrable ..) (hf.call_parity x y)

/-- Relative displacement at a state. -/
def disp : Measure ℝ := (hf.disp_exists x y).choose

instance : IsFiniteMeasure (hf.disp x y) := (hf.disp_exists x y).choose_spec.1

@[simp] theorem disp_univ : (hf.disp x y).real univ = A.rank :=
  (hf.disp_exists x y).choose_spec.2.1

theorem memLp_disp : MemLp id 2 (hf.disp x y) :=
  (hf.disp_exists x y).choose_spec.2.2.1

theorem integrable_disp : Integrable id (hf.disp x y) :=
  (hf.memLp_disp x y).integrable (by norm_num)

theorem integral_disp :
    (∫ t, t ∂(hf.disp x y)) = stateValue f y - stateValue f x :=
  (hf.disp_exists x y).choose_spec.2.2.2.1

theorem call_disp (t : ℝ) : callPayoff (hf.disp x y) t = hf.call x y t :=
  congrFun (hf.disp_exists x y).choose_spec.2.2.2.2.1 t

theorem disp_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    (h : ∀ t, callPayoff μ t = hf.call x y t) : hf.disp x y = μ :=
  measure_ext_of_callPayoff (hf.integrable_disp ..) hi
    (fun t => (hf.call_disp ..).trans (h t).symm)

theorem map_neg_disp : (hf.disp x y).map Neg.neg = hf.disp y x :=
  (hf.disp_eq y x (integrable_id_map_neg (hf.integrable_disp ..))
    (congrFun (hf.disp_exists x y).choose_spec.2.2.2.2.2)).symm

theorem ae_disp_le {t : ℝ} (h : y ≤ BT.shift x t) : ∀ᵐ r ∂(hf.disp x y), r ≤ t := by
  have m := (hf.call_disp x y t).trans (hf.call_eq_zero x y h)
  unfold callPayoff at m
  rw [integral_eq_zero_iff_of_nonneg (f := fun r => max (r - t) 0)
    (fun _ => le_max_right ..)
    (integrable_hinge (hf.integrable_disp ..) _)] at m
  simpa [Filter.EventuallyEq] using m

theorem le_ae_disp {t : ℝ} (h : BT.shift x t ≤ y) : ∀ᵐ r ∂(hf.disp x y), t ≤ r := by
  rw [shift_le_iff] at h
  rw [← hf.map_neg_disp, ae_map_iff measurable_neg.aemeasurable measurableSet_Ici]
  exact (hf.ae_disp_le y x h).mono fun r hr => by linarith

theorem ae_disp_nonneg (h : x ≤ y) : ∀ᵐ r ∂(hf.disp x y), 0 ≤ r :=
  hf.le_ae_disp x y (by simpa)

theorem exists_bounds_disp :
    ∃ a b : ℝ, ∀ {f : R.C → ℝ} (hf : v.IsState f),
      ∀ᵐ t ∂(hf.disp x y), t ∈ Set.Icc a b :=
  let ⟨a, b, ha, hb⟩ := x.near_pair y
  ⟨a, b, fun h => (h.le_ae_disp x y ha).and (h.ae_disp_le x y hb)⟩

theorem continuous_call_disp (t : ℝ) :
    Continuous fun p : {f // v.IsState f} => callPayoff (p.property.disp x y) t := by
  simp_rw [call_disp, call]
  exact ((continuous_stateValue y).sub (continuous_stateValue _)).comp continuous_subtype_val

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsState

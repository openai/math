module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Data
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Sensor geometry

Continuity and exposure: finite contact mass, even above the record
profile up to a small slack. Stability under vertical motions of
the profile (raising/lowering all intercepts).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal

section
variable {I : Type} [Finite I] [Nonempty I]

lemma continuous_sup {T : Type} [TopologicalSpace T] {f : I → T → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ⨆ i, f i x) := by
  let := Fintype.ofFinite I
  have h : Finset.univ.sup' Finset.univ_nonempty f = fun x => ⨆ i, f i x := by
    ext x
    rw [Finset.sup'_apply]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ =>
      le_ciSup (Finite.bddAbove_range (fun i => f i x)) i)
      (ciSup_le fun i => Finset.le_sup' (fun i => f i x) (Finset.mem_univ i))
  rw [← h]; exact Continuous.finset_sup' _ (fun _ _ => hf _)

lemma continuous_inf {T : Type} [TopologicalSpace T] {f : I → T → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ⨅ i, f i x) := by
  let := Fintype.ofFinite I
  have h : Finset.univ.inf' Finset.univ_nonempty f = fun x => ⨅ i, f i x := by
    ext x
    rw [Finset.inf'_apply]
    exact le_antisymm (le_ciInf fun i => Finset.inf'_le _ (Finset.mem_univ i))
      (Finset.le_inf' _ _ fun i _ => ciInf_le (Finite.bddBelow_range _) i)
  rw [← h]; exact Continuous.finset_inf' _ (fun _ _ => hf _)

lemma sup_add (f : I → ℝ) (x : ℝ) : (⨆ i, f i) + x = ⨆ i, f i + x :=
  Monotone.map_ciSup_of_continuousAt (f := (· + x)) (by fun_prop) (fun _ _ => by simp)
    (Finite.bddAbove_range _)

lemma inf_add (f : I → ℝ) (x : ℝ) : (⨅ i, f i) + x = ⨅ i, f i + x :=
  Monotone.map_ciInf_of_continuousAt (f := (· + x)) (by fun_prop) (fun _ _ => by simp)
    (Finite.bddBelow_range _)

end

namespace Model

variable {I J W : Type} (m : Model I J W)

lemma f_le (i q) : m.f i q ≤ m.head i q := min_le_left ..

/-- Exposure set at margin. -/
def contact (i : I) (d : ℝ) : Set Plane :=
  {q | m.g q ≤ m.f i q + d}

/-- Aperture set at margin. -/
def aperture (i : I) (d : ℝ) : Set Plane :=
  {q | m.g q ≤ m.head i q + d}

lemma contact_subset (i d) : m.contact i d ⊆ m.aperture i d :=
  fun q h => (show m.g q ≤ m.f i q + d from h).trans (add_le_add_left (m.f_le i q) d)

lemma continuous_head (i) : Continuous (m.head i) := by unfold head; fun_prop

variable [Finite W]

lemma le_g (j q) : ⟪m.w j,q⟫ ≤ m.g q :=
  le_ciSup (Finite.bddAbove_range (fun i => ⟪m.w i, q⟫)) j

variable {m} in
lemma Valid.g_nonneg (hm : m.Valid) (q) : 0 ≤ m.g q := by
  obtain ⟨j,h⟩ := hm.zero_mem
  simpa [h] using m.le_g j q

variable [Nonempty W]

lemma continuous_g : Continuous m.g := continuous_sup (f := fun i q => ⟪m.w i, q⟫) (by fun_prop)

lemma continuous_clause (i j) : Continuous (m.clause i j) :=
  continuous_sup (f := fun k q => ⟪(m.side i j k).1,q⟫ + (m.side i j k).2) (by fun_prop)

lemma closed_aperture (i d) : IsClosed (m.aperture i d) :=
  isClosed_le m.continuous_g ((m.continuous_head i).add continuous_const)

lemma measurableSet_aperture (i d) : MeasurableSet (m.aperture i d) :=
  (m.closed_aperture i d).measurableSet

lemma aperture_lt {i d} (h : m.h i + d < 0) : Λ Plane (m.aperture i d) < ⊤ := by
  apply Λ_lt_top
  rw [(m.closed_aperture ..).closure_eq]
  change ¬ m.g 0 ≤ _
  simpa [g,head] using h

lemma contact_lt {i d} (h : m.h i + d < 0) : Λ Plane (m.contact i d) < ⊤ :=
  (measure_mono (m.contact_subset ..)).trans_lt (m.aperture_lt h)

variable [Finite J] [Nonempty J]

lemma continuous_f (i) : Continuous (m.f i) :=
  (m.continuous_head i).min (continuous_inf (m.continuous_clause i))

lemma measurableSet_contact (i d) : MeasurableSet (m.contact i d) :=
  (isClosed_le m.continuous_g ((m.continuous_f i).add continuous_const)).measurableSet

variable {m}

lemma Valid.tendsto_contact (hm : m.Valid) (i) :
    Tendsto (fun d => (Λ Plane).real (m.contact i d)) (𝓝[≥] 0) (𝓝 (m.exposure i)) := by
  have h0 := hm.h_neg i
  have e : m.exposure i = (Λ Plane).real (m.contact i 0) := by simp [exposure,contact]
  obtain ⟨r,h1,h2⟩ := exists_between (neg_pos.mpr h0)
  rw [e]
  refine (ENNReal.tendsto_toReal (m.contact_lt (by simpa using h0)).ne).comp ?_
  refine tendsto_measure_of_tendsto_indicator _ (m.measurableSet_contact i)
    (m.measurableSet_contact i r) (m.contact_lt (by linarith)).ne ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h1)] with d hd q hq
    exact (show m.g q ≤ m.f i q + d from hq).trans (add_le_add_right hd.le _)
  intro q
  simp only [contact, Set.mem_ofPred_eq, add_zero]
  rcases le_or_gt (m.g q) (m.f i q) with h|h
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact iff_of_true (h.trans (le_add_of_nonneg_right hd)) h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr h))] with d hd
  exact iff_of_false (not_le.mpr (by linarith)) h.not_ge

end Model

namespace Model

variable {I J W : Type} (m : Model I J W)

/-- Raise all intercepts of each sensor by the given amount. -/
def raise (v : I → ℝ) : Model I J W :=
  { m with
    h := fun i => m.h i + v i
    side := fun i j k => ((m.side i j k).1, (m.side i j k).2 + v i) }

variable [Finite W] [Nonempty W]

lemma raise_clause (v i j q) : (m.raise v).clause i j q = m.clause i j q + v i := by
  simp only [raise, clause, sup_add, add_assoc]

variable [Finite J] [Nonempty J]

lemma raise_f (v i q) : (m.raise v).f i q = m.f i q + v i := by
  simp only [f, raise_clause, head]
  rw [← min_add_add_right, inf_add]
  simp [raise, add_assoc]

variable {m}

lemma Valid.raise (hm : m.Valid) {v} (h : ∀ i, m.h i + v i < 0) :
    (m.raise v).Valid where
  zero_mem := hm.zero_mem
  h_neg := h
  excess_lt i := by
    simp only [raise_f, show (m.raise v).g = m.g from rfl]
    let f (q) := ENNReal.ofReal (m.f i q - m.g q)
    refine (lintegral_mono (g := fun q => f q + (m.contact i (v i)).indicator
      (fun _ => ENNReal.ofReal (v i)) q) ?_).trans_lt ?_
    · intro q; simp only
      by_cases hq : q ∈ m.contact i (v i)
      · rw [Set.indicator_of_mem hq, add_sub_right_comm]
        exact ENNReal.ofReal_add_le
      · rw [ENNReal.ofReal_of_nonpos
          (sub_nonpos.mpr (not_le.mp (show ¬ m.g q ≤ m.f i q + v i from hq)).le)]
        exact zero_le
    rw [lintegral_add_left, lintegral_indicator (m.measurableSet_contact ..), setLIntegral_const]
    · exact ENNReal.add_lt_top.mpr ⟨hm.excess_lt i,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (m.contact_lt (h i))⟩
    exact ((m.continuous_f i).sub m.continuous_g).measurable.ennreal_ofReal

end Model
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

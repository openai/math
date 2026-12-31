module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Geometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Incremental sensor costs

A profile increment bound on top of the full record baseline, and
the consequent control by the exposure.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {L I J W : Type} [Finite L]

lemma State.gap_sum_bound {D : ProbeData} (s : State D L)
    (u : I → State D L) [Fintype I] :
    s.gap (⨆ i, u i) ≤ ∑ i, s.gap (u i) := by
  classical
  suffices ∀ t : Finset I, s.gap (⨆ i ∈ t, u i) ≤ ∑ i ∈ t, s.gap (u i) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [Finset.sum_insert h, Finset.iSup_insert]
    exact (gap_sup_increment ..).trans
      (add_le_add le_rfl ((gap_mono le_sup_left le_rfl).trans ih))

namespace PF.Wide

variable {N : Type} [Nontrivial N] [VerticalSystem]
variable [Fintype I] [Finite J] [Nonempty J] [Finite W] [Nonempty W]
variable {m : Model I J W}

omit [VerticalSystem] [Fintype I] in
lemma Model.isDepth (m : Model I J W) (t d : ℝ) (i : I) :
    IsDepth (fun q => t * m.f i q + d) :=
  (((continuous_const.mul (m.continuous_f i)).add continuous_const).max continuous_const).lowerSemicontinuous

variable [TestAPI]

-- Cost of changing profiles.
omit [Finite J] [Nonempty J] in
lemma sense_gap (hm : m.Valid)
    {p : ℕ} [Fact p.Prime] (c : LocalScene p N)
    (a : Apt N) (y : I → L → QpBar p) {t : ℝ} (ht : 0 ≤ t)
    {f g : I → Plane → ℝ} (hf : ∀ i, IsDepth (f i)) (hg : ∀ i, IsDepth (g i)) :
    (sense c a y (fun j => t • m.w j) f).gap (sense c a y (fun j => t • m.w j) g) ≤
      ∑ i, ∫⁻ q, ENNReal.ofReal (g i q - max (f i q) (t * m.g q)) ∂Λ Plane := by
  rcases isEmpty_or_nonempty L with h|h
  · rw [State.gap_eq_zero.mpr (Subsingleton.elim ..).le]; exact zero_le
  let s := sense c a y (fun j => t • m.w j) f
  have hw j : c.Held s (a.atTime 0 (t • m.w j)) id := by
    rw [c.held_iff, Apt.atTime, zero_add]
    exact le_sup_of_le_left (le_iSup (fun j => c.D.record (a.site (t • m.w j)) id) j)
  have h0 : c.Held s (0,0) id := by
    obtain ⟨j,hj⟩ := hm.zero_mem
    simpa [hj,Apt.atTime] using hw j
  change s.gap (_ ⊔ _) ≤ _
  refine (State.gap_mono le_rfl (sup_le_sup_right (show _ ≤ s from le_sup_left) _)).trans ?_
  rw [State.gap_sup]
  refine (State.gap_sum_bound ..).trans (Finset.sum_le_sum fun i _ => ?_)
  let r := Reading.physical (letter ∘ y i)
  have hr : r.Valid := Reading.valid_physical _
  have hfi : c.test a 0 r (f i) ≤ s :=
    le_sup_of_le_right (le_iSup
      (fun i => c.test a 0 (Reading.physical (letter ∘ y i)) (f i)) i)
  rw [← State.pull_id (c.test a 0 r (g i))]
  refine (c.test_cost h0 hr (hg i)).trans (lintegral_mono_ae ?_)
  filter_upwards [((c.test_le_iff_id hr (hf i)).mp hfi).ae] with q hq
  simp only [show r.weight = 1 from rfl, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.ofReal_sub _ (show 0 ≤ max (f i q) (t*m.g q) from
    le_max_of_le_right (mul_nonneg ht (hm.g_nonneg q)))]
  apply tsub_le_tsub_left
  rw [ENNReal.ofReal_max]
  refine max_le hq ?_
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => ⟪m.w j,q⟫)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((c.spectrum s).profile_site h0 (hw j) hr q)
  rw [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (ciSup_le hj) ht

variable (B : Samples N) (a : Apt N) (y : I → L → AlgClosure ℚ)

lemma listen_le_shift (hm : m.Valid) {t : ℝ} (ht : 0 ≤ t)
    (v v' : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : (∑ i, ∫⁻ q, ENNReal.ofReal (t*m.f i q + v' i -
      max (t*m.f i q + v i) (t*m.g q)) ∂Λ Plane) ≤ ENNReal.ofReal c) :
    listen B a y m t v' ≤ B.shift (listen B a y m t v) c := by
  intro p j
  exact (Probe.gap_le_ofReal_iff hc).mp
    ((sense_gap hm _ _ _ ht
      (fun i => m.isDepth t (v i) i) (fun i => m.isDepth t (v' i) i)).trans h)

lemma listen_contact (hm : m.Valid) {t : ℝ} (ht : 0 < t)
    (v v' : I → ℝ) {d : I → ℝ} (hd : ∀ i, m.h i + d i < 0)
    (hv : ∀ i, v' i ≤ t * d i) :
    listen B a y m t v' ≤ B.shift (listen B a y m t v)
      ((∑ i, (v' i - v i)⁺ * (Λ Plane).real (m.contact i (d i)) : ℝ) : EReal) := by
  have hp i := mul_nonneg (posPart_nonneg (v' i - v i))
    (measureReal_nonneg (μ := Λ Plane) (s := m.contact i (d i)))
  apply listen_le_shift B a y hm ht.le v v' (Finset.sum_nonneg fun i _ => hp i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_mul (posPart_nonneg _), Measure.real,
    ENNReal.ofReal_toReal (m.contact_lt (hd i)).ne,
    ← setLIntegral_const (m.contact i (d i)),
    ← lintegral_indicator (m.measurableSet_contact ..)]
  refine lintegral_mono fun q => ?_
  simp only
  by_cases h : q ∈ m.contact i (d i)
  · rw [Set.indicator_of_mem h]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_posPart _))
    linarith [le_max_left (t*m.f i q + v i) (t*m.g q)]
  rw [Set.indicator_of_notMem h, ENNReal.ofReal_of_nonpos]
  have hq := lt_of_not_ge (show ¬ m.g q ≤ m.f i q + d i from h)
  exact sub_nonpos.mpr (le_max_of_le_right (by
    linarith [mul_le_mul_of_nonneg_left hq.le ht.le, hv i]))

end PF.Wide
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

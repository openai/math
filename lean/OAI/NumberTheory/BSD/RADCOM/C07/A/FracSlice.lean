module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Slice at a coordinate of an event

Removing a pair, charging `d` against the surplus of any test that used it.
`d` depends at most on log-frequency.

The slice identities here include
`share_eq_integral`, `mul_share` (physical units),
and `Valid.integral_frac_slice` (integrated against clock measure).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

open MeasureTheory Set Filter

namespace Test

def slice (t : Test) (i : ℕ) (d : ℝ → ℝ) : Test :=
  if i ∈ t.s then ⟨t.s.erase i, t.price.sub d⟩ else t

variable {t : Test} {i : ℕ} {d : ℝ → ℝ}

theorem slice_of_mem (hi : i ∈ t.s) :
    t.slice i d = ⟨t.s.erase i, t.price.sub d⟩ := ite_eq_left hi
theorem slice_of_notMem (hi : i ∉ t.s) : t.slice i d = t := ite_eq_right hi

theorem Valid.slice {B : Box} {s : Finset ℕ} (ht : t.Valid B s)
    (i : ℕ) (hd : Continuous d) : (t.slice i d).Valid B (s.erase i) := by
  by_cases hi : i ∈ t.s
  · rw [slice_of_mem hi]
    exact ⟨Finset.erase_subset_erase _ ht.sub, ht.price.sub hd⟩
  · rw [slice_of_notMem hi]
    exact ⟨Finset.subset_erase.mpr ⟨ht.sub,hi⟩, ht.price⟩

theorem holds_slice {x : ℝ × ℝ} {n : ℕ → ℝ} :
    (t.slice i d).Holds x n ↔
      t.Holds x (fun j => if j = i then d x.1 else n j) := by
  unfold Holds
  by_cases hi : i ∈ t.s
  · rw [slice_of_mem hi]
    dsimp only
    rw [Price.surplus_sub, le_sub_iff_add_le,
      ← Finset.sum_erase_add _ (fun j => if j = i then d x.1 else n j) hi, ite_eq_left rfl,
      Finset.sum_congr (s₁ := t.s.erase i) (g := n) (h := rfl)
        (fun _ hj => ite_eq_right (Finset.ne_of_mem_erase hj))]
  · rw [slice_of_notMem hi]
    rw [Finset.sum_congr (s₁ := t.s) (g := n) (h := rfl)
      (fun _ hj => ite_eq_right (ne_of_mem_of_not_mem hj hi))]

end Test

def Atom.slice (a : Atom) (i : ℕ) (d : ℝ → ℝ) : Atom :=
  match a with
  | .cone t => .cone (t.slice i d)
  | .box b => .box b

namespace Event

def slice (e : Event) (i : ℕ) (d : ℝ → ℝ) : Event :=
  e.map fun a => a.slice i d

variable {e : Event} {i : ℕ} {d : ℝ → ℝ} {t : Test}
  {s : Finset ℕ} {B : Box} {x : ℝ × ℝ} {h k n : ℕ → ℝ}

@[simp] theorem slice_cone : (cone t).slice i d = cone (t.slice i d) := rfl
@[simp] theorem slice_box : (box B).slice i d = box B := rfl

theorem Valid.slice (he : e.Valid B s) (i : ℕ) (hd : Continuous d) :
    (e.slice i d).Valid B (s.erase i) := by
  unfold Event.slice Valid
  rw [PosExpr.vars_map]
  rintro _ ⟨(t|b), ha, rfl⟩
  · exact (Atom.valid_cone.mp (he _ ha)).slice i hd
  · exact he _ ha

theorem holds_slice :
    (e.slice i d).Holds x n ↔ e.Holds x (fun j => if j = i then d x.1 else n j) := by
  unfold slice Holds
  rw [PosExpr.interpret_map]
  apply iff_of_eq
  congr 1
  funext a
  cases a with
  | cone t => exact propext Test.holds_slice
  | box => rfl

theorem share_slice_congr {d' : ℝ → ℝ} (hd : d x.1 = d' x.1)
    (hh : ∀ j, j ≠ i → h j = k j) :
    (e.slice i d).share h x = (e.slice i d').share k x := by
  apply share_eq
  intro u _
  rw [holds_slice, holds_slice]
  apply iff_of_eq
  congr 1
  funext j
  split_ifs with hj
  · exact hd
  · rw [hh j hj]

theorem holds_anti {m : ℕ → ℝ} (h : n ≤ m) : e.Holds x m → e.Holds x n := by
  apply PosExpr.interpret_mono
  rintro (t|b) _ hn
  · exact le_trans (Finset.sum_le_sum fun i _ => h i) (Atom.holds_cone.mp hn)
  · exact hn

theorem share_slice_anti :
    Antitone (fun a => (e.slice i (fun _ => a)).share h x) := by
  intro a b hab
  apply share_le
  intro u _
  rw [holds_slice, holds_slice]
  apply holds_anti
  intro j
  dsimp only
  split_ifs
  · exact hab
  · exact le_rfl

theorem share_slice_integrable {a b : ℝ} :
    IntegrableOn (fun r => (e.slice i (fun _ => r)).share h x) (Ioc a b) :=
  Integrable.of_bound share_slice_anti.measurable.aestronglyMeasurable 1
    (.of_forall fun _ => norm_share_le)

theorem share_eq_integral (e : Event) (h : ℕ → ℝ) (x : ℝ × ℝ) (i : ℕ) :
    e.share h x = ∫ r in Ioc (0 : ℝ) 1,
      (e.slice i (fun _ => r * h i)).share h x := by
  let renew (ru : ℝ × (ℕ → ℝ)) (j : ℕ) :=
    if j = i then ru.1 else ru.2 j
  let S := renew ⁻¹' e.region h x
  have ms : MeasurableSet S := meas_region.preimage (noise.renew i).measurable
  have sr (r : ℝ) : Prod.mk r ⁻¹' S = (e.slice i (fun _ => r * h i)).region h x := by
    ext u
    change e.Holds x (fun j => renew (r,u) j * h j) ↔ _
    rw [mem_region, holds_slice]
    apply iff_of_eq
    congr 1
    funext j
    by_cases hj : j = i <;> simp [renew, hj]
  calc
    _ = (intervalLaw.prod noise).real S :=
      ((noise.renew i).measureReal_preimage meas_region.nullMeasurableSet).symm
    _ = ∫ r, (noise (Prod.mk r ⁻¹' S)).toReal ∂intervalLaw := by
      rw [Measure.real, Measure.prod_apply ms,
        integral_toReal (measurable_measure_prodMk_left ms).aemeasurable
          (.of_forall fun _ => measure_lt_top _ _)]
    _ = _ := by simp_rw [sr]; rfl


theorem mul_share (hi : 0 ≤ h i) :
    h i * e.share h x = ∫ d in Ioc 0 (h i), (e.slice i (fun _ => d)).share h x := by
  rw [share_eq_integral e h x i]
  simpa only [smul_eq_mul, zero_mul, one_mul,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hi] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun r => (e.slice i (fun _ => r)).share h x) (h i))

theorem frac_eq_integral (e : Event) (H : ℕ → ℝ → ℝ) (x : ℝ × ℝ) (i : ℕ) :
    e.frac H x = ∫ r in Ioc (0 : ℝ) 1,
      (e.slice i (fun v => r * H i v)).frac H x := by
  unfold frac
  rw [share_eq_integral e _ x i]
  congr 1
  funext r
  exact share_slice_congr rfl (fun _ _ => rfl)

theorem Valid.meas_slice (he : e.Valid B s) {H : ℕ → ℝ → ℝ}
    (hH : ∀ i ∈ s, Measurable (H i)) (i : ℕ) :
    Measurable (fun rx : ℝ × (ℝ × ℝ) =>
      (e.slice i (fun v => rx.1 * H i v)).frac H rx.2) := by
  have hm : MeasurableSet {q : (ℝ × (ℝ × ℝ)) × (ℕ → ℝ) |
      (e.slice i (fun v => q.1.1 * H i v)).Holds q.1.2 (fun j => q.2 j * H j q.1.2.1)} := by
    simp_rw [holds_slice]
    apply he.meas_holds measurable_fst.snd
    intro j hj
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
      exact measurable_fst.fst.mul ((hH i hj).comp measurable_fst.snd.fst)
    · simp only [ite_eq_right hji]
      exact ((measurable_pi_apply j).comp measurable_snd).mul
        ((hH j hj).comp measurable_fst.snd.fst)
  exact (measurable_measure_prodMk_left (ν := noise) hm).ennreal_toReal

theorem Valid.integral_frac_slice (he : e.Valid B s) {H : ℕ → ℝ → ℝ}
    (hH : ∀ i ∈ s, Measurable (H i)) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (i : ℕ) :
    ∫ r in Ioc (0 : ℝ) 1, ∫ x, (e.slice i (fun v => r * H i v)).frac H x ∂μ =
      ∫ x, e.frac H x ∂μ := by
  rw [integral_integral_swap]
  · simp_rw [← frac_eq_integral]
  · exact Integrable.of_bound (he.meas_slice hH i).aestronglyMeasurable 1
      (.of_forall fun _ => norm_frac_le)

end Event
end OAI.NumberTheory.BSD.RADCOM.Cones

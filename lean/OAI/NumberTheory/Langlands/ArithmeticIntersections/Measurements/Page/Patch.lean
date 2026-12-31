module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitsProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Lower steps away from the origin

Approximation on noncentral cells. We use waves of lower steps to recover
tests (pointwise off 0), approximate deficit integrals, and estimate
last-digit costs via finite subdivisions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A noncentral cell with bounded vertical coordinate. -/
structure Chart where
  cell : Cell Plane
  away : ¬ cell.IsCentral
  compact : cell.CompactVert

/-- One lower step. -/
structure Patch where
  chart : Chart
  b : ℝ
  nn : 0 ≤ b

variable (c : Chart)

lemma Chart.ne_zero {q} (h : q ∈ c.cell) : q ≠ 0 := by
  rintro rfl; exact c.away h

lemma Chart.mass_lt : Λ Plane c.cell < ∞ :=
  Λ_lt_top (Cell.not_mem_closure c.away)

def Chart.sub {d : Cell Plane} (h : d ≤ c.cell) : Chart where
  cell := d
  away g := c.away (h g)
  compact := by
    obtain ⟨r,hr⟩ := c.compact
    exact ⟨r,fun _ hq => hr _ (h hq)⟩

lemma exists_chart {q : Plane} (hq : q ≠ 0) {s} (hs : s ∈ 𝓝 q) :
    ∃ c : Chart, q ∈ c.cell ∧ (c.cell : Set Plane) ⊆ s := by
  have hn : {x : Plane | |x.im| ≤ |q.im| + 1} ∈ 𝓝 q :=
    (show Continuous (fun x : Plane => |x.im|) by fun_prop).continuousAt
      (ge_mem_nhds (lt_add_one _))
  obtain ⟨d,hd,g,h⟩ := Cell.exists_mem_subset_noncentral hq (inter_mem hs hn)
  exact ⟨⟨d,h,_,fun _ ht => (g ht).2⟩,hd,g.trans inter_subset_left⟩

namespace Patch
variable (p : Patch)

abbrev cell := p.chart.cell

def depth : Plane → ℝ := (p.cell : Set Plane).indicator (fun _ => p.b)

lemma on {q} (h : q ∈ p.cell) : p.depth q = p.b := indicator_of_mem h _
lemma off {q} (h : q ∉ p.cell) : p.depth q = 0 := indicator_of_notMem h _
lemma nonneg (q) : 0 ≤ p.depth q := indicator_nonneg (fun _ _ => p.nn) q

lemma isDepth : IsDepth p.depth := by
  intro q b h
  by_cases hq : q ∈ p.cell
  · filter_upwards [p.cell.isOpen.mem_nhds hq] with x hx
    rwa [p.on hx, ← p.on hq]
  · simp [p.off hq] at h
    exact .of_forall fun _ => h.trans_le (posPart_nonneg _)

def val (q : Plane) := ENNReal.ofReal (p.depth q)

lemma val_le {f} : p.val ≤ f ↔ ∀ q ∈ p.cell, ENNReal.ofReal p.b ≤ f q := by
  simp only [Pi.le_def,val]
  exact ⟨fun h q hq => by rw [← p.on hq]; exact h q,
    fun h q => by
      by_cases hq : q ∈ p.cell
      · rw [p.on hq]; exact h q hq
      · simp [p.off hq]⟩

end Patch

def hull (s : Finset Patch) : Plane → ℝ≥0∞ := s.sup Patch.val

lemma hull_eq (s : Finset Patch) (q) : hull s q = ⨆ p ∈ s, p.val q := by
  simp [hull,Finset.sup_eq_iSup]

lemma val_le_hull {s : Finset Patch} {p} (hp : p ∈ s) : p.val ≤ hull s :=
  Finset.le_sup hp

lemma measurable_hull (s : Finset Patch) : Measurable (hull s) := by
  simp only [hull]
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact measurable_const
  | insert p s _ ih =>
    rw [Finset.sup_insert]
    exact ((measurable_const.indicator p.cell.isOpen.measurableSet).ennreal_ofReal).sup ih

private lemma constant_patch {d : Cell Plane} {u : ℝ} (hu : 0 ≤ u)
    (s : Finset Patch) (h : ∀ p ∈ s, d ≤ p.cell ∨ Disjoint d p.cell) :
    ∃ r ∈ Icc 0 u, ∀ q ∈ d, ENNReal.ofReal r = min (ENNReal.ofReal u) (hull s q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ⟨le_rfl,hu⟩, by simp [hull]⟩
  | insert p s _ ih =>
    obtain ⟨r,hr,e⟩ := ih (fun i hi => h i (by simp [hi]))
    have eq q : hull (insert p s) q = max (ENNReal.ofReal (p.depth q)) (hull s q) := by
      rw [hull,Finset.sup_insert]; rfl
    rcases h p (by simp) with hp | hp
    · refine ⟨max (min u p.b) r, ⟨hr.1.trans (le_max_right ..),max_le (min_le_left ..) hr.2⟩,
        fun q hq => ?_⟩
      rw [eq, p.on (hp hq), ENNReal.ofReal_max, ENNReal.ofReal_min, e q hq,min_max_distrib_left]
    · refine ⟨r,hr,fun q hq => ?_⟩
      have hn : q ∉ p.cell := by
        intro hy
        have : q ∈ d ⊓ p.cell := ⟨hq,hy⟩
        simp [hp.eq_bot] at this
      simp [eq,p.off hn,e q hq]

lemma subdivide (d : Cell Plane) {u : ℝ} (hu : 0 ≤ u) (s : Finset Patch) :
    ∃ t, Cell.IsSubdivision t d ∧
      ∀ d ∈ t, ∃ r ∈ Icc 0 u, ∀ q ∈ d, ENNReal.ofReal r = min (ENNReal.ofReal u) (hull s q) := by
  classical
  obtain ⟨t,h,g⟩ := d.exists_isSubdivision_decide (s.image Patch.cell)
  exact ⟨_,h,fun _ hd => constant_patch hu s fun _ hp => g _ hd _ (Finset.mem_image_of_mem _ hp)⟩

lemma finite_wave (ι : Type) [Countable ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧ ∀ i, ∃ n, i ∈ s n := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let s n := (Finset.range n).preimage e he.injOn
  exact ⟨s, fun n m h i hi => Finset.mem_preimage.mpr
    ((Finset.range_mono h) (Finset.mem_preimage.mp hi)),
    fun i => ⟨e i + 1, by simp [s]⟩⟩

/-- Increasing steps recovering off the center. -/
structure Wave (f : Plane → ℝ≥0∞) (s : ℕ → Finset Patch) : Prop where
  mono : Monotone s
  le : ∀ n, hull (s n) ≤ f
  recover : ∀ q, q ≠ 0 → f q ≤ ⨆ n, hull (s n) q

variable {f : Plane → ℝ≥0∞}

lemma exists_wave (hf : LowerSemicontinuous f) : ∃ s, Wave f s := by
  classical
  let I := {p : Patch // p.val ≤ f}
  let u (i : I) := (i.val.cell : Set Plane) ×ˢ Iio (ENNReal.ofReal i.val.b)
  obtain ⟨t, ht, hu⟩ := TopologicalSpace.isOpen_iUnion_countable u
    (fun i => i.val.cell.isOpen.prod isOpen_Iio)
  have : Countable t := ht.to_subtype
  obtain ⟨s, ms, rs⟩ := finite_wave t
  refine ⟨fun n => (s n).image (fun i => i.val.val), fun _ _ h =>
    Finset.image_subset_image (ms h), fun n => Finset.sup_le ?_, fun q hq => ?_⟩
  · intro p hp; obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hp; exact i.val.property
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have mem : (q,b) ∈ ⋃ i ∈ t, u i := by
    obtain ⟨r,hr,hb,hf'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    obtain ⟨c,hc,g⟩ := exists_chart hq (hf q _ hf')
    let p : Patch := ⟨c,r,hr⟩
    rw [hu]; exact mem_iUnion.mpr ⟨⟨p,p.val_le.mpr fun _ h => (g h).le⟩,hc,hb⟩
  obtain ⟨i,hi,hc,hd⟩ := mem_iUnion₂.mp mem
  obtain ⟨n,hn⟩ := rs ⟨i,hi⟩
  refine le_iSup_of_le n <| le_trans ?_ (val_le_hull (Finset.mem_image_of_mem _ hn) q)
  change _ ≤ i.val.val q
  rw [Patch.val,i.val.on hc]; exact le_of_lt hd

variable {s : ℕ → Finset Patch}

lemma Wave.tendsto (hw : Wave f s) (q) (hq : q ≠ 0) :
    Tendsto (fun n => hull (s n) q) atTop (𝓝 (f q)) := by
  rw [le_antisymm (hw.recover q hq) (iSup_le fun n => hw.le n q)]
  exact tendsto_atTop_iSup (fun _ _ h => (show hull _ ≤ hull _ from Finset.sup_mono (hw.mono h)) q)

lemma ae_ne_zero : ∀ᵐ q ∂Λ Plane, q ≠ 0 := by rw [ae_Λ]; exact Measure.ae_ne _ _

/-- Convergence of deficit integrals, under a relative integrability hypothesis. -/
lemma Wave.deficit (hw : Wave f s)
    {μ : Measure Plane} (hμ : μ ≪ Λ Plane)
    {b g : Plane → ℝ≥0∞} (hb : Measurable b) (hg : Measurable g)
    (hb' : ∀ q, b q ≠ ∞)
    (h : (∫⁻ q, b q - g q ∂μ) ≠ ∞) :
    Tendsto (fun n => ∫⁻ q, b q - max (g q) (hull (s n) q) ∂μ) atTop
      (𝓝 (∫⁻ q, b q - max (g q) (f q) ∂μ)) :=
  tendsto_lintegral_of_dominated_convergence _ (fun n =>
    hb.sub (hg.max (measurable_hull (s n))))
    (fun _ => .of_forall fun _ => tsub_le_tsub_left (le_max_left ..) _)
    h ((ae_ne_zero.filter_mono hμ.ae_le).mono fun q hq => ENNReal.Tendsto.sub
      tendsto_const_nhds (tendsto_const_nhds.max (hw.tendsto q hq)) (.inl (hb' q)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

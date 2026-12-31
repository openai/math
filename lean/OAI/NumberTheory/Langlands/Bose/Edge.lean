module

public import OAI.NumberTheory.Langlands.Bose.HalfLiquid
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The edge integral

Flat bulk profiles separated by a growing gap overlap in a thin
neighborhood of the transverse claim plane. Their interaction is
of order the inverse gap width, with coefficient given by the
quadratic layer integral.

This file proves the common argument for an axial density on the
three-dimensional space. The next file specializes it for width
and Bose cost computations.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.Bose

/-- Change to the totalized profile when adding `f` and `g` to the
two endpoint profiles. -/
def upgrade (b c f g : ℂ → ℝ) (t : ℝ) (v : Space) : ℝ :=
  max (b v.snd + f v.snd) (t*v.fst + (c v.snd + g v.snd)) -
  max (b v.snd) (t*v.fst + c v.snd)

namespace Edge

/-- Edge triangle in the gap coordinate. -/
def tri (a x : ℝ) : ℝ :=
  max a x - max 0 x - if x ≤ 0 then a else 0

lemma tri_nonneg (a x) : 0 ≤ tri a x := by
  unfold tri
  split
  · rename_i h
    rw [max_eq_left h]
    linarith [le_max_left a x]
  · rename_i h
    rw [max_eq_right (le_of_not_ge h)]
    linarith [le_max_right a x]

lemma area (a : ℝ) : Integrable (tri a) ∧ (∫ x, tri a x) = a^2/2 := by
  let f (x : ℝ) := a - x
  have eq : tri a = (Set.Ioc 0 a).indicator f - (Set.Ioc a 0).indicator f := by
    ext x
    simp only [tri, Pi.sub_apply, Set.indicator, Set.mem_Ioc, f]
    grind
  have h (r s : ℝ) : Integrable ((Set.Ioc r s).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_const.sub continuous_id').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  rw [eq]
  refine ⟨(h ..).sub (h ..), ?_⟩
  rw [integral_sub' (h ..) (h ..), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  change (∫ x in 0..a, a - x) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
    smul_eq_mul]
  ring

def tent (a : ℂ → ℝ) (x : ℝ × ℂ) : ℝ := tri (a x.2) x.1

lemma tent_int {μ : Measure ℂ} [SFinite μ] {a : ℂ → ℝ}
    (hm : Measurable a) (ha : Integrable (fun z => a z ^ 2) μ) :
    Integrable (tent a) (volume.prod μ) := by
  have h : Measurable (tent a) := by
    unfold tent tri
    apply Measurable.sub (by fun_prop)
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (hm.comp measurable_snd) measurable_const
  rw [integrable_prod_iff' h.aestronglyMeasurable]
  refine ⟨.of_forall fun z => (area (a z)).1, ?_⟩
  refine (ha.div_const 2).congr (.of_forall fun z => ?_)
  change a z^2/2 = ∫ x, ‖tri (a z) x‖
  simp only [Real.norm_of_nonneg (tri_nonneg _ _)]
  exact (area _).2.symm

lemma diff_slice {μ : Measure ℂ} [SFinite μ] {a b : ℂ → ℝ}
    (hi : Integrable (tent a - tent b) (volume.prod μ)) :
    Integrable (fun z => a z^2 - b z^2) μ ∧
    ∫ x, (tent a - tent b) x ∂(volume.prod μ) =
      (∫ z, a z^2 - b z^2 ∂μ)/2 := by
  have eq (z : ℂ) : ∫ x, (tent a - tent b) (x,z) = (a z^2 - b z^2)/2 := by
    rw [sub_div, ← (area _).2, ← (area _).2]
    exact integral_sub (area (a z)).1 (area (b z)).1
  constructor
  · have h := hi.integral_prod_right
    simp_rw [eq] at h
    simpa using h.mul_const 2
  · rw [integral_prod_symm _ hi, ← integral_div]
    exact integral_congr_ae (.of_forall eq)

lemma diff_int_local {μ : Measure ℂ} [SFinite μ] {s : Set ℂ} {a b : ℂ → ℝ}
    (h : ∀ z, z ∉ s → a z = b z)
    (hs : MeasurableSet s) (ma : Measurable a) (mb : Measurable b)
    (ia : IntegrableOn (fun z => a z^2) s μ) (ib : IntegrableOn (fun z => b z^2) s μ) :
    Integrable (tent a - tent b) (volume.prod μ) := by
  have cut {a : ℂ → ℝ} (ia : IntegrableOn (fun z => a z^2) s μ) :
      Integrable (fun z => (s.indicator a z)^2) μ := by
    refine ((integrable_indicator_iff hs).mpr ia).congr (.of_forall fun z => ?_)
    by_cases hz : z ∈ s <;> simp [hz]
  refine ((tent_int (ma.indicator hs) (cut ia)).sub
    (tent_int (mb.indicator hs) (cut ib))).congr (.of_forall fun x => ?_)
  by_cases hz : x.2 ∈ s
  · simp [tent, hz]
  · simp [tent, hz, h x.2 hz]

lemma split (b c x : ℝ) :
    max b (x+c) =
      tri (b-c) x + max 0 x + if x ≤ 0 then b else c := by
  have h : max b (x+c) = max (b-c) x + c := by rw [← max_add_add_right, sub_add_cancel]
  rw [h]
  unfold tri
  split <;> ring

end Edge

open Edge

def overlap (b c f g : ℂ → ℝ) : ℝ × ℂ → ℝ :=
  tent (fun z => (b z - c z) + (f z - g z)) -
  tent (fun z => b z - c z)

lemma upgrade_split (b c f g : ℂ → ℝ) {t : ℝ} (ht : 0 < t) (v : Space) :
    upgrade b c f g t v = overlap b c f g (squeeze t v) +
      (if v.fst ≤ 0 then f v.snd else g v.snd) := by
  have he : t*v.fst ≤ 0 ↔ v.fst ≤ 0 := by
    simpa using (show t*v.fst ≤ t*0 ↔ v.fst ≤ 0 from mul_le_mul_iff_right₀ ht)
  rw [upgrade, Edge.split, Edge.split (b _), add_sub_add_comm (b _)]
  simp only [he, overlap, Pi.sub_apply, tent, squeeze]
  split <;> ring

namespace AxialDensity

variable (d : AxialDensity) {b c f g : ℂ → ℝ}
  (hf : Integrable (fun v => f v.snd) d.bulk)
  (hg : Integrable (fun v => g v.snd) d.bulk)
  (hi : Integrable (overlap b c f g) (volume.prod d.slice))

include hf hg hi

lemma integrable_upgrade {t} (ht : 0 < t) :
    Integrable (upgrade b c f g t) d.bulk := by
  rw [funext (upgrade_split b c f g ht)]
  exact (d.integrable_squeeze ht.ne' hi).add (d.integrable_step hf hg)

theorem edge [SFinite d.slice] (he : d.Even) :
    Tendsto
      (fun t => t * ((∫ v, upgrade b c f g t v ∂d.bulk) -
        ((∫ v, f v.snd ∂d.bulk) + (∫ v, g v.snd ∂d.bulk))/2))
      atTop (𝓝 ((∫ z, ((b z - c z) + (f z - g z))^2 - (b z - c z)^2 ∂d.slice)/2)) := by
  rw [← (diff_slice hi).2]
  have ha : Tendsto (fun t : ℝ => |t|) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_abs_self _) tendsto_id
  refine (d.tendsto_squeeze hi (t := id) ha).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [id_eq, abs_of_pos ht, funext (upgrade_split b c f g ht),
    integral_add (show Integrable (fun v => overlap b c f g (squeeze t v)) d.bulk from
      d.integrable_squeeze ht.ne' hi) (d.integrable_step hf hg),
    d.step he hf hg, add_sub_cancel_right, smul_eq_mul]

end AxialDensity

end OAI.NumberTheory.Langlands.Bose

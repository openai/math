module
public import OAI.NumberTheory.BSD.C11.Tag.Raw
public import OAI.NumberTheory.BSD.C11.Tag
public import OAI.NumberTheory.BSD.C11.G.Plane
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal

namespace OAI.NumberTheory.BSD.C11
open G

namespace TagLaw
variable {Ω : Type*} [MeasurableSpace Ω]
variable {a : ℝ} {μ : Measure Ω} {f : Ω → Tag}


@[expose] public section

/-- Entry functional. -/
def entry (i j : Fin 2) : Plane →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Herm.continuous_apply ..

/-- Quadratic-test functional. -/
def quad (u : Fin 2 → ℝ) : Plane →L[ℝ] ℝ where
  toFun A := A.quad u
  map_add' A B := by simp [Herm.quad_eq, Matrix.add_mulVec]
  map_smul' r A := by simp [Herm.quad_eq, Matrix.smul_mulVec]
  cont := Herm.continuous_quad continuous_id continuous_const

variable (h : TagLaw a μ f)
include h

theorem memLp_T_top {Y : Type*} [NormedAddCommGroup Y] (p : Plane → Y) :
    MemLp (fun x => p (f x).T) ∞ μ := by
  classical
  obtain ⟨s, hs, hmem⟩ := h.T_fin
  let g (t : Plane) := {x | (f x).T = t}.indicator (fun _ => p t)
  have hm (t) : MemLp (g t) ∞ μ :=
    (memLp_top_const _).indicator (measurableSet_singleton _ |> h.measurable.snd)
  have : MemLp (fun x => ∑ t ∈ hs.toFinset, g t x) ∞ μ :=
    memLp_finsetSum _ (fun t _ => hm t)
  apply this.ae_eq
  filter_upwards [hmem] with x hx
  rw [Finset.sum_eq_single_of_mem (f x).T (hs.mem_toFinset.mpr hx)]
  · simp [g]
  · intro t _ hne
    simp [g, Ne.symm hne]


theorem memLp_g_entry (i j) : MemLp (fun x => (f x).g i j) 2 μ :=
  (entry i j).comp_memLp' h.memLg

theorem memLp_g_quad (u) : MemLp (fun x => (f x).g.quad u) 2 μ :=
  (quad u).comp_memLp' h.memLg

variable [IsFiniteMeasure μ]

theorem memLp_T {Y : Type*} [NormedAddCommGroup Y] (p : Plane → Y) :
    MemLp (fun x => p (f x).T) 2 μ :=
  (h.memLp_T_top p).mono_exponent le_top

theorem integrable_g : Integrable (fun x => (f x).g) μ :=
  h.memLg.integrable (by norm_num)

theorem integrable_T_comp {Y : Type*} [NormedAddCommGroup Y] (p : Plane → Y) :
    Integrable (fun x => p (f x).T) μ :=
  (h.memLp_T_top p).integrable le_top

theorem integrable_T : Integrable (fun x => (f x).T) μ :=
  h.integrable_T_comp id

theorem raw_g (p : Plane →L[ℝ] ℝ) :
    rawMean μ (fun x => p (f x).g) = 0 := by
  rw [raw_eq (p.integrable_comp h.integrable_g), p.integral_comp_comm h.integrable_g, h.mean_g,
    map_zero]

theorem raw_T (p : Plane →L[ℝ] ℝ) :
    rawMean μ (fun x => p (f x).T) = 0 := by
  rw [raw_eq (h.integrable_T_comp p), p.integral_comp_comm h.integrable_T, h.mean_T, map_zero]

theorem raw_g_entry (i j) : rawMean μ (fun x => (f x).g i j) = 0 :=
  h.raw_g (entry i j)

theorem raw_T_entry (i j) : rawMean μ (fun x => (f x).T i j) = 0 :=
  h.raw_T (entry i j)

theorem raw_det : rawMean μ (fun x => (f x).T.det) = 0 :=
  (raw_eq (h.integrable_T_comp _)).trans h.mean_det

theorem raw_cross (u w) :
    rawMean μ (fun x => (f x).g.quad u * (f x).T.quad w) = a * (u ⬝ᵥ w)^2 := by
  refine (raw_eq ?_).trans (h.cross u w)
  exact (h.memLp_g_quad u).integrable_mul (h.memLp_T (fun t => t.quad w))

end

private def unit (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

private theorem expand (A : Plane) (i j) :
    A i j = (A.quad (unit i + unit j) - A.quad (unit i) - A.quad (unit j)) / 2 := by
  simp [unit, Herm.quad_eq, add_dotProduct, Matrix.mulVec_add]
  rw [A.symm j i]
  ring

public section
variable [IsFiniteMeasure μ] (h : TagLaw a μ f)
include h

theorem raw_cross_g (i j) (w : Fin 2 → ℝ) :
    rawMean μ (fun x => (f x).g i j * (f x).T.quad w) = a * w i * w j := by
  simp_rw [expand _ i j, div_mul_eq_mul_div, sub_mul]
  simp only [RawMean.divc, RawMean.sub, h.raw_cross]
  simp [add_dotProduct, unit]
  ring

theorem raw_cross_entry (i j k l) :
    rawMean μ (fun x => (f x).g i j * (f x).T k l) =
      a / 2 * ((if i = k then 1 else 0) * (if j = l then 1 else 0)
            + (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  simp_rw [expand _ k l, ← mul_div_assoc, mul_sub]
  simp only [RawMean.divc, RawMean.sub, h.raw_cross_g]
  simp only [unit, Pi.add_apply, Pi.single_apply]
  ring

theorem cross_entry (i j k l) :
    ∫ x, (f x).g i j * (f x).T k l ∂μ =
      a / 2 * ((if i = k then 1 else 0) * (if j = l then 1 else 0)
            + (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  rw [← raw_eq]
  · exact h.raw_cross_entry ..
  · exact (h.memLp_g_entry i j).integrable_mul (h.memLp_T (fun t => t k l))

end

public section
variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {p : Ω' → Ω}

theorem pull_iff (hf : Measurable f) (hp : MeasurePreserving p ν μ) :
    TagLaw a ν (f ∘ p) ↔ TagLaw a μ f := by
  rw [← hp.map_eq]
  have hp' := hp.measurable.aemeasurable (μ := ν)
  have mg := hf.fst.aestronglyMeasurable (μ := ν.map p)
  have mt := hf.snd.aestronglyMeasurable (μ := ν.map p)
  have md := (Herm.continuous_det.measurable.comp hf.snd).aestronglyMeasurable (μ := ν.map p)
  have cr (u w) : AEStronglyMeasurable
      (fun x => (f x).g.quad u * (f x).T.quad w) (ν.map p) :=
    ((quad u).continuous.measurable.comp hf.fst).mul
      ((quad w).continuous.measurable.comp hf.snd) |>.aestronglyMeasurable
  constructor
  · intro h
    obtain ⟨s,hs,k⟩ := h.T_fin
    exact ⟨hf, (memLp_map_measure_iff mg hp').mpr h.memLg,
      ⟨s, hs, (ae_map_iff hp' (hf.snd hs.measurableSet)).mpr k⟩,
      (integral_map hp' mg).trans h.mean_g, (integral_map hp' mt).trans h.mean_T,
      (integral_map hp' md).trans h.mean_det,
      fun u w => (integral_map hp' (cr u w)).trans (h.cross u w)⟩
  · intro h
    obtain ⟨s,hs,k⟩ := h.T_fin
    exact ⟨hf.comp hp.measurable, (memLp_map_measure_iff mg hp').mp h.memLg,
      ⟨s, hs, (ae_map_iff hp' (hf.snd hs.measurableSet)).mp k⟩,
      (integral_map hp' mg).symm.trans h.mean_g, (integral_map hp' mt).symm.trans h.mean_T,
      (integral_map hp' md).symm.trans h.mean_det,
      fun u w => (integral_map hp' (cr u w)).symm.trans (h.cross u w)⟩

theorem pull (h : TagLaw a μ f) (hp : MeasurePreserving p ν μ) : TagLaw a ν (f ∘ p) :=
  (pull_iff h.measurable hp).mpr h

theorem law (h : TagLaw a μ f) : TagLaw a (μ.map f) id :=
  (pull_iff measurable_id ⟨h.measurable,rfl⟩).mp h

theorem transfer (h : TagLaw a μ f) {g : Ω' → Tag} (hg : Measurable g)
    (he : ν.map g = μ.map f) : TagLaw a ν g :=
  h.law.pull (show MeasurePreserving g ν (μ.map f) from ⟨hg,he⟩)

end
end TagLaw
end OAI.NumberTheory.BSD.C11

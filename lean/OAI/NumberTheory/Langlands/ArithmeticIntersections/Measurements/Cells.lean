module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell
import Mathlib.Analysis.Convex.Measure

/-! Topological, convex and order properties of cells. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem convex_half (v : E) (b : ℝ) : Convex ℝ (half v b) :=
  convex_halfSpace_lt (innerSL ℝ v).isLinear b

theorem isOpen_half (v : E) (b : ℝ) : IsOpen (half v b) :=
  isOpen_lt (continuous_const.inner continuous_id) continuous_const

namespace Cell

variable {c d : Cell E} {z : E}

theorem ne_bot_iff : c ≠ ⊥ ↔ ∃ z : E, z ∈ c := by
  rw [← SetLike.coe_injective.ne_iff, coe_bot, ← nonempty_iff_ne_empty]
  rfl

theorem ne_bot_of_mem (hz : z ∈ c) : c ≠ ⊥ := ne_bot_iff.mpr ⟨z, hz⟩

@[simp] theorem disjoint_coe :
    Disjoint (c : Set E) (d : Set E) ↔ Disjoint c d := by
  rw [disjoint_iff, disjoint_iff]
  exact SetLike.coe_injective.eq_iff (a := c ⊓ d) (b := ⊥)

theorem disjoint_iff_notMem :
    Disjoint c d ↔ ∀ ⦃z : E⦄, z ∈ c → z ∉ d := by
  rw [← disjoint_coe]
  exact Set.disjoint_left

theorem disjoint_closure (h : Disjoint c d) :
    Disjoint (c : Set E) (closure (d : Set E)) :=
  (disjoint_coe.mpr h).closure_right c.isOpen

theorem convex (c : Cell E) : Convex ℝ (c : Set E) := by
  obtain ⟨s, hs⟩ := c.finite_half
  rw [carrier_eq_coe] at hs
  rw [hs]
  exact convex_iInter fun _ => convex_iInter fun _ => convex_half _ _

theorem interior_closure (c : Cell E) : interior (closure (c : Set E)) = c := by
  rcases eq_empty_or_nonempty (c : Set E) with h | h
  · rw [h, closure_empty, interior_empty]
  · rw [c.convex.interior_closure_eq_interior_of_nonempty_interior
      (by rwa [c.isOpen.interior_eq]), c.isOpen.interior_eq]

theorem subset_of_subset_closure {s : Set E} (hs : IsOpen s)
    (h : s ⊆ closure (c : Set E)) : s ⊆ c := by
  rw [← c.interior_closure]; exact hs.subset_interior_iff.mpr h

theorem le_of_subset_closure (h : (c : Set E) ⊆ closure (d : Set E)) : c ≤ d :=
  subset_of_subset_closure c.isOpen h

@[simp] theorem isCentral_top : IsCentral (⊤ : Cell E) := mem_top _

@[simp] theorem not_isCentral_bot : ¬IsCentral (⊥ : Cell E) := not_mem_bot _

@[simp] theorem isCentral_inf : (c ⊓ d).IsCentral ↔ c.IsCentral ∧ d.IsCentral := Iff.rfl

theorem IsCentral.mono (hc : c.IsCentral) (h : c ≤ d) : d.IsCentral := h hc

@[simp] theorem isCentral_dilate (x : ℝ) : (dilate x c).IsCentral ↔ c.IsCentral := by
  simp only [IsCentral, mem_dilate, smul_zero]

@[simp] theorem isCentral_halfCell (v : E) (b : ℝ) (hb) :
    (halfCell v b hb).IsCentral ↔ 0 < b := by
  simp only [IsCentral, mem_halfCell, inner_zero_right]

theorem zero_mem_closure_iff : (0 : E) ∈ closure (c : Set E) ↔ c.IsCentral := by
  refine ⟨fun h => ?_, fun h => subset_closure h⟩
  by_contra hc
  exact not_mem_closure hc h

theorem exists_radius (hc : ¬c.IsCentral) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ c, r ≤ ‖z‖ := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0
    (mem_compl (not_mem_closure hc))
  refine ⟨r, hr, fun z hz => le_of_not_gt fun hz' => ?_⟩
  exact h (Metric.mem_ball.mpr <| by rwa [dist_zero_right]) (subset_closure hz)

variable {x : ℝ}

theorem smul_mem_dilate (hx : x ≠ 0) :
    x • z ∈ dilate x c ↔ z ∈ c := by rw [mem_dilate, inv_smul_smul₀ hx]

theorem coe_dilate (hx : x ≠ 0) :
    (dilate x c : Set E) = x • (c : Set E) := by
  ext z
  exact (Set.mem_smul_set_iff_inv_smul_mem₀ hx _ _).symm

theorem dilate_mono (x : ℝ) : Monotone (dilate x : Cell E → Cell E) :=
  fun _ _ h z hz => h (show x⁻¹ • z ∈ _ from hz)

@[simp] theorem dilate_top (x : ℝ) : dilate x (⊤ : Cell E) = ⊤ := rfl
@[simp] theorem dilate_bot (x : ℝ) : dilate x (⊥ : Cell E) = ⊥ := rfl
theorem dilate_inf (x : ℝ) (c d : Cell E) : dilate x (c ⊓ d) = dilate x c ⊓ dilate x d := rfl

theorem disjoint_dilate (x : ℝ) (h : Disjoint c d) :
    Disjoint (dilate x c) (dilate x d) := by
  rw [disjoint_iff, ← dilate_inf, disjoint_iff.mp h, dilate_bot]

@[simp] theorem dilate_one (c : Cell E) : dilate 1 c = c := by ext; simp

theorem dilate_mul (x y : ℝ) (c : Cell E) : dilate (x*y) c = dilate x (dilate y c) := by
  ext; rw [mem_dilate, mul_inv_rev, mul_smul, mem_dilate, mem_dilate]

theorem dilate_inv_dilate (hx : x ≠ 0) (c : Cell E) :
    dilate x⁻¹ (dilate x c) = c := by rw [← dilate_mul, inv_mul_cancel₀ hx, dilate_one]

theorem dilate_dilate_inv (hx : x ≠ 0) (c : Cell E) :
    dilate x (dilate x⁻¹ c) = c := by rw [← dilate_mul, mul_inv_cancel₀ hx, dilate_one]

theorem coe_Finset_inf {ι : Type*} (s : Finset ι) (f : ι → Cell E) :
    ((s.inf f : Cell E) : Set E) = ⋂ i ∈ s, (f i : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert, coe_inf, ih, Finset.set_biInter_insert]

theorem mem_Finset_inf {ι : Type*} {s : Finset ι} {f : ι → Cell E} :
    z ∈ s.inf f ↔ ∀ i ∈ s, z ∈ f i := by
  change z ∈ ((s.inf f : Cell E) : Set E) ↔ _
  rw [coe_Finset_inf, mem_iInter₂]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem volume_frontier (c : Cell E) : volume (frontier (c : Set E)) = 0 :=
  c.convex.addHaar_frontier volume

theorem closure_ae_eq (c : Cell E) : closure (c : Set E) =ᵐ[volume] (c : Set E) :=
  closure_ae_eq_of_null_frontier c.volume_frontier

theorem subset_closed (c : Cell E) {s : Set E} (hs : IsClosed s)
    (h : ∀ᵐ z ∂volume, z ∈ c → z ∈ s) : (c : Set E) ⊆ s := by
  have h' : volume ((c : Set E) \ s) = 0 := by
    have e : (c : Set E) \ s = {z | ¬(z ∈ c → z ∈ s)} := by ext; simp
    rw [e]; exact mem_ae_iff.mp h
  exact sdiff_eq_empty.mp ((c.isOpen.sdiff hs).eq_empty_of_measure_zero h')

theorem le_of_ae (h : ∀ᵐ z ∂volume, z ∈ c → z ∈ d) : c ≤ d :=
  le_of_subset_closure (c.subset_closed isClosed_closure <| by
    filter_upwards [h] with z hz using fun hcz => subset_closure (hz hcz))

theorem disjoint_of_ae (h : ∀ᵐ z ∂volume, z ∈ c → z ∉ d) : Disjoint c d :=
  disjoint_iff_notMem.mpr (c.subset_closed d.isOpen.isClosed_compl h)

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

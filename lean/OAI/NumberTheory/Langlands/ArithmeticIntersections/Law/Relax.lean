module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.InterpolationAPI
public import OAI.NumberTheory.Langlands.Profile.WeightedLimits
public import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps

/-!
# Affine relaxation

The Jordan intercept's sequential relaxation works simultaneously at all widths,
using Jordan recovery.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Law

open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

open Profile (WTendsto WLowerSemicontinuous)

def Costs (J : Profile G → ℝ≥0∞) (f : Profile G) (a : ℝ≥0∞) : Prop :=
  ∃ v : ℕ → Profile G, (∀ n, (v n).Jordan) ∧ WTendsto v atTop f ∧
    Tendsto (J ∘ v) atTop (𝓝 a)

def relax (J : Profile G → ℝ≥0∞) (f : Profile G) : ℝ≥0∞ :=
  ⨅ a, ⨅ (_ : Costs J f a), a

variable {J : Profile G → ℝ≥0∞} {h : ℝ → Profile G → ℝ≥0∞}
    {f : Profile G} {a : ℝ≥0∞} {w : ℝ}

theorem relax_le (ha : Costs J f a) : relax J f ≤ a := iInf₂_le a ha

def base (w : ℝ) (f : Profile G) : ℝ≥0∞ :=
  ENNReal.ofReal ((w - f.mass) * f.moment)

theorem base_ne : base w f ≠ ∞ := ENNReal.ofReal_ne_top

theorem tendsto_base {v : ℕ → Profile G} (hv : WTendsto v atTop f) (w : ℝ) :
    Tendsto (base w ∘ v) atTop (𝓝 (base w f)) :=
  (ENNReal.continuous_ofReal.tendsto _).comp ((hv.mass.const_sub w).mul hv.moment)

namespace Source
variable (hs : Source h J)
include hs

theorem lsc (w : ℝ) : LowerSemicontinuous (h w) :=
  (hs.input w).elim fun _ hp ↦ hp.elim fun _ hi ↦ hi.lsc

private theorem tendsto_cost (hw : f.mass < w)
    {v : ℕ → Profile G} (hvj : ∀ n, (v n).Jordan) (hv : WTendsto v atTop f)
    (ha : Tendsto (J ∘ v) atTop (𝓝 a)) :
    Tendsto (h w ∘ v) atTop (𝓝 (base w f + a)) :=
  ((tendsto_base hv w).add ha).congr' ((hv.mass.eventually (gt_mem_nhds hw)).mono
    fun n hn ↦ (hs.affine (hvj n) w hn).symm)

private theorem cost_le (hw : f.mass < w) : h w f ≤ base w f + relax J f := by
  simp only [relax, ENNReal.add_iInf, le_iInf_iff]
  rintro a ⟨v, hvj, hv, ha⟩
  exact (hs.lsc w).isClosed_epigraph.mem_of_tendsto
    (hv.tendsto.prodMk_nhds (hs.tendsto_cost hw hvj hv ha)) (.of_forall fun n ↦ show h w (v n) ≤ _ from le_rfl)

theorem relax_eq (hf : f.Jordan) : relax J f = J f := by
  refine le_antisymm (relax_le ⟨fun _ ↦ f, fun _ ↦ hf, .const, tendsto_const_nhds⟩) ?_
  obtain ⟨w, hw⟩ := exists_gt f.mass
  exact (ENNReal.add_le_add_iff_left base_ne).mp
    ((hs.affine hf w hw).ge.trans (hs.cost_le hw))

variable [SecondCountableTopology G] [T2Space G] [RecoveryTheory.{u}]

theorem recover (w : ℝ) : JordanRecoverable w (h w) :=
  (hs.input w).elim fun _ hp ↦ hp.elim fun _ hi ↦ RecoveryTheory.left hi

private theorem cost_eq (hw : f.mass < w) (hf : h w f ≠ ∞) :
    h w f = base w f + relax J f ∧ Costs J f (relax J f) := by
  obtain ⟨B, v, hB, hvB, hvj, hv, hh, -⟩ := hs.recover w f hw hf
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq (J ∘ v)
  have hv' := Profile.WTendsto.of_bound (hv.comp hφ.tendsto_atTop) hB
    (.of_forall fun n ↦ hvB (φ n))
  have hc : Costs J f a := ⟨v ∘ φ, fun n ↦ hvj (φ n), hv', ha⟩
  have he := tendsto_nhds_unique (hh.comp hφ.tendsto_atTop)
    (hs.tendsto_cost hw (fun n ↦ hvj (φ n)) hv' ha)
  have e : relax J f = a := le_antisymm (relax_le hc)
    ((ENNReal.add_le_add_iff_left base_ne).mp (he.ge.trans (hs.cost_le hw)))
  rw [e]
  exact ⟨he, hc⟩

theorem relax_affine (hw : f.mass < w) :
    h w f = base w f + relax J f := by
  by_cases hf : h w f = ∞
  · exact le_antisymm (hs.cost_le hw) (hf.ge.trans' le_top)
  exact (hs.cost_eq hw hf).1

theorem approx (hf : relax J f ≠ ∞) : Costs (relax J) f (relax J f) := by
  obtain ⟨w, hw⟩ := exists_gt f.mass
  have hn : h w f ≠ ∞ := by
    rw [hs.relax_affine hw]
    exact ENNReal.add_ne_top.mpr ⟨base_ne, hf⟩
  obtain ⟨v, hvj, hv, ht⟩ := (hs.cost_eq hw hn).2
  exact ⟨v, hvj, hv, ht.congr fun n ↦ (hs.relax_eq (hvj n)).symm⟩

theorem wlsc : WLowerSemicontinuous (relax J) := by
  intro f v hv a ha
  obtain ⟨w, hw⟩ := exists_gt f.mass
  have hh : base w f + a < h w f := by
    rw [hs.relax_affine hw]
    exact (ENNReal.add_lt_add_iff_left base_ne).mpr ha
  obtain ⟨b, hb, hb'⟩ := exists_between hh
  filter_upwards [hv.mass.eventually (gt_mem_nhds hw),
    ((tendsto_base hv w).add_const a).eventually (gt_mem_nhds hb),
    hv.tendsto.eventually (hs.lsc w f b hb')] with n hw hn hn'
  exact (ENNReal.add_lt_add_iff_left base_ne).mp
    ((show base w (v n) + a < b from hn).trans (hn'.trans_eq (hs.relax_affine hw)))

end Source

theorem jordan_dual (hf : f.Jordan) : f.dual.Jordan := (hf.weight 1).check

theorem jordan_zoom (hf : f.Jordan) (z : TimeGroup G) : (f.zoom z).Jordan :=
  (hf.left z).smul _

private theorem transform (T : Profile G → Profile G)
    (ht : ∀ f : Profile G, f.Jordan → (T f).Jordan)
    (hc : ∀ ⦃f⦄ ⦃v : ℕ → Profile G⦄, WTendsto v atTop f → WTendsto (T ∘ v) atTop (T f))
    (ha : a ≠ 0) (ha' : a ≠ ∞) (hT : ∀ f : Profile G, f.Jordan → J (T f) = a * J f) :
    relax J (T f) ≤ a * relax J f := by
  conv_rhs => unfold relax
  rw [ENNReal.mul_iInf_of_ne ha ha']
  refine le_iInf fun b ↦ ?_
  rw [ENNReal.mul_iInf_of_ne ha ha']
  apply le_iInf
  rintro ⟨v, hvj, hv, hb⟩
  exact relax_le ⟨T ∘ v, fun n ↦ ht _ (hvj n), hc hv,
    (((ENNReal.continuous_const_mul ha').tendsto _).comp hb).congr
      fun n ↦ (hT _ (hvj n)).symm⟩

namespace Source
variable (hs : Source h J)
include hs

theorem relax_zero : relax J 0 = 0 := by
  rw [hs.relax_eq .zero]
  simpa using hs.smul Profile.Jordan.zero 0

theorem relax_dual (f : Profile G) : relax J f.dual = relax J f := by
  have H (f : Profile G) : relax J f.dual ≤ relax J f := by
    rw [← one_mul (relax J f)]
    exact transform Profile.dual (fun _ ↦ jordan_dual) (fun _ _ h ↦ h.dual)
      one_ne_zero ENNReal.one_ne_top (fun _ h ↦ by rw [hs.dual h, one_mul])
  exact le_antisymm (H _) (by simpa using H f.dual)

theorem relax_smul (f : Profile G) (c : ℝ≥0) :
    relax J (c • f) = (c : ℝ≥0∞)^2 * relax J f := by
  by_cases hc : c = 0
  · simp [hc, hs.relax_zero]
  have H (f : Profile G) (c : ℝ≥0) (hc : c ≠ 0) :
      relax J (c • f) ≤ (c : ℝ≥0∞)^2 * relax J f :=
    transform (c • ·) (fun _ h ↦ h.smul c) (fun _ _ h ↦ h.const_smul c)
      (by simpa) (by finiteness) (fun _ h ↦ hs.smul h c)
  refine le_antisymm (H _ _ hc) ?_
  have hh := H (c • f) c⁻¹ (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, ENNReal.coe_inv hc, ← ENNReal.inv_pow] at hh
  exact (mul_le_mul_right hh _).trans_eq
    (ENNReal.mul_inv_cancel_left (by simpa) (by finiteness))

theorem relax_zoom (f : Profile G) (z : TimeGroup G) :
    relax J (f.zoom z) = ENNReal.ofReal ((scale z)⁻¹) * relax J f := by
  have ha (z : TimeGroup G) := inv_pos.mpr (scale_pos z)
  have H (f : Profile G) (z : TimeGroup G) :
      relax J (f.zoom z) ≤ ENNReal.ofReal ((scale z)⁻¹) * relax J f :=
    transform (fun f ↦ f.zoom z) (fun _ h ↦ jordan_zoom h z)
      (fun _ _ h ↦ h.zoom tendsto_const_nhds) (ENNReal.ofReal_pos.mpr (ha z)).ne'
      ENNReal.ofReal_ne_top (fun _ h ↦ hs.zoom h z)
  refine le_antisymm (H _ _) ?_
  have hh := H (f.zoom z) z⁻¹
  rw [Profile.zoom_zoom, inv_mul_cancel, Profile.zoom_one, scale_inv, inv_inv] at hh
  rw [ENNReal.ofReal_inv_of_pos (scale_pos z)]
  exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr (scale_pos z)).ne'
    ENNReal.ofReal_ne_top).mpr hh

theorem restrict (hr : Restriction J) : Restriction (relax J) := by
  intro k hk a b ha hb h f g hf hg
  rw [hs.relax_eq hk] at h
  rw [hs.relax_eq hf, hs.relax_eq hg]
  simp_rw [hs.relax_eq (hf.add (jordan_zoom hg _))]
  exact hr k hk a b ha hb h f g hf hg

end Source

/-- Analytic inputs for the sharp convolution bound. -/
structure Regular (E : Profile G → ℝ≥0∞) : Prop where
  lsc : WLowerSemicontinuous E
  zero : E 0 = 0
  dual (f : Profile G) : E f.dual = E f
  smul (f : Profile G) (c : ℝ≥0) : E (c • f) = (c : ℝ≥0∞)^2 * E f
  zoom (f : Profile G) (z : TimeGroup G) : E (f.zoom z) = ENNReal.ofReal ((scale z)⁻¹) * E f
  approx {f : Profile G} : E f ≠ ∞ → Costs E f (E f)
  restrict : Restriction E

theorem Source.regular [SecondCountableTopology G] [T2Space G] [RecoveryTheory.{u}]
    (hs : Source h J) (hr : Restriction J) : Regular (relax J) :=
  ⟨hs.wlsc, hs.relax_zero, hs.relax_dual, hs.relax_smul, hs.relax_zoom,
    fun h ↦ hs.approx h, hs.restrict hr⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Law

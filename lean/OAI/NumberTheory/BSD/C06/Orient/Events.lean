module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# Picking events for frame orientation

Ordinary measure-theoretic parts of the conditioning argument:
find a live event of positive mass, and later a suitable rectangle.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Orient

open MeasureTheory Filter Topology Set

variable {X : Type*} [MeasurableSpace X]

section

variable {μ : Measure X} [IsProbabilityMeasure μ]

private lemma ae_one {f : X → ℝ}
    (hf : Integrable f μ) (hle : ∀ x, f x ≤ 1) (h : ∫ x, f x ∂μ = 1) :
    ∀ᵐ x ∂μ, f x = 1 := by
  have hi : Integrable (fun x => 1 - f x) μ := (integrable_const _).sub hf
  have hz : ∫ x, 1 - f x ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hf, h]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun x => sub_nonneg.mpr (hle x)) hi).mp hz]
    with _ hx using (sub_eq_zero.mp hx).symm

/-- A positive-mass live event, using backtrack ≤1 and the three means. -/
lemma positive_live {a b p : X → ℝ}
    (ia : Integrable a μ) (ib : Integrable b μ) (ip : Integrable p μ)
    (la : ∀ x, a x ≤ 1) (lb : ∀ x, b x ≤ 1)
    (ma : ∫ x, a x ∂μ = 1) (mb : ∫ x, b x ∂μ = 1) (mp : ∫ x, p x ∂μ < 1) :
    ∃ r < 1, 0 < μ {x | a x = 1 ∧ b x = 1 ∧ p x < r} := by
  obtain ⟨r,lo,hi⟩ := exists_between mp
  refine ⟨r,hi, pos_iff_ne_zero.mpr (fun hn => lo.not_ge ?_)⟩
  have bad : ∀ᵐ x ∂μ, ¬ (a x = 1 ∧ b x = 1 ∧ p x < r) := by
    simpa only [ae_iff, not_not]
  have low : (fun _ => r) ≤ᵐ[μ] p := by
    filter_upwards [ae_one ia la ma, ae_one ib lb mb, bad] with x ha hb h
      using le_of_not_gt fun hx => h ⟨ha,hb,hx⟩
  simpa using integral_mono_ae (integrable_const r) ip low

end

variable {Y : Type*}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
variable [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- Choose small rectangle U × W for conditioning. If both copies lie in U and
the frame-change is in W⁻¹ W (or an appropriate open neighborhood V),
then the score condition holds. -/
lemma rectangle {live : Set X} (hl : MeasurableSet live)
    {l r : Y → X} {rot : Y → G} {ok : Y → Prop}
    (loc : ∀ x ∈ live, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 (1 : G),
      ∀ y : Y, l y ∈ U ∩ live → r y ∈ U ∩ live → rot y ∈ V → ok y)
    {μ : Measure (X × G)} (hμ : 0 < μ univ)
    (hlive : ∀ᵐ p ∂μ, p.1 ∈ live) :
    ∃ (U : Set X) (W V : Set G), MeasurableSet U ∧ MeasurableSet W ∧
      MeasurableSet V ∧ 0 < μ (U ×ˢ W) ∧ (∀ g ∈ W, ∀ h ∈ W, g⁻¹ * h ∈ V) ∧
      ∀ y, l y ∈ U → r y ∈ U → rot y ∈ V → ok y := by
  have : (ae μ).NeBot := ae_neBot.mpr (Measure.measure_univ_pos.mp hμ)
  obtain ⟨⟨x,g⟩,hx,hs⟩ := (hlive.and (eventually_mem_set.mpr Measure.support_mem_ae)).exists
  obtain ⟨U,hU,V,hV,good⟩ := loc x hx
  let region := {p : G × G | p.1⁻¹ * p.2 ∈ interior V}
  have ro : IsOpen region :=
    isOpen_interior.preimage (continuous_fst.inv.mul continuous_snd)
  have rg : (g,g) ∈ region := by
    simpa [region] using mem_interior_iff_mem_nhds.mpr hV
  have hr := ro.mem_nhds rg
  rw [nhds_prod_eq] at hr
  obtain ⟨W,hW,T,hT,hWT⟩ := mem_prod_iff.mp hr
  refine ⟨interior U ∩ live, interior (W ∩ T), interior V,
    isOpen_interior.measurableSet.inter hl, isOpen_interior.measurableSet,
    isOpen_interior.measurableSet, ?_, ?_, ?_⟩
  · refine ((Measure.mem_support_iff_forall _).mp hs _
      (prod_mem_nhds (interior_mem_nhds.mpr hU)
        (interior_mem_nhds.mpr (inter_mem hW hT)))).trans_le ?_
    apply measure_mono_ae
    filter_upwards [hlive] with p hp using fun h => ⟨⟨h.1,hp⟩,h.2⟩
  · exact fun g hg k hk => @hWT (g,k)
      ⟨(interior_subset hg).1, (interior_subset hk).2⟩
  · exact fun y h k t => good y ⟨interior_subset h.1,h.2⟩
      ⟨interior_subset k.1,k.2⟩ (interior_subset t)

end OAI.NumberTheory.BSD.C06.Orient

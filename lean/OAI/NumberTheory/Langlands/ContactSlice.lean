module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.MotionPeriod
public import OAI.NumberTheory.Langlands.LFuncBasic

/-! Positive-prime slices of contact measures (P2). -/

noncomputable section
public section

open Set MeasureTheory Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

theorem TimeGroup.HasPeriod.isOpen_tau_fiber {G : Type*} [Group G] [TopologicalSpace G]
    {D : ClosedSubgroup (TimeGroup G)} {p : ℝ} (h : HasPeriod D p) (hp : 0 < p) (t : ℝ) :
    IsOpen (tau D ⁻¹' {t}) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x (rfl : tau D x = _)
  filter_upwards [(continuous_tau D).tendsto x (Metric.ball_mem_nhds _ hp)] with y hy
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hy
  have hz := h.mem_grid (y * x⁻¹)
  rw [tau_mul, tau_inv, ← sub_eq_add_neg] at hz
  by_contra hne
  exact hy.not_ge (grid_dist hp hz (sub_ne_zero.mpr hne))

namespace Prolong

open Langlands

open Langlands.TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} (P : Prolong K ι v) (j : ℕ+)

/-- Normalized positive slice of contact at a prolongation. -/
@[expose] def primeSlice : Measure P.D :=
  (ENNReal.ofReal v.logNorm)⁻¹ •
    (P.fieldContact.comap Subtype.val).restrict (tau P.D ⁻¹' {primeTimeK (v, j)})

theorem fieldContact_map_comap {v : Place F} (P : Prolong K ι v) :
    (P.fieldContact.comap (Subtype.val (p := (· ∈ P.D)))).map Subtype.val = P.fieldContact := by
  have h : MeasurableEmbedding (Subtype.val : P.D → ZF K ι) :=
    MeasurableEmbedding.subtype_coe P.D.isClosed'.measurableSet
  rw [h.map_comap, Subtype.range_coe_subtype]
  exact Measure.restrict_eq_self_of_ae_mem P.good_fieldContact.ae_mem

theorem smul_map_primeSlice :
    ENNReal.ofReal v.logNorm • (P.primeSlice j).map Subtype.val =
      P.fieldContact.restrict {z | z.1.toAdd = primeTimeK (v, j)} := by
  rw [primeSlice, Measure.map_smul _ measurable_subtype_coe.aemeasurable, smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr v.logNorm_pos).ne' (by finiteness), one_smul]
  conv_rhs => rw [← P.fieldContact_map_comap]
  rw [Measure.restrict_map measurable_subtype_coe
    (measurableSet_eq_fun continuous_fst.toAdd.measurable measurable_const)]
  rfl

private lemma support_smul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {c : ℝ≥0∞} (hc : 0 < c) :
    (c • μ).support = μ.support := by
  ext x
  simp [Measure.mem_support_iff_forall, pos_iff_ne_zero, hc.ne']

theorem support_primeSlice :
    (P.primeSlice j).support = tau P.D ⁻¹' {primeTimeK (v, j)} := by
  rw [primeSlice, support_smul _ (by simp)]
  refine le_antisymm (fun d hd => ?_) (fun d hd => ?_)
  · simpa only [(isClosed_singleton.preimage (continuous_tau _)).closure_eq]
      using (Measure.support_restrict_subset hd).1
  · have hp := P.pt.hasPeriod_place ι
    rw [P.place] at hp
    refine Measure.interior_inter_support
      ⟨(hp.isOpen_tau_fiber (Place.finite_period_pos v) _).interior_eq.symm ▸ hd, ?_⟩
    have hne : d.1 ≠ 1 := by
      intro he
      have ht : 0 < tau P.D d := by
        rw [show tau P.D d = _ from hd]
        exact mul_pos (by exact_mod_cast j.pos) v.logNorm_pos
      simp [tau, he] at ht
    have hs := (P.good_fieldContact.support hne).mpr d.2
    have hj : IsProperMap (Subtype.val : P.D → _) :=
      P.D.isClosed'.isClosedEmbedding_subtypeVal.isProperMap
    rw [← P.fieldContact_map_comap, GoodContact.support_map _ hj] at hs
    exact Subtype.val_injective.mem_set_image.mp hs

theorem ae_tau_primeSlice :
    ∀ᵐ d ∂P.primeSlice j, tau P.D d = primeTimeK (v, j) := by
  change tau P.D ⁻¹' {primeTimeK (v, j)} ∈ _
  rw [← support_primeSlice]
  exact Measure.support_mem_ae

end Prolong
end OAI.NumberTheory.Langlands

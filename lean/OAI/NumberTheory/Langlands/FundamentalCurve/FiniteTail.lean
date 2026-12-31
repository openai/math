module

public import OAI.NumberTheory.Langlands.FiniteContactTail.FiniteTail
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.Prime
import OAI.NumberTheory.Langlands.MotionPeriod
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.WeilDegree.RegProbability
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure
import OAI.NumberTheory.Langlands.UpperRam.RamLie

/-!
# Tail finiteness from finite local laws
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory _root_.Topology Set
open scoped Pointwise ENNReal
open _root_.Filter TimeGroup

namespace FundamentalCurve

open Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section
variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

local instance scKF {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    SecondCountableTopology (KF K ι) :=
  inferInstanceAs (SecondCountableTopology (KF K ι : Set K))

private lemma slab_ae {v : FinPlace F} (P : Prolong K ι v) :
    ∀ᵐ z ∂P.fieldContact, z.1.toAdd = 0 ∨ v.toPlace.period ≤ |z.1.toAdd| := by
  filter_upwards [P.good_fieldContact.ae_mem] with z hz
  refine or_iff_not_imp_left.mpr (grid_dist (Place.finite_period_pos v) ?_)
  rw [v.toPlace.grid_period]
  exact (P.times _).mpr ⟨z,hz,rfl⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsLie G]
  (f : KF K ι →ₜ* G)

private lemma cof [PrimeDistribution K] (T : ℝ) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ P : Prolong K ι v,
      P.fieldContact {z | |z.1.toAdd| ≤ T ∧ TimeGroup.map f z ≠ 1} = 0 := by
  have hp : ∀ᶠ v : FinPlace F in cofinite, T < v.toPlace.period := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp T)
    have h : {v : FinPlace F | v.q ≤ n}ᶜ ∈ cofinite :=
      mem_cofinite.mpr (by rw [compl_compl]; exact FinPlace.finite_q_le n)
    filter_upwards [h] with v hv
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast v.q_pos)).mpr
      (hn.trans (by exact_mod_cast lt_of_not_ge (show ¬ v.q ≤ n from hv)))
  filter_upwards [hp, eventually_goodAt f] with v hp hg P
  suffices ∀ᵐ z ∂P.fieldContact, ¬(|z.1.toAdd| ≤ T ∧ TimeGroup.map f z ≠ 1) by
    simpa only [ae_iff, not_not] using this
  filter_upwards [slab_ae P, P.good_fieldContact.ae_mem]
  rintro ⟨t,k⟩ h hD ⟨hle,hne⟩
  have ht := h.resolve_right (not_le.mpr (lt_of_le_of_lt hle hp))
  change t = 1 at ht
  subst t
  exact hne (Prod.ext rfl (hg P.pt P.place k hD))

variable [FullLocal K] [FullFiniteContact K] [T2Space G]

private lemma zero {v : FinPlace F} (P : Prolong K ι v) :
    P.fieldContact {z | z.1.toAdd = 0 ∧ TimeGroup.map f z ≠ 1} < ∞ := by
  let A := {z : ZF K ι | z.1.toAdd = 0 ∧ TimeGroup.map f z ≠ 1}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun continuous_fst.toAdd.measurable measurable_const).inter
      (((isClosed_singleton (X := TimeGroup G)).preimage
        (map_continuous (TimeGroup.map f))).measurableSet.compl)
  have h := congrArg (fun μ => μ A) (FullFiniteContact.formula P 0)
  rw [Measure.restrict_apply hA, Nat.cast_zero, zero_mul,
      inter_eq_left.mpr (fun _ hz => hz.1), Measure.smul_apply,
      mapOffOne_apply (map_continuous _).measurable hA (by simp [A])] at h
  change P.fieldContact A < ∞
  rw [h, smul_eq_mul, WeilDegree.kernelSlice, ite_eq_left rfl, Measure.add_apply]

  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨measure_lt_top _ _, ?_⟩)
  have hm : Measurable (fun x : P.W => (x, (1 : SU2))) :=
    measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm ((map_continuous _).measurable hA)]
  apply UpperRam.wildMeasure_lt_top _ (hm ((map_continuous _).measurable hA))
  filter_upwards [UpperRam.eventually_lie (f.comp
      ((ContinuousMonoidHom.snd _ _).comp P.locW))] with r hr
  rw [Set.disjoint_left]
  rintro x ⟨ht,hx⟩ hx'
  exact hx (Prod.ext ht (hr x hx'))

private lemma fin {v : FinPlace F} (P : Prolong K ι v) (T : ℝ) :
    P.fieldContact {z | |z.1.toAdd| ≤ T ∧ TimeGroup.map f z ≠ 1} < ∞ := by
  let A := {z : ZF K ι | |z.1.toAdd| ≤ T ∧ v.toPlace.period ≤ |z.1.toAdd|}
  let B := {z : ZF K ι | z.1.toAdd = 0 ∧ TimeGroup.map f z ≠ 1}
  have hA : IsCompact A := by
    have hc : Continuous (fun z : ZF K ι => |z.1.toAdd|) := continuous_fst.toAdd.abs
    refine (isProperMap_fst_of_compactSpace.isCompact_preimage
      (show IsCompact ({x | x.toAdd ∈ Icc (-T) T} : Set (Multiplicative ℝ)) from
        (isCompact_Icc : IsCompact (Icc (-T) T)))).of_isClosed_subset
        ((isClosed_le hc continuous_const).inter (isClosed_le continuous_const hc))
        (fun z hz => abs_le.mp hz.1)
  have h1 : 1 ∉ A := fun h => (Place.finite_period_pos v).not_ge (by simpa using h.2)
  have hfin := (measure_union_le (μ := P.fieldContact) A B).trans_lt
    (ENNReal.add_lt_top.mpr ⟨P.good_fieldContact.finite.lt_top hA h1, zero f P⟩)
  refine lt_of_le_of_lt (measure_mono_ae ?_) hfin
  filter_upwards [slab_ae P]
  rintro z (h|h) ⟨h1,h2⟩
  · exact Or.inr ⟨h,h2⟩
  · exact Or.inl ⟨h1,h⟩

end

public theorem finiteContactTail (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [PrimeDistribution K] [FullLocal K] [FullFiniteContact K] :
    FiniteContactTail K where
  finite P := fun f => fin f P
  eventually_zero f := cof f

end FundamentalCurve
end OAI.NumberTheory.Langlands

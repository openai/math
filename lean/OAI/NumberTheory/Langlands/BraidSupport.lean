module

public import OAI.NumberTheory.Langlands.ContactIdeal
public import OAI.NumberTheory.Langlands.Profile.Pull
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.UrysohnsLemma

/-! Contact support on an evaluation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {P : PrimePlaces R} {v : R.Place}

/-- Support of contact depth; includes 1 by convention. -/
def depthSupport (m : PrimeMotion P G) (e : v.Eval) : Set (TimeGroup G) :=
  {z | ∀ b : Profile G, b.ContactTest → 0 < b z → 0 < m.contactDepth e b}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

namespace OAI.NumberTheory.Langlands.Profile
open Filter Topology Set
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {a b : Profile G}

namespace ContactTest

theorem zero : (0 : Profile G).ContactTest :=
  ⟨continuous_const, notMem_tsupport_iff_eventuallyEq.mpr (Eventually.of_forall fun _ => rfl)⟩

theorem vanishes (ha : a.ContactTest) : ∀ᶠ z in 𝓝 (1 : TimeGroup G), a z = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp ha.off

theorem at_one (ha : a.ContactTest) : a 1 = 0 :=
  ha.vanishes.self_of_nhds

theorem mk' (hc : Continuous a) (hoff : ∀ᶠ z in 𝓝 (1 : TimeGroup G), a z = 0) :
    a.ContactTest :=
  ⟨hc, notMem_tsupport_iff_eventuallyEq.mpr hoff⟩

theorem add (ha : a.ContactTest) (hb : b.ContactTest) : (a+b).ContactTest := by
  refine mk' (ha.continuous.add hb.continuous) ?_
  filter_upwards [ha.vanishes, hb.vanishes] with z hx hy
  rw [add_apply, hx, hy, add_zero]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Profile G} (h : ∀ i ∈ s, (f i).ContactTest) :
    (∑ i ∈ s, f i).ContactTest :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

open scoped NNReal in
theorem smul (ha : a.ContactTest) (c : ℝ≥0) : (c • a).ContactTest := by
  refine mk' (continuous_const.mul ha.continuous) ?_
  filter_upwards [ha.vanishes] with z hz
  rw [smul_apply, hz, mul_zero]

theorem sub (ha : a.ContactTest) (hb : b.ContactTest) : (a-b).ContactTest := by
  refine mk' ((ha.continuous.sub hb.continuous).sup continuous_const) ?_
  filter_upwards [ha.vanishes, hb.vanishes] with z hx hy
  rw [sub_apply, hx, hy, sub_self, sup_idem]

theorem sup (ha : a.ContactTest) (hb : b.ContactTest) : (a ⊔ b).ContactTest := by
  refine mk' (ha.continuous.sup hb.continuous) ?_
  filter_upwards [ha.vanishes, hb.vanishes] with z hx hy
  rw [sup_apply, hx, hy, sup_idem]

theorem inf (ha : a.ContactTest) (hb : b.ContactTest) : (a ⊓ b).ContactTest := by
  refine mk' (ha.continuous.inf hb.continuous) ?_
  filter_upwards [ha.vanishes, hb.vanishes] with z hx hy
  rw [inf_apply, hx, hy, inf_idem]

variable [BorelSpace G]

theorem adjoint [IsTopologicalGroup G] (ha : a.ContactTest) : a.adjoint.ContactTest := by
  refine mk' ?_ ?_
  · simp only [show a.adjoint.toFun = fun z => _ from funext (adjoint_apply a)]
    exact (TimeGroup.continuous_scale.comp continuous_inv).mul (ha.continuous.comp continuous_inv)
  have t := continuous_inv.tendsto (1 : TimeGroup G)
  rw [inv_one] at t
  filter_upwards [t.eventually ha.vanishes] with z hz
  rw [adjoint_apply, hz, mul_zero]

theorem pull (ha : a.ContactTest) {H : Type} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (f : H →ₜ* G) : (a.pull f).ContactTest := by
  refine mk' (ha.continuous.comp (TimeGroup.map f).continuous) ?_
  have t := (map_continuous (TimeGroup.map f)).tendsto 1
  rw [map_one] at t
  exact t.eventually ha.vanishes

variable [T2Space G] [CompactSpace G]

theorem exists_bump {s U : Set (TimeGroup G)} (hs : IsCompact s) (h1 : 1 ∉ s)
    (hU : IsOpen U) (hsu : s ⊆ U) :
    ∃ b : Profile G, b.ContactTest ∧ (∀ z, b z ≤ 1) ∧ (∀ z ∈ s, b z = 1) ∧ tsupport b ⊆ U := by
  have h : U \ {1} ∈ 𝓝ˢ s :=
    (hU.sdiff isClosed_singleton).mem_nhdsSet.mpr (fun _ hz =>
      ⟨hsu hz, fun h => h1 ((mem_singleton_iff.mp h) ▸ hz)⟩)
  obtain ⟨V,hV,hsv,hvu⟩ := hs.exists_isOpen_closure_subset h
  obtain ⟨f,hf,hf',hk,hb⟩ := exists_continuous_one_zero_of_isCompact hs
    hV.isClosed_compl (disjoint_compl_right.mono_left hsv)
  have ht : tsupport f ⊆ U \ {1} :=
    (closure_mono (show Function.support f ⊆ V from
      fun z hz => by_contradiction (fun h => hz (hf' h)))).trans hvu
  refine ⟨⟨f, .of_continuous f.continuous hk, fun z => (hb z).1⟩,
    ⟨f.continuous, fun hz => (ht hz).2 rfl⟩, fun z => (hb z).2, fun _ hz => hf hz,
    fun _ hz => (ht hz).1⟩

theorem exists_pos {U} {z : TimeGroup G} (hU : IsOpen U) (hz : z ∈ U) (hne : z ≠ 1) :
    ∃ b : Profile G, b.ContactTest ∧ tsupport b ⊆ U ∧ 0 < b z := by
  obtain ⟨b,hb,_,h1,ht⟩ := exists_bump isCompact_singleton (Ne.symm hne) hU
    (singleton_subset_iff.mpr hz)
  exact ⟨b,hb,ht,by rw [h1 z rfl]; exact zero_lt_one⟩

end ContactTest
end OAI.NumberTheory.Langlands.Profile

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open _root_.MeasureTheory Filter Topology Set Profile

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {P : PrimePlaces R} {v : R.Place} (m : PrimeMotion P G) (e : v.Eval)

theorem one_mem_depthSupport : 1 ∈ m.depthSupport e :=
  fun _ hb h => (h.ne' hb.at_one).elim

theorem isClosed_depthSupport : IsClosed (m.depthSupport e) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  change ¬ (∀ b : Profile G, _) at hz
  push Not at hz
  obtain ⟨b,hb,hbz,h⟩ := hz
  filter_upwards [(isOpen_lt continuous_const hb.continuous).mem_nhds hbz] with y hy
  exact fun hy' => (hy' b hb hy).not_ge h

variable {m e}

theorem exists_depth_pos [T2Space G] {z U} (hz : z ∈ m.depthSupport e) (hne : z ≠ 1)
    (hU : U ∈ 𝓝 z) :
    ∃ b : Profile G, b.ContactTest ∧ tsupport b ⊆ U ∧ 0 < m.contactDepth e b := by
  obtain ⟨V,hV,hVo,hVz⟩ := mem_nhds_iff.mp hU
  obtain ⟨b,hb,ht,h⟩ := ContactTest.exists_pos hVo hVz hne
  exact ⟨b,hb,ht.trans hV,hz b hb h⟩

/-- When represented on compact tests, the contact support is exactly
ordinary measure support, with 1 adjoined. -/
theorem depthSupport_eq [T2Space G] {μ : Measure (TimeGroup G)}
    (h : ∀ b : Profile G, b.ContactTest →
      m.contactDepth e b = ∫⁻ z, ENNReal.ofReal (b z) ∂μ) :
    m.depthSupport e = insert 1 μ.support := by
  ext z
  rw [mem_insert_iff, Measure.mem_support_iff_forall]
  constructor
  · intro hz
    refine or_iff_not_imp_left.mpr (fun hne U hU => ?_)
    obtain ⟨b,hb,ht,hp⟩ := exists_depth_pos hz hne hU
    rw [h b hb, lintegral_pos_iff_support (b.measurable.ennreal_ofReal)] at hp
    refine hp.trans_le (measure_mono fun x hx => ht (subset_tsupport b ?_))
    exact fun hz => hx (by dsimp; rw [hz, ENNReal.ofReal_zero])
  · rintro (rfl|hz)
    · exact one_mem_depthSupport m e
    · intro b hb hp
      rw [h b hb, lintegral_pos_iff_support (b.measurable.ennreal_ofReal)]
      apply hz
      filter_upwards [(isOpen_lt continuous_const hb.continuous).mem_nhds hp] with x hx
      exact (ENNReal.ofReal_pos.mpr hx).ne'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

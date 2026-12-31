module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Lightbox
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import OAI.NumberTheory.Langlands.UFrame.SpotSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Lifting spots

For finite-measure phase spaces projective maps with matching distributions
can lift all spots. There is a minor issue in that spots also look at
non-measurable sets. We use that these phase spaces are standard Borel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory
open scoped ENNReal

open Set

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma preserving_all [StandardBorelSpace X] [StandardBorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} {f : X → Y}
    (p : MeasurePreserving f μ ν) (s : Set Y) :
    μ (f ⁻¹' s) = ν s := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  apply le_antisymm
  · rw [←p.map_eq]
    exact Measure.le_map_apply p.measurable.aemeasurable s
  let t := toMeasurable μ (f ⁻¹' s)
  let g (x : X) := (x, f x)
  let ρ := μ.map g
  let C := {q : X × Y | q.1 ∉ t ∧ f q.1 = q.2}
  have hc : MeasurableSet C :=
    ((measurableSet_toMeasurable ..).compl.preimage measurable_fst).inter
      (measurableSet_eq_fun (p.measurable.comp measurable_fst) measurable_snd)
  refine ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_
  obtain ⟨K,sub,ck,d⟩ := hc.exists_isCompact_sdiff_lt (measure_ne_top ρ C) (ENNReal.coe_pos.mpr he).ne'
  let T := (Prod.snd '' K)ᶜ
  have st : s ⊆ T := by
    rintro _ h ⟨q,hq,rfl⟩
    exact (sub hq).1 (subset_toMeasurable μ (f ⁻¹' s)
      (show f q.1 ∈ s from (sub hq).2.symm ▸ h))
  have mt : MeasurableSet T := (ck.image continuous_snd).measurableSet.compl
  refine (measure_mono st).trans ?_
  rw [← p.measure_preimage mt.nullMeasurableSet]
  have inc : f ⁻¹' T ⊆ t ∪ g ⁻¹' (C \ K) := by
    intro x hx
    by_cases e : x ∈ t
    · exact .inl e
    · exact .inr ⟨⟨e,rfl⟩,fun h => hx ⟨_,h,rfl⟩⟩
  have d' := (Measure.le_map_apply
    (measurable_id.prodMk p.measurable).aemeasurable _).trans d.le
  exact (measure_mono inc).trans ((measure_union_le ..).trans
    (add_le_add (measure_toMeasurable _).le d'))
end

section
variable {I : Type*} {U : UFrame I}
  {X : I → Type*} [∀ i, MeasurableSpace (X i)] {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
  {μ : ∀ i, Measure (X i)} {ν : ∀ i, Measure (Y i)}

lemma lift_spot
    [∀ i, StandardBorelSpace (X i)] [∀ i, StandardBorelSpace (Y i)]
    (w : U.Spot ν) {b : ∀ i, Set (Y i)} {f : ∀ i, X i → Y i}
    (mem : ∀ᶠ z in w.f, z.2 ∈ b z.1)
    (h : ∀ᶠ i in U.f, IsFiniteMeasure (μ i) ∧ MeasurableSet (b i) ∧
      MeasurePreserving (f i) (μ i) ((ν i).restrict (b i))) :
    ∃ v : U.Spot μ, Tendsto (fun z => (⟨z.1, f z.1 z.2⟩ : Sigma Y)) v.f w.f := by
  let g (z : Sigma X) : Sigma Y := ⟨z.1, f z.1 z.2⟩
  have incl : w.f ≤ map g (U.tail μ) := by
    intro s hs
    have e : ∀ᶠ z in U.tail ν, z.2 ∈ b z.1 → z ∈ s := by
      rw [UFrame.eventually_tail]
      have e : ∀ᶠ z in U.tail μ, g z ∈ s := hs
      apply (UFrame.eventually_tail.mp e).congr'
      filter_upwards [h] with i h
      have := h.1
      let t := {y : Y i | (⟨i,y⟩ : Sigma Y) ∉ s}
      change μ i (f i ⁻¹' t) = ν i _
      rw [preserving_all h.2.2,Measure.restrict_apply' h.2.1]
      congr 1; ext; simp [t,and_comm]
    exact mem.mp (w.le_tail e)
  let F := U.tail μ ⊓ comap g w.f
  have : F.NeBot := by
    rw [show F = _ from rfl,neBot_inf_comap_iff_map,inf_eq_right.mpr incl]
    infer_instance
  exact ⟨⟨Ultrafilter.of F,(Ultrafilter.of_le _).trans inf_le_left⟩,
    tendsto_iff_comap.mpr ((Ultrafilter.of_le F).trans inf_le_right)⟩
end

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

structure Ribbon.Fits (r : Ribbon R) (C : Lightbox R) : Prop where
  lo : -C.span ≤ r.lo
  hi : r.hi ≤ C.span
  width : r.width < C.span

lemma Ribbon.Fits.mirror {r : Ribbon R} {C : Lightbox R} (h : r.Fits C) : r.mirror.Fits C :=
  ⟨neg_le_neg h.hi, neg_le.mp h.lo, by rw [Ribbon.width_mirror]; exact h.width⟩

namespace Stills
variable (U : UFrame I) (C : I → Lightbox R)

lemma fits (l : Tendsto (fun i => (C i).span) U.f atTop) (r : Ribbon R) :
    ∀ᶠ i in U.f, r.Fits (C i) := by
  filter_upwards [l.eventually (eventually_ge_atTop (-r.lo)),
    l.eventually (eventually_ge_atTop r.hi),l.eventually (eventually_gt_atTop r.width)]
    with i lo hi wid using ⟨neg_le.mp lo,hi,wid⟩

abbrev Clock (C : I → Lightbox R) := (Σ i, (C i).Time)
abbrev Sheet (C : I → Lightbox R) := (Σ i, (C i).Face)
def readout (s : Clock C) : R.Time := (C s.1).blur s.2
def record (r : Ribbon R) (s : Sheet C) : Clock C := ⟨s.1,(C s.1).pose r s.2⟩

lemma lift_window (r : Ribbon R) (h : ∀ᶠ i in U.f, r.Fits (C i))
    (w : U.Spot (fun i => (C i).clock)) {z} (hz : z ∈ r.band)
    (l : Tendsto (readout C) w.f (𝓝 z)) :
    ∃ v : U.Spot (fun i => (C i).window r), Tendsto (record C r) v.f w.f := by
  have : ∀ i, StandardBorelSpace (C i).G := fun i => by
    let := TopologicalSpace.metrizableSpaceMetric (C i).G
    infer_instance
  have : StandardBorelSpace (Multiplicative ℝ) := inferInstanceAs (StandardBorelSpace ℝ)
  have : ∀ i, StandardBorelSpace (C i).Arm := fun i => by
    exact (measurableSet_phaseSet _ _).standardBorel
  refine lift_spot (μ := fun i => (C i).window r) (f := fun i => (C i).pose r)
    (b := fun i => (C i).times r) w (l (r.isOpen_band.mem_nhds hz)) ?_
  filter_upwards [h] with i hi
  exact ⟨inferInstance,(C i).meas_times r,(C i).window_pose hi.width⟩

lemma window_hit (r : Ribbon R) (v : U.Spot (fun i => (C i).window r)) :
    ∀ᶠ s in v.f, s.2 ∈ (C s.1).event r :=
  v.of_ae (Eventually.of_forall fun i => (C i).window_mem r)

lemma window_pitch (r : Ribbon R) (v : U.Spot (fun i => (C i).window r)) :
    ∃ z : R.Time, z.1.toAdd ∈ Icc r.lo r.hi ∧
      Tendsto ((readout C) ∘ record C r) v.f (𝓝 z) := by
  let s : Set R.Time := {x | x.toAdd ∈ Icc r.lo r.hi} ×ˢ univ
  have hc : IsCompact s :=
    (show IsCompact _ from (isCompact_Icc (a := r.lo) (b := r.hi))).prod isCompact_univ
  let u := v.1.map ((readout C) ∘ record C r)
  have mem : s ∈ u := (window_hit U C r v).mono fun i hi =>
    ⟨Ioo_subset_Icc_self ((C i.1).pose_mem r hi).1, trivial⟩
  obtain ⟨z,hz,l⟩ := hc.ultrafilter_le_nhds' _ mem
  exact ⟨z,hz.1,l⟩

lemma window_leg (r : Ribbon R) (h : ∀ᶠ i in U.f, r.Fits (C i))
    (v : U.Spot (fun i => (C i).window r)) :
    ∃ n, ∀ᶠ s in v.f, (C s.1).pose r s.2 = (C s.1).leg n s.2 := by
  have e : ∀ᶠ s in v.f, ∃ n ∈ Icc (-1:ℤ) 1, (C s.1).pose r s.2 = (C s.1).leg n s.2 := by
    filter_upwards [v.fst.eventually h, window_hit U C r v] with i hi hm
    exact ⟨_,(C i.1).slip_small r hi.lo hi.hi hm,rfl⟩
  obtain ⟨n,-,hn⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Icc _ _)).mp e
  exact ⟨n,hn⟩

abbrev axes := fun i => (C i).axis
abbrev fronts := fun i => (C i).front
abbrev windows (r : Ribbon R) := fun i => (C i).window r
abbrev clocks := fun i => (C i).clock

lemma view_window (r : Ribbon R) (h : ∀ᶠ i in U.f, r.Fits (C i)) :
    U.Slide (windows C r) (clocks C) (fun i => (C i).pose r) := by
  refine UFrame.Slide.of_map_le 1 ?_
  filter_upwards [h] with i hi
  have p := (C i).window_pose hi.width
  refine ⟨p.measurable,?_⟩
  rw [p.map_eq,ENNReal.coe_one,one_smul]
  exact Measure.restrict_le_self

lemma wing_window (r : Ribbon R) (h : ∀ᶠ i in U.f, r.Fits (C i)) (b : Bool) :
    U.Slide (windows C r) (axes C) (fun i => (C i).coord b) := by
  refine UFrame.Slide.of_map_le r.area.toNNReal ?_
  filter_upwards [h] with i hi
  exact ⟨(C i).meas_coord _,((C i).window_coord hi.width b).map_eq.le⟩

lemma swap_window (r : Ribbon R) :
    U.Slide (windows C r) (windows C r.mirror) (fun _ => Prod.swap) := by
  refine UFrame.Slide.of_map_le 1 (Eventually.of_forall fun i => ?_)
  rw [ENNReal.coe_one,one_smul]
  exact ⟨measurable_swap,((C i).window_swap r).map_eq.le⟩

lemma wing_front (b : Bool) :
    U.Slide (fronts C) (axes C) (fun i => (C i).coord b) := by
  refine UFrame.Slide.of_map_le 1 (Eventually.of_forall fun i => ?_)
  rw [ENNReal.coe_one,one_smul]
  exact ⟨(C i).meas_coord _,((C i).front_coord b).map_eq.le⟩

lemma swap_front :
    U.Slide (fronts C) (fronts C) (fun _ => Prod.swap) := by
  refine UFrame.Slide.of_map_le 1 (Eventually.of_forall fun i => ?_)
  rw [ENNReal.coe_one,one_smul]
  exact ⟨measurable_swap,(C i).front_swap.map_eq.le⟩

end Stills
end OAI.NumberTheory.Langlands.BlochKato.SR

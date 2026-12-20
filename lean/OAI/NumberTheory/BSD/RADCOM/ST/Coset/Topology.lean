module

public import OAI.NumberTheory.BSD.RADCOM.ST.Z
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Instances.CantorSet

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset
open Set Function Filter Topology

section Cosets

variable {G : Type*} [MetricSpace G] [Group G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma inverse_representative (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    ∃ f : G ⧸ K → G, Measurable f ∧ ∀ g : G, f (QuotientGroup.mk g) * g ∈ K := by
  let : IsClosed (K : Set G) := hK
  let := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨t, ht, hts⟩ := exists_nat_bool_continuous_surjective_of_compact G
  let g := t ∘ cantorSetHomeomorphNatToBool
  have hg : Continuous g := ht.comp cantorSetHomeomorphNatToBool.continuous
  let p := (QuotientGroup.mk : G → G ⧸ K) ∘ g
  have hp : Continuous p := QuotientGroup.continuous_mk.comp hg
  have hps : Surjective p := QuotientGroup.mk_surjective.comp
    (hts.comp cantorSetHomeomorphNatToBool.surjective)
  choose s hs hs' using fun y =>
    ((isClosed_singleton (x := y)).preimage hp).isCompact.exists_isMinOn (hps y)
      continuous_subtype_val.continuousOn
  have sm : Measurable s := by
    suffices Measurable (fun y => (s y).val) from this.subtype_mk
    refine measurable_of_Iic fun x => ?_
    have e : (fun y => (s y).val) ⁻¹' Iic x = p '' (Subtype.val ⁻¹' Iic x) := by
      ext y
      constructor
      · exact fun hy => ⟨s y, hy, hs y⟩
      · rintro ⟨a, ha, e⟩
        exact le_trans (show (s y).val ≤ a.val from hs' y (show a ∈ _ from e)) ha
    rw [e]
    exact ((isClosed_Iic.preimage continuous_subtype_val).isCompact.image hp).isClosed.measurableSet
  exact ⟨(Inv.inv ∘ g) ∘ s, hg.inv.measurable.comp sm,
    fun x => QuotientGroup.eq.mp (show p _ = _ from hs _)⟩

end Cosets

section Tapers

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Simultaneous compactly supported tapers covering a compact set. -/
lemma two_tapers [LocallyCompactSpace X]
    {K U V : Set X} (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V)
    (h : K ⊆ U ∪ V) :
    ∃ b b' : C(X, ℝ),
      HasCompactSupport b ∧ tsupport b ⊆ U ∧ (∀ x, b x ∈ Icc 0 1) ∧
      HasCompactSupport b' ∧ tsupport b' ⊆ V ∧ (∀ x, b' x ∈ Icc 0 1) ∧
      ∀ x ∈ K, b x = 1 ∨ b' x = 1 := by
  obtain ⟨A, B, hA, hB, hau, hbv, heq⟩ := hK.binary_compact_cover hU hV h
  obtain ⟨b, one, cb, sb, rb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hA hU hau
  obtain ⟨b', one', cb', sb', rb'⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hB hV hbv
  refine ⟨b, b', cb, sb, rb, cb', sb', rb', ?_⟩
  rw [heq]
  rintro x (hx | hx)
  · exact .inl (one hx)
  · exact .inr (one' hx)

end Tapers

/-- Uniform collar for two closed inverse images under small perturbation. -/
lemma collar {X G A : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [T2Space G] [CompactSpace G] [TopologicalSpace A]
    {F F' : Set X} (hF : IsClosed F) (hF' : IsClosed F') (disj : Disjoint F F')
    {c : A × G → X} (hc : Continuous c) (a : A) :
    ∃ (J : Set G) (U : Set G), IsCompact J ∧ IsOpen U ∧ J ⊆ U ∧
      ∀ᶠ s in 𝓝 a, ∀ g : G, (c (s,g) ∈ F → g ∈ J) ∧ (c (s,g) ∈ F' → g ∉ U) := by
  let d : G → X := fun g => c (a,g)
  have hd : Continuous d := hc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨U, hU, Fsub, clsub⟩ := normal_exists_closure_subset (hF.preimage hd)
    (hF'.preimage hd).isOpen_compl (preimage_mono disj.subset_compl_right)
  obtain ⟨W, hW, FW, JW⟩ := normal_exists_closure_subset (hF.preimage hd) hU Fsub
  let S : Set (A × G) := ((c ⁻¹' F)ᶜ ∪ Prod.snd ⁻¹' W) ∩
    ((c ⁻¹' F')ᶜ ∪ Prod.snd ⁻¹' (closure U)ᶜ)
  have hS : IsOpen S :=
    ((hF.preimage hc).isOpen_compl.union (hW.preimage continuous_snd)).inter
      ((hF'.preimage hc).isOpen_compl.union
        (isClosed_closure.isOpen_compl.preimage continuous_snd))
  have h : {a} ×ˢ (univ : Set G) ⊆ S := by
    rintro ⟨s,g⟩ ⟨hs, -⟩
    obtain rfl : s = a := hs
    refine ⟨?_, ?_⟩
    · by_cases hg : d g ∈ F
      · exact .inr (FW hg)
      · exact .inl hg
    · by_cases hg : g ∈ closure U
      · exact .inl (clsub hg)
      · exact .inr hg
  obtain ⟨u,v,hou,_,hau,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hS h
  refine ⟨closure W, U, isClosed_closure.isCompact, hU, JW, ?_⟩
  filter_upwards [hou.mem_nhds (hau rfl)] with s hs g
  obtain ⟨h₁, h₂⟩ : (s,g) ∈ S := hsub ⟨hs, hv trivial⟩
  exact ⟨fun h => h₁.elim (fun nh => False.elim (nh h)) (fun m => subset_closure m),
    fun h => h₂.elim (fun nh => False.elim (nh h)) (fun nm m => nm (subset_closure m))⟩

section Time

open MeasureTheory

variable {G : QGroup}

lemma support_time {μ : Measure (Z G)}
    (marginal : MeasurePreserving Z.t μ volume) (s : ℝ) :
    ∃ z ∈ μ.support, Z.t z = s := by
  have hct : IsClosedMap (Z.t : Z G → ℝ) :=
    isClosedMap_fst_of_compactSpace.comp Z.equivProd.toHomeomorph.isClosedMap
  have hc := hct _ μ.isClosed_support
  change s ∈ Z.t '' μ.support
  apply Measure.support_subset_of_isClosed (μ := volume) hc
  · rw [← marginal.map_eq, mem_ae_map_iff marginal.measurable.aemeasurable hc.measurableSet]
    exact mem_of_superset Measure.support_mem_ae (subset_preimage_image ..)
  · rw [Measure.support_eq_univ]
    exact mem_univ _

lemma compactSpace_coset {μ : Measure (Z G)}
    (marginal : MeasurePreserving Z.t μ volume)
    (H : Subgroup (Z G)) (hs : μ.support ⊆ H) :
    CompactSpace (Z G ⧸ H) := by
  refine Surjective.compactSpace (f := fun g : G => QuotientGroup.mk (Z.mk 0 g))
    (QuotientGroup.continuous_mk.comp (Z.continuous_mk continuous_const continuous_id)) ?_
  intro y
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨a, ha, hat⟩ := support_time marginal z.t
  have hz : Z.mk 0 (z/a).g = z/a := Z.ext (by simp [hat]) rfl
  exact ⟨(z/a).g, QuotientGroup.eq.mpr (by rw [hz]; simpa using hs ha)⟩

/--
For arbitrarily negative bands of small fixed length, separate phase masks
using just two fixed sets of phases (independent of band).
-/
lemma negative_collar {μ : Measure (Z G)}
    (marginal : MeasurePreserving Z.t μ volume)
    {X : Type*} [TopologicalSpace X] {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ μ.support, ∀ z, c (z/y) = c z)
    {F F' : Set X} (hF : IsClosed F) (hF' : IsClosed F') (disj : Disjoint F F') :
    ∃ (J : Set G) (U : Set G), IsCompact J ∧ IsOpen U ∧ J ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ t in atBot, ∀ z : Z G, z.t ∈ Ioo t (t+δ) →
        (c z ∈ F → z.g ∈ J) ∧ (c z ∈ F' → z.g ∉ U) := by
  choose y hy hty using support_time marginal
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace
    (Filter.map (fun t => (y t).g) atBot)
  have hc' : Continuous (fun p : (ℝ × G) × G =>
      c ⟨p.1.1, p.2/p.1.2⟩) := by fun_prop
  obtain ⟨J, U, hJ, hU, sub, h⟩ := collar hF hF' disj hc' (0,a)
  obtain ⟨I, hI, V, hV, h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l, δ, h0, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  have hfreq : ∃ᶠ t in atBot, (y t).g ∈ V := frequently_map.mp
    (ha.frequently (p := (· ∈ V)) hV)
  refine ⟨J, U, hJ, hU, sub, δ, h0.2, hfreq.mono ?_⟩
  rintro t ht z ⟨hz, hz'⟩
  rw [← inv _ (hy t) z]
  refine h (show ((z/y t).t, (y t).g) ∈ I ×ˢ V from ⟨hI ?_, ht⟩) z.g
  simp only [Z.t_div, hty]
  exact ⟨by linarith [h0.1], by linarith⟩

end Time

open MeasureTheory
open scoped ENNReal

lemma two_cores {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F ⊆ A, ∃ F' ⊆ Aᶜ, IsClosed F ∧ IsClosed F' ∧ ν.real (F ∪ F')ᶜ < ε := by
  have hs : ENNReal.ofReal ε / 2 ≠ 0 := by simp [hε.not_ge]
  obtain ⟨F, sF, cF, hF⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top ν _) hs
  obtain ⟨F', sF', cF', hF'⟩ := hA.compl.exists_isClosed_sdiff_lt (measure_ne_top ν _) hs
  refine ⟨F, sF, F', sF', cF, cF', ?_⟩
  rw [Measure.real, ← ENNReal.toReal_ofReal hε.le,
    ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top]
  refine (measure_mono ?_).trans_lt <| (measure_union_le (A \ F) (Aᶜ \ F')).trans_lt ?_
  · intro x hx
    by_cases h : x ∈ A
    · exact .inl ⟨h, fun h => hx (.inl h)⟩
    · exact .inr ⟨h, fun h => hx (.inr h)⟩
  · simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hF hF'

end OAI.NumberTheory.BSD.RADCOM.ST.Coset

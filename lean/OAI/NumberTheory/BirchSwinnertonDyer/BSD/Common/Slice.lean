module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Instances.CantorSet

/-!
# Continuous slices in second-countable profinite spaces
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Set Function Topology TopologicalSpace

universe u v

section
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X]

private lemma embed_real : ∃ f : X → ℝ, IsEmbedding f := by
  classical
  have : Countable (Clopens X) := Clopens.countable_iff_secondCountable.mpr inferInstance
  obtain ⟨U,hU⟩ := exists_surjective_nat (Clopens X)
  let enc : X → ℕ → Bool := fun x n => if x ∈ U n then true else false
  have he : Continuous enc := by
    refine continuous_pi fun n => Continuous.if ?_ continuous_const continuous_const
    intro x hx
    change x ∈ frontier ((U n : Clopens X) : Set X) at hx
    simp [(U n).isClopen.frontier_eq] at hx
  have hi : Injective enc := by
    intro x y h
    by_contra ne
    obtain ⟨V,hV,hx,hy⟩ := exists_isClopen_of_totally_separated ne
    obtain ⟨n,hn⟩ := hU ⟨V,hV⟩
    have hx' : x ∈ U n := hn.symm ▸ hx
    have hy' : y ∉ U n := hn.symm ▸ hy
    have := congrFun h n
    simp [enc,hx',hy'] at this
  exact ⟨_, IsEmbedding.subtypeVal.comp (cantorSetHomeomorphNatToBool.symm.isEmbedding.comp
    (he.isClosedEmbedding hi).isEmbedding)⟩

/-- An open continuous surjection from a second-countable profinite space splits.
Embed the source into ℝ, and take the minimum of each fiber: upper and lower
semicontinuity follow since the projection is both open and closed. -/
lemma exists_profinite_section {Y : Type v} [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f) (hs : Surjective f) :
    ∃ s : C(Y,X), ∀ y, f (s y) = y := by
  obtain ⟨g,hg⟩ := embed_real (X := X)
  have h (y : Y) := (show IsCompact (f ⁻¹' {y}) from
    (isClosed_singleton.preimage hf).isCompact).exists_isMinOn (hs y) hg.continuous.continuousOn
  choose s sec low using h
  refine ⟨⟨s,hg.isInducing.continuous_iff.mpr ?_⟩,sec⟩
  refine OrderTopology.continuous_iff.mpr fun a => ?_
  have e (S) (hl : IsLowerSet S) : (g ∘ s) ⁻¹' S = f '' (g ⁻¹' S) := by
    ext y
    constructor
    · exact fun hy => ⟨s y,hy,sec y⟩
    · rintro ⟨x,hx,rfl⟩
      exact hl (low (f x) (show x ∈ _ from rfl)) hx
  rw [← compl_Iic, preimage_compl, e _ (isLowerSet_Iic a), e _ (isLowerSet_Iio a)]
  exact ⟨(hf.isClosedMap _ (isClosed_Iic.preimage hg.continuous)).isOpen_compl,
    ho _ (isOpen_Iio.preimage hg.continuous)⟩

end

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]

lemma exists_quot_section (H : Subgroup G) [IsClosed (H : Set G)] :
    ∃ s : C(G ⧸ H, G), s (↑(1 : G)) = 1 ∧ ∀ x, ↑(s x) = x := by
  obtain ⟨s,h⟩ := exists_profinite_section (QuotientGroup.isQuotientMap_mk H).continuous
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
  let c := (s (↑(1 : G)))⁻¹
  have hc : c ∈ H := by simpa [c] using QuotientGroup.eq.mp (h (↑(1 : G)))
  refine ⟨⟨fun x => s x * c, s.continuous.mul continuous_const⟩,
    mul_inv_cancel _, fun x => ?_⟩
  exact (QuotientGroup.mk_mul_of_mem _ hc).trans (h x)

/-- A continuous retraction respecting right multiplication. -/
lemma exists_slice {H : Type v} [Group H] [TopologicalSpace H] [CompactSpace H]
    (i : H →ₜ* G) (hi : Injective i) :
    ∃ r : C(G,H), r 1 = 1 ∧ ∀ g h, r (g * i h) = r g * h := by
  have : IsClosed (i.range : Set G) := (isCompact_range i.continuous).isClosed
  obtain ⟨s,h₁,h⟩ := exists_quot_section i.range
  have hm (g : G) : (s ↑g)⁻¹ * g ∈ i.range := QuotientGroup.eq.mp (h ↑g)
  choose r hr using hm
  have rc : Continuous r := by
    rw [(i.continuous.isClosedEmbedding hi).isInducing.continuous_iff]
    exact (((s.continuous.comp (QuotientGroup.isQuotientMap_mk _).continuous).inv).mul
      continuous_id').congr (fun x => (hr x).symm)
  change ∀ g, i (r g) = _ at hr
  refine ⟨⟨r,rc⟩, hi ?_, fun g h => hi ?_⟩
  · change i (r 1) = _
    rw [hr, h₁, mul_one, inv_one, map_one]
  · change i (r _) = i (r g * h)
    rw [map_mul, hr, hr, QuotientGroup.mk_mul_of_mem _ (show i h ∈ i.range from ⟨_,rfl⟩),
      mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

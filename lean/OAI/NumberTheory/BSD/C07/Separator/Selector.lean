module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

namespace OAI.NumberTheory.BSD
open Set Real

/-- A measurable inverse representative of each coset. -/
public theorem exists_coset_factor {G : Type*}
    [MetricSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Group G] [IsTopologicalGroup G] (H : ClosedSubgroup G) :
    ∃ R : G → G, Measurable R ∧ (∀ g, R g * g ∈ H) ∧
      ∀ g h, h ∈ H → R (g * h) = R g := by
  obtain ⟨f, cf, sf⟩ := exists_nat_bool_continuous_surjective_of_compact G
  let e := cantorSetHomeomorphNatToBool
  let q := f ∘ e
  have cq : Continuous q := cf.comp e.continuous
  have := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let P (g : G) := {t | q t * g ∈ H}
  have cp g : IsCompact (P g) :=
    (H.isClosed'.preimage (cq.mul continuous_const)).isCompact
  have nep g : (P g).Nonempty := by
    obtain ⟨t, ht⟩ := sf.comp e.surjective (g⁻¹)
    exact ⟨t, show q t * g ∈ H by rw [show q t = _ from ht, inv_mul_cancel]; exact one_mem H⟩
  choose s hs hs' using fun g =>
    (cp g).exists_isMinOn (nep g) continuous_subtype_val.continuousOn
  change ∀ g, q (s g) * g ∈ H at hs
  refine ⟨q ∘ s, cq.measurable.comp ?_, hs, ?_⟩
  · suffices Measurable (fun g => (s g).1) from this.subtype_mk
    refine measurable_of_Iic fun x => ?_
    let U := {p : G × cantorSet | q p.2 * p.1 ∈ H ∧ p.2.1 ≤ x}
    have uc : IsClosed U :=
      (H.isClosed'.preimage ((cq.comp continuous_snd).mul continuous_fst)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
    have eU : (fun g => (s g).1) ⁻¹' Iic x = Prod.fst '' U := by
      ext g
      constructor
      · exact fun hg => ⟨(g, s g), ⟨hs g, hg⟩, rfl⟩
      · rintro ⟨⟨g,t⟩, ⟨ht,ht'⟩, rfl⟩
        exact le_trans (hs' g (show t ∈ P g from ht)) ht'
    rw [eU]
    exact (isClosedMap_fst_of_compactSpace U uc).measurableSet
  · intro g h hh
    apply congrArg q
    apply Subtype.ext
    apply le_antisymm
    · apply hs'
      change q (s g) * (g * h) ∈ H
      rw [← mul_assoc]
      exact mul_mem (hs g) hh
    · apply hs'
      change q (s (g * h)) * g ∈ H
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using mul_mem (hs (g * h)) (inv_mem hh)

end OAI.NumberTheory.BSD

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws
public import OAI.NumberTheory.Langlands.ArtinContact
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.BaseCase
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArtinProof
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Estimates
import OAI.NumberTheory.Langlands.Ram.BigJump
import OAI.NumberTheory.Langlands.Ram.ExtensionClosure
import OAI.NumberTheory.Langlands.LocalWeil.Topology
import OAI.NumberTheory.Langlands.SecondCountable

/-!
# Finite-place presentation theorem
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open MeasureTheory.Langlands

open _root_.MeasureTheory Measure Set _root_.Topology Wild UpperRam LocalWeil
open scoped Pointwise

private lemma null_index {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
    (H S : Subgroup G) (hc : IsCompact (S : Set G)) (hm : MeasurableSet (H : Set G))
    (hz : H.relIndex S = 0) : subHaar S (H : Set G) = 0 := by
  have := isCompact_iff_compactSpace.mp hc
  rw [subHaar_eq,Measure.map_apply measurable_subtype_coe hm]
  let T := H.subgroupOf S
  change haarProb S (T : Set S) = 0
  by_contra hn
  let U : OpenSubgroup S := ⟨T,T.isOpen_of_mem_nhds (g := 1) (by
    refine Filter.mem_of_superset (div_mem_nhds_one_of_haar_pos _ _
      (measurable_subtype_coe hm) (pos_iff_ne_zero.mpr hn)) ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact T.div_mem hx hy)⟩
  have hf (U : OpenSubgroup S) : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := hf U
  exact (show U.index ≠ 0 from Subgroup.FiniteIndex.index_ne_zero) hz

private lemma rich (v : FinPlace ℚ) : Rich (LocalWeil v.Comp) where
  left r := (iInf_lt_ram _ r).symm
  thin r s hr hs := by
    refine null_index (ram s) (ram r) (compact_ram _ _) ((compact_ram _ _).measurableSet) ?_
    rw [ram_eq _ s, Subgroup.relIndex_comap,map_ram]
    exact Ram.relIndex_upper_zero _ hr hs

theorem finite_exists (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [LocalLaws K] [ArtinContact K] : Nonempty (FiniteAtlas K) := by
  have := Ram.extensionLaws
  refine atlas (fun v => ?_)
  obtain ⟨S,h⟩ := rational_estimates (rat K v)
  exact baseCase S h (artin_of_atoms _ (atoms _)) (rich v)

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace

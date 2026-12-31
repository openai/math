module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack
public import OAI.NumberTheory.Langlands.GridProfile
import OAI.NumberTheory.Langlands.TimeGrid
import OAI.NumberTheory.Langlands.JordanSample

/-! Lower Darboux sums and density of pack profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace StripPack

section Grid

variable (D : JGrid (kappa G)) (hr : ∀ i, IsOpenRect (D.core i)) (a : D.ι → ℝ≥0)

/-- View the step profile as a pack. -/
abbrev ofGrid : StripPack G where
  ι := {i // a i ≠ 0}
  strip i := {
    cell := ⟨_, hr i, D.nonempty_core i⟩
    age := a i
    pos := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr i.2)
  }
  disjoint := fun _ _ h ↦ D.disjoint_core (fun e ↦ h (Subtype.ext e))

theorem profile_ofGrid : (ofGrid D hr a).profile = D.profile a := by
  ext x
  by_cases h : ∃ i, x ∈ ((ofGrid D hr a).strip i).cell.set
  · obtain ⟨i, hi⟩ := h
    rw [profile_apply_of_mem _ hi, D.profile_apply_of_mem a (i := i.val) hi]
  · rw [profile_apply_of_notMem _ (not_exists.mp h)]
    by_cases hx : ∃ i, x ∈ D.core i
    · obtain ⟨i, hi⟩ := hx
      have hz : a i = 0 := by_contradiction fun hne ↦ h ⟨⟨i, hne⟩, hi⟩
      rw [D.profile_apply_of_mem a hi, hz, NNReal.coe_zero]
    · rw [D.profile_apply_of_notMem a (not_exists.mp hx)]

end Grid

variable [T2Space G] [SecondCountableTopology G] {ε : ℝ}

theorem exists_lower_sum (f : Profile G) (P : Cell G → ℝ → Prop)
    (h : ∀ᵐ x ∂kappa G, ∀ d, 0 < d → d < f x →
      ∃ U ∈ 𝓝 x, ∀ c : Cell G, closure c.set ⊆ U → P c d)
    (hε : 0 < ε) :
    ∃ B : StripPack G, (∀ i, P (B.strip i).cell (B.strip i).age) ∧
      f.mass - ε < B.profile.mass := by
  obtain ⟨D, hD, _, hr⟩ := TimeGroup.exists_fine G
  let C (n) (i : (D n).ι) : Cell G := ⟨_, (hr n i).2, (D n).nonempty_core i⟩
  obtain ⟨n, a, ha, hm⟩ := (hD.lower_sum f.integrable (fun n i c ↦ P (C n i) c)
    (h.mono (fun x hx b hb ↦ by
      obtain ⟨d, hd, hd'⟩ := exists_between hb
      obtain ⟨U, hU, h⟩ := hx d (b.2.trans_lt hd) hd'
      filter_upwards [hD.eventually_subset hU] with n hn i hi
      exact ⟨⟨_, b.2.trans hd.le⟩, hd, h (C n i)
        ((closure_mono ((D n).core_subset i)).trans (hn i hi))⟩)) hε).exists
  refine ⟨ofGrid (D n) (fun i ↦ (hr n i).2) a, fun i ↦ ha _ i.2, ?_⟩
  rw [profile_ofGrid, JGrid.mass_profile]
  exact hm

theorem exists_minorant {f : Profile G} (hf : ∀ᵐ x ∂kappa G, LowerSemicontinuousAt f x)
    {P : Cell G → Prop} (hP : Cell.Fine P) (hε : 0 < ε) :
    ∃ B : StripPack G, (∀ i, P (B.strip i).cell ∧
        ∀ x ∈ closure (B.strip i).cell.set, (B.strip i).age < f x) ∧
      B.profile ≤ f ∧ dist B.profile f < ε := by
  obtain ⟨B, hB, hm⟩ := exists_lower_sum f (fun c d ↦ P c ∧ ∀ x ∈ closure c.set, d < f x)
    (hf.mono (fun x hx d _ hd ↦ by
      obtain ⟨U, hU, h⟩ := hP x
      refine ⟨U ∩ {y | d < f y}, inter_mem hU (lowerSemicontinuousAt_iff.mp hx d hd), ?_⟩
      exact fun c hc ↦ ⟨h c (hc.trans inter_subset_left), fun _ hy ↦ (hc hy).2⟩)) hε
  have hle := B.profile_le (fun i x hx ↦ ((hB i).2 x (subset_closure hx)).le)
  refine ⟨B, hB, hle, ?_⟩
  rw [Profile.dist_of_le hle]
  linarith

theorem exists_sample (f : Profile G) {P : Cell G → Prop} (hP : Cell.Fine P)
    (hε : 0 < ε) :
    ∃ B : StripPack G, (∀ i, P (B.strip i).cell ∧
        ∃ x ∈ (B.strip i).cell.set, (B.strip i).age = f x) ∧
      dist B.profile f < ε := by
  obtain ⟨D, hD, _, hr⟩ := TimeGroup.exists_fine G
  let Q (s : Set (TimeGroup G)) := ∀ c : Cell G, closure c.set ⊆ s → P c
  have hQ (x) : ∃ U ∈ 𝓝 x, ∀ t ⊆ U, Q t := by
    obtain ⟨U, hU, h⟩ := hP x
    exact ⟨U, hU, fun t ht c hc ↦ h c (hc.trans ht)⟩
  obtain ⟨n, ⟨a, ha, hd⟩, hn⟩ := ((hD.sample_one f hε).and
    (hD.eventually_isCompact f.hasCompactSupport Q (fun x _ ↦ hQ x))).exists
  refine ⟨ofGrid (D n) (fun i ↦ (hr n i).2) a, fun i ↦ ?_, by rwa [profile_ofGrid]⟩
  obtain ⟨x, hx, he⟩ := (ha i).resolve_left i.2
  have hm : f x ≠ 0 := he ▸ NNReal.coe_ne_zero.mpr i.2
  exact ⟨hn i ⟨x, subset_closure ((D n).core_subset i hx), subset_closure hm⟩ _
    (closure_mono ((D n).core_subset i)), x, hx, he⟩

end StripPack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

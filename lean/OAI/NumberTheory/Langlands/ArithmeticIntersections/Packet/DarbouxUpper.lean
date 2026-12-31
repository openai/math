module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell.Subdivision
import OAI.NumberTheory.Langlands.Profile.Continuous

/-! Upper Darboux sums for Jordan profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Langlands.TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

open Function Multiplicative

theorem Cell.exists_superset {K : Set (TimeGroup G)} (hK : IsCompact K) :
    ∃ c : Cell G, K ⊆ c.set := by
  obtain ⟨a, ha⟩ := ((hK.insert (1 : TimeGroup G)).image continuous_fst.toAdd).bddBelow
  obtain ⟨b, hb⟩ := ((hK.insert (1 : TimeGroup G)).image continuous_fst.toAdd).bddAbove
  let s := (toAdd ⁻¹' Ioo (a-1) (b+1)) ×ˢ (univ : Set G)
  have h : insert 1 K ⊆ s := fun x hx ↦
    ⟨⟨(sub_one_lt _).trans_le (ha ⟨x, hx, rfl⟩), (hb ⟨x, hx, rfl⟩).trans_lt (lt_add_one _)⟩, trivial⟩
  exact ⟨⟨s, ⟨_, _, _, isOpen_univ, .univ, rfl⟩, 1, h (mem_insert _ _)⟩,
    (subset_insert _ _).trans h⟩

namespace StripPack

variable [T2Space G] [SecondCountableTopology G] {f : Profile G} {P : Cell G → Prop}

theorem exists_upper_in (hf : f.Jordan) (c : Cell G) (hc : tsupport f ⊆ c.set)
    (hP : Cell.Fine P) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : StripPack G, (∀ i, P (B.strip i).cell ∧ (B.strip i).cell.set ⊆ c.set ∧
        ∀ x ∈ closure (B.strip i).cell.set, f x < (B.strip i).age) ∧
      f.toFun ≤ᵐ[kappa G] B.profile.toFun ∧
      support B.profile ⊆ c.set ∧ dist B.profile f < ε := by
  obtain ⟨g, hg, hle, hs, _, hd⟩ := hf.exists_continuous_majorant f.hasCompactSupport subset_closure
    c.isOpen hc (half_pos hε)
  obtain ⟨δ, hδ, hcost⟩ : ∃ δ, 0 < δ ∧ (c.strip δ).mass < ε/2 := by
    have h : ContinuousAt (fun δ ↦ (c.strip δ).mass) 0 := by
      simp only [Cell.mass_strip]; fun_prop
    exact ((frequently_gt_nhds 0).and_eventually
      (h.eventually (gt_mem_nhds (by simpa using half_pos hε)))).exists
  obtain ⟨D, hD⟩ := c.exists_subdivision (P := fun d ↦ P d ∧
    ∃ a, 0 < a ∧ ∀ y ∈ closure d.set, g y < a ∧ a ≤ g y + δ) (by
      intro x
      obtain ⟨U, hU, hP⟩ := hP x
      have hv : {y | |g y - g x| < δ/2} ∈ 𝓝 x := by
        simp only [← Real.dist_eq, ← Metric.mem_ball]
        exact hg.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hδ))
      refine ⟨_, inter_mem hU hv, fun d hd ↦ ⟨hP d (hd.trans inter_subset_left),
        g x + δ/2, add_pos_of_nonneg_of_pos (g.nonneg_apply _) (half_pos hδ),
        fun y hy ↦ ?_⟩⟩
      have h : |g y - g x| < δ/2 := (hd hy).2
      rw [abs_lt] at h
      constructor <;> linarith)
  choose a ha h using fun i ↦ (hD i).2
  let B := D.pack a ha
  have hB : g.toFun ≤ᵐ[kappa G] B.profile.toFun := by
    filter_upwards [D.ae_cover] with x hx
    by_cases hm : x ∈ c.set
    · obtain ⟨i, hi⟩ := hx hm
      rw [B.profile_apply_of_mem (i := i) hi]
      exact (h i x (subset_closure hi)).1.le
    · rw [show g x = 0 from by_contradiction fun he ↦ hm (hs (subset_closure he))]
      exact B.profile.nonneg_apply _
  have hB' : B.profile ≤ g + c.strip δ := B.profile_le fun i x hx ↦ by
    rw [Profile.add_apply, Cell.strip_apply, indicator_of_mem (D.subset i hx), max_eq_left hδ.le]
    exact (h i x (subset_closure hx)).2
  refine ⟨B, (fun i ↦ ⟨(hD i).1, D.subset i, fun x hx ↦ (hle x).trans_lt (h i x hx).1⟩),
    hB.mono (fun x hx ↦ (hle x).trans hx), ?_, ?_⟩
  · intro x hx
    by_contra he
    exact hx (B.profile_apply_of_notMem (fun i hi ↦ he (D.subset i hi)))
  · refine (dist_triangle _ g _).trans_lt ?_
    rw [← add_halves ε]
    apply add_lt_add _ hd
    rw [Profile.dist_eq_mass_sub_add, (Profile.mass_sub_eq_zero_iff _ _).mpr hB, add_zero]
    exact (Profile.mass_le_mass (tsub_le_iff_left.mpr hB')).trans_lt hcost

theorem exists_upper (hf : f.Jordan) (hP : Cell.Fine P) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : StripPack G, (∀ i, P (B.strip i).cell ∧
        ∀ x ∈ closure (B.strip i).cell.set, f x < (B.strip i).age) ∧
      f.toFun ≤ᵐ[kappa G] B.profile.toFun ∧
      B.profile.mass < f.mass + ε ∧ B.profile.moment < f.moment + ε := by
  obtain ⟨c, hc⟩ := Cell.exists_superset f.hasCompactSupport
  let S := {g : Profile G | support g ⊆ closure c.set}
  have hf' : f ∈ S := subset_closure.trans (hc.trans subset_closure)
  have hm : ∀ᶠ g in 𝓝[S] f, g.mass < f.mass + ε :=
    Profile.continuous_mass.continuousAt.continuousWithinAt.eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have hn : ∀ᶠ g in 𝓝[S] f, g.moment < f.moment + ε :=
    (Profile.continuousOn_moment c.isCompact f hf').eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.mp (hm.and hn)
  obtain ⟨B, hB, hle, hs, hd⟩ := exists_upper_in hf c hc hP hδ
  exact ⟨B, fun i ↦ ⟨(hB i).1, (hB i).2.2⟩, hle,
    h ⟨hd, hs.trans subset_closure⟩⟩

end StripPack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

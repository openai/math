module

public import OAI.NumberTheory.Langlands.BLine.Avg
import OAI.NumberTheory.Langlands.BLine.Logging

/-! # Trapping harmonic measure -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K] [IsAlgClosed K] {b B : Box K} {x : BLine K}

/-- After fixing a classical trap compactum C, its arbitrary neighborhoods can
catch all but small harmonic measure, with remainder on the original boundary. -/
theorem Box.exists_trap [CompleteSpace K]
    (hb : b.set ⊆ interior B.set) (hx : x ∈ b.set) {U : Set (BLine K)}
    (hU : IsOpen U) (hu : (b.bd : Set _) ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set (BLine K), IsCompact C ∧ C ⊆ range pt ∧ C ⊆ U ∩ b.set ∧
      ∀ V, IsOpen V → C ⊆ V → ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ B.set ∧
        (c.bd : Set _) ⊆ (B.bd : Set _) ∪ V ∧
        ∑ v ∈ B.bd, c.weight x v ≤ ε := by
  obtain ⟨C, hc, hp, hs, h⟩ := Box.exists_log_trap hb hx hU hu hε
  refine ⟨C, hc, hp, hs, ?_⟩
  intro V hV hv
  obtain ⟨c, hx, hc, hd, h⟩ := h V hV hv
  have hx' := interior_subset hx
  exact ⟨c, hx, hc, hd, h _ ⟨hx', fun y _ => c.weight_nonneg hx' y,
    fun _ => c.weight_of_notMem_bd x, c.sum_weight hx', fun _ ha => (c.log_eq_sum ha hx').symm⟩⟩

variable {u : BLine K → ℝ}

theorem Box.avg_le_mass (hb : x ∈ b.set) {s : Finset (BLine K)} {r M δ : ℝ} (hM : 0 ≤ M)
    (hw : ∑ v ∈ s, b.weight x v ≤ δ)
    (hu : ∀ y ∈ b.bd, y ∈ s → u y ≤ r + M)
    (hu' : ∀ y ∈ b.bd, y ∉ s → u y ≤ r) :
    b.avg u x ≤ r + δ * M := by
  classical
  apply le_add_of_sub_left_le
  rw [← b.avg_const hb r, ← b.avg_sub]
  calc
    _ ≤ ∑ y ∈ b.bd, if y ∈ s then b.weight x y * M else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      split
      · exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hu y hy ‹_›))
          (b.weight_nonneg hb y)
      · exact mul_nonpos_of_nonneg_of_nonpos (b.weight_nonneg hb y)
          (sub_nonpos.mpr (hu' y hy ‹_›))
    _ ≤ δ * M := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
        Finset.inter_subset_right (fun y _ _ => b.weight_nonneg hb y)).trans hw) hM

variable [CompleteSpace K]

/-- A compact classical bound transfers back to the box, quantitatively. -/
theorem Box.exists_trap_bound
    (hb : b.set ⊆ interior B.set) (hx : x ∈ b.set) {U : Set (BLine K)}
    (hU : IsOpen U) (hu : (b.bd : Set _) ⊆ U)
    {r t : ℝ} (hrt : r < t) (M : ℝ) :
    ∃ C : Set (BLine K), IsCompact C ∧ C ⊆ range pt ∧ C ⊆ U ∩ b.set ∧
      ∀ u : BLine K → ℝ,
        (∀ c : Box K, x ∈ interior c.set → c.set ⊆ B.set → u x ≤ c.avg u x) →
        (∀ y ∈ B.bd, u y ≤ M) → (∀ y ∈ C, ∀ᶠ z in 𝓝 y, u z ≤ r) → u x < t := by
  obtain ⟨N, hN, hn⟩ := exists_gt (max 0 (M-r)) |>.imp (fun _ h => max_lt_iff.mp h)
  obtain ⟨δ, hδ, hd⟩ := exists_between (div_pos (sub_pos.mpr hrt) hN)
  obtain ⟨C, hc, hp, hs, h⟩ := Box.exists_trap hb hx hU hu hδ
  refine ⟨C, hc, hp, hs, ?_⟩
  intro u hav hM hu
  obtain ⟨c, hx, hc, hbd, hw⟩ := h (interior {z | u z ≤ r}) isOpen_interior
    (fun y hy => mem_interior_iff_mem_nhds.mpr (hu y hy))
  calc
    u x ≤ c.avg u x := hav c hx hc
    _ ≤ r + δ * N :=
      Box.avg_le_mass (interior_subset hx) hN.le hw
        (fun y _ hy => (hM y hy).trans (sub_le_iff_le_add'.mp hn.le))
        (fun y hy hne => show y ∈ {z | u z ≤ r} from interior_subset ((hbd hy).resolve_left hne))
    _ < t := lt_sub_iff_add_lt'.mp ((lt_div_iff₀ hN).mp hd)

namespace SHPt

theorem classical_le (h : SHPt u x)
    (hu : ∀ᶠ z in x.cn, UpperSemicontinuousAt u (pt z))
    {r : ℝ} (hr : ∀ᶠ z in x.cn, u (pt z) ≤ r) : u x ≤ r := by
  by_contra! hlt
  obtain ⟨t, ht, ht'⟩ := exists_between hlt
  obtain ⟨U, hU, hav⟩ := h.local_avg
  obtain ⟨B, hBx, hB⟩ := exists_box hU
  obtain ⟨b, hbx, hb⟩ := exists_box
    (inter_mem (isOpen_interior.mem_nhds hBx) (eventually_comap.mp (hu.and hr)))
  obtain ⟨M, hM⟩ := (B.bd.finite_toSet.image u).bddAbove
  obtain ⟨C, _, hp, hs, hc⟩ := Box.exists_trap_bound (hb.trans inter_subset_left)
    (interior_subset hbx) isOpen_univ (subset_univ _) ht' M
  apply lt_irrefl (u x)
  refine hc u (fun c hx h => hav c hx (h.trans hB)) (fun y hy => hM ⟨y, hy, rfl⟩) ?_
  intro y hy
  obtain ⟨z, rfl⟩ := hp hy
  obtain ⟨hu, hr⟩ := (hb (hs hy).2).2 z rfl
  exact (hu t (hr.trans_lt ht)).mono fun _ hy => hy.le

theorem extend_eq (h : SHPt u x) (hu : ∀ᶠ z in x.cn, UpperSemicontinuousAt u (pt z))
    {f : K → ℝ} (hf : ∀ᶠ z in x.cn, f z = u (pt z)) :
    extend f x = u x := by
  rw [extend_congr (g := fun z => u (pt z)) hf]
  let S := {r | ∀ᶠ z in x.cn, u (pt z) ≤ r}
  have hlo (r) (hr : r ∈ S) : u x ≤ r := h.classical_le hu hr
  have hhi (r) (hr : u x < r) : r ∈ S :=
    ((tendsto_pt_cn x).eventually (h.upper r hr)).mono fun _ hy => hy.le
  change sInf S = _
  obtain ⟨r, hr⟩ := exists_gt (u x)
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr =>
    csInf_le ⟨u x, fun _ => hlo _⟩ (hhi r hr))
    (le_csInf ⟨r, hhi r hr⟩ hlo)

end SHPt

end OAI.NumberTheory.Langlands.BLine

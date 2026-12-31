module

public import OAI.NumberTheory.Langlands.BLine.Trap
public import OAI.NumberTheory.Langlands.BLine.Trim
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! Hop from a compact region out to a compact set of *classical* points
outside, remaining in a prescribed open set. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BLine

open Filter Set Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  [CompleteSpace K]

lemma hurdle {U S : Set (BLine K)} {x} (hU : IsOpen U) (hS : IsCompact S)
    (le : S ⊆ U) (hx : x ∈ S) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Set K, IsCompact T ∧ T ⊆ pt ⁻¹' (U \ S) ∧
      ∀ (f : K → ℝ), WPSHOn U f →
        ∀ r M : ℝ, 0 ≤ M → (∀ z, pt z ∈ U → f z ≤ r + M) →
          (∀ z ∈ T, f z ≤ r) → extend f x ≤ r + ε * M := by
  obtain ⟨b, xb, hb, hu⟩ := trim hS hx fun y hy => hU.mem_nhds (le hy)
  obtain ⟨B, hbB, hB⟩ := b.exists_larger fun y hy => hU.mem_nhds (hu hy)
  obtain ⟨C,hC,hpt,hsub,trap⟩ := Box.exists_trap hbB xb (hU.sdiff hS.isClosed)
    (fun y hy => ⟨hu (b.bd_subset hy), hb _ hy⟩) he
  refine ⟨pt ⁻¹' C, isEmbedding_pt.isCompact_iff.mpr ?_, fun z hz => (hsub hz).1, ?_⟩
  · rwa [image_preimage_eq_of_subset hpt]
  intro f hf r M hM hfM hr
  apply le_of_forall_pos_le_add
  intro t ht
  let V := {y | extend f y < r+t}
  have hV : C ⊆ interior V := by
    intro y hy
    obtain ⟨z,rfl⟩ := hpt hy
    have hz := hf _ (hsub hy).1.1
    exact mem_interior_iff_mem_nhds.mpr
      (hz.upper _ (hz.extend_pt.trans_le (hr _ hy) |>.trans_lt (lt_add_of_pos_right _ ht)))
  obtain ⟨c, xc, hc, hd, hw⟩ := trap _ isOpen_interior hV
  rw [add_right_comm r]
  have xc := interior_subset xc
  refine ((hf.mono (hc.trans hB)).extend_le_sum xc).trans
    (Box.avg_le_mass xc hM hw ?_ ?_)
  · intro y hy _
    have hy := hB (hc (c.bd_subset hy))
    refine ((hf _ hy).boundedAt.extend_le (c := r+M) ?_).trans
      (add_le_add_left (le_add_of_nonneg_right ht.le) _)
    filter_upwards [tendsto_pt_cn y (hU.mem_nhds hy)] with z hz
    exact hfM _ hz
  · intro y hy h
    exact le_of_lt (show y ∈ V from interior_subset ((hd hy).resolve_left h))

end OAI.NumberTheory.Langlands.BLine

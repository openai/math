module

public import OAI.NumberTheory.Langlands.Cyc.Chamber
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# A two-boundary harmonic barrier
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc.Chamber

open BLine Filter Topology

variable {p : ℕ} [Fact p.Prime] {o : K p} {target : Set (K p)} {T D : ℝ}

/-- To bound a cost at the center, construct on each chamber a weak
subharmonic majorant there whose ratio to width is bounded above
uniformly on the whole chamber and more tightly where tall and touching.
No coherence between chambers. -/
theorem barrier [PotentialLaw p] (ho : Good o)
    (high : ∀ r : ℝ, ∃ z ∈ target, r < v z)
    (hT : 0 < T) (hD : 0 < D)
    (A C x : ℝ)
    (h : ∀ δ > 0, ∀ H : Chamber o target T δ D,
      ∃ f, WPSHOn H.openSet f ∧ x ≤ f o ∧
        ∀ z, pt z ∈ H.openSet →
          f z ≤ C * H.width (pt z) ∧
          (T ≤ H.width (pt z) → v o ≤ v z →
            ∀ a ∈ target, Good a → Contact (D * H.width (pt z)) z a →
              f z ≤ A * H.width (pt z))) :
    x ≤ A * T := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let M := max (C-A) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let δ := ε / M
  have hδ := div_pos hε hM
  obtain ⟨H⟩ := Chamber.exists_chamber ho high hT hδ hD
  obtain ⟨f, hf, hlo, hup⟩ := h δ hδ H
  rw [← H.center]
  apply hlo.trans
  refine hf.boundPSH.compare H.box H.covers (fun z => A * H.width (pt z) + ε)
    ?_ ?_ o H.mem
  · exact fun y hy => ((H.harm y (H.covers hy)).const_mul A).add (harmAt_const _)
  intro y hy
  filter_upwards [H.collar y hy, tendsto_pt_cn y
    (H.isOpen.mem_nhds (H.covers (H.box.bd_subset hy)))]
    with z low (hz : pt z ∈ H.openSet)
  rcases low with low | ⟨tall, deep, a, ha, ga, touch⟩
  · obtain ⟨b, hb, _, bounds⟩ := H.bounded
    have pos := hb.trans (bounds _ hz).1
    apply (hup z hz).1.trans
    rw [← sub_le_iff_le_add', ← sub_mul]
    exact (mul_le_mul (le_max_left ..) low pos.le hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')
  · exact le_add_of_le_of_nonneg ((hup z hz).2 tall deep a ha ga touch) hε.le

end OAI.NumberTheory.Langlands.Cyc.Chamber

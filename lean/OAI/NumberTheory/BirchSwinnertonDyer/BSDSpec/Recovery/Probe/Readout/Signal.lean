module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Accuracy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout.Cell

/-!
Application of the stability estimates to a cell signal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

open Set Metric Filter
open scoped Topology

open Hankel

variable {d : ℕ}

structure Signal (m : Fin d → ℂ) (l : ℕ → Fin d → ℂ) (Y : ℕ → ℕ → ℂ)
    (h : ℕ → ℝ) : Prop where
  pace : Pace h
  nz : ∀ i, m i ≠ 0
  track : ∃ L, Function.Injective L ∧ Tendsto l atTop (𝓝 L)
  close : ∀ᶠ b : ℕ in atTop, ∀ n < span b,
    ‖Y b n - seq m (l b) n‖ ≤ loss b (h b) 10

variable {m L : Fin d → ℂ} {l : ℕ → Fin d → ℂ} {Y : ℕ → ℕ → ℂ} {h : ℕ → ℝ}

private lemma Signal.sample (H : Signal m l Y h) (C : ℝ) :
    ∃ B, C ≤ B ∧ ∀ᶠ b in atTop, Sample b (Y b) m (l b) B (loss b (h b) 10) := by
  obtain ⟨L,hL,hl⟩ := H.track
  obtain ⟨D,hD⟩ := (Set.finite_range (fun i => ‖m i‖⁻¹)).bddAbove
  obtain ⟨B,hB,hr⟩ := regular_basis L hL (max C D)
  refine ⟨B,(le_max_left ..).trans hB,?_⟩
  filter_upwards [hl.eventually hr, grows (B^6), grows 2,
    (loss_tendsto H.pace 12).eventually (gt_mem_nhds one_pos), H.close]
    with b hr ha hb he hc
  exact ⟨hr _ H.nz (fun i => (hD ⟨i,rfl⟩).trans (le_max_right ..)),ha,loss_nonneg,
    loss_add_left.trans_lt he,fun j hj => hc _ (hj.trans_le (span_big hb))⟩

lemma Signal.count (H : Signal m l Y h) :
    ∀ᶠ b : ℕ in atTop, readCount b (Y b) = d := by
  obtain ⟨_,_,h⟩ := H.sample 0
  exact h.mono fun _ hb => hb.count

lemma Signal.accuracy (H : Signal m l Y h)
    (hl : Tendsto l atTop (𝓝 L)) {K : Set ℂ} (hK : IsCompact K)
    (hz : ∀ z ∈ K, ∀ i, z ≠ L i) :
    ∀ᶠ b in atTop, ∀ z ∈ K,
      (botPoly d (Y b)).eval z ≠ 0 ∧
      ‖fit d (Y b) z - principal m (l b) z‖ ≤ loss b (h b) 11 := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image (continuous_id'.norm.pow d).continuousOn
  obtain ⟨B,hB,hb⟩ := H.sample C
  obtain ⟨r,hr,hsep⟩ := (hK.prod (Set.finite_range L).isCompact).exists_forall_le'
    (continuous_fst.sub continuous_snd).norm.continuousOn (a := (0:ℝ)) (by
      rintro ⟨z,_⟩ ⟨hz',i,rfl⟩; exact norm_pos_iff.mpr (sub_ne_zero.mpr (hz z hz' i)))
  let δ := min (r/2) 1
  have hδ : 0 < δ := by unfold δ; positivity
  have hclose : ∀ᶠ b in atTop, ∀ i, dist (l b i) (L i) < δ :=
    eventually_all.mpr fun i =>
      (tendsto_pi_nhds.mp hl i).eventually (ball_mem_nhds _ hδ)
  filter_upwards [hb,hclose,
    (((loss_tendsto H.pace 10).const_mul (B^13)).eventually
      (ge_mem_nhds (by rw [mul_zero]; exact pow_pos hδ d))),
    grows (B^13/δ^(d+1))]
    with b hb hc hf ha z hz
  have hs (i) : δ ≤ ‖z-l b i‖ := by
    have h : r ≤ dist z (L i) := by rw [dist_eq_norm]; exact hsep (z,L i) ⟨hz,i,rfl⟩
    rw [← dist_eq_norm]
    linarith only [hc i, show δ ≤ r/2 from min_le_left ..,
      dist_triangle z (l b i) (L i),h]
  obtain ⟨hn,he⟩ := hb.accuracy ((hC ⟨z,hz,rfl⟩).trans hB) hδ (min_le_right ..) hs hf
  refine ⟨hn,le_of_mul_le_mul_right (he.trans ?_) (pow_pos hδ _)⟩
  rw [show 11 = 10+1 from rfl, ← loss_succ (d := 10),mul_right_comm (b:ℝ)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hδ _)).mp ha) loss_nonneg

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Probe.Readout

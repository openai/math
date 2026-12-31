module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeatFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabelSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto

-- internal

/-!
# Limits for seat labels

Compactness at bounded frequency and passing to limits of frames and centers.
Shared by Mount and Tune.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount

set_option autoImplicit false
open Filter Topology

open Extensions
open Set Mat

variable {g : Mat 4} {L : Label}

def Slot (C : ℝ) (L : Label) : Prop := L.Ok ∧ L.freq ∈ Icc C⁻¹ C

lemma slot_compact {C : ℝ} (hc : 0 < C) : IsCompact {L | Slot C L} := /-impl-/ by
  apply (isCompact_closedBall (0 : Label) (max 1 C)).of_isClosed_subset
  · have e : {L | Slot C L} = Label.rows ⁻¹' {A | A.IsRot} ∩ Label.freq ⁻¹' Icc C⁻¹ C :=
      Set.ext fun _ => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(inv_pos.mpr hc).trans_le h.2.1, h.1⟩, h.2⟩⟩
    rw [e]
    exact (Mat.IsRot.isClosed.preimage Label.continuous_rows).inter
      (isClosed_Icc.preimage Label.continuous_freq)
  · intro L h
    rw [Metric.mem_closedBall, dist_zero_right, Label.norm_eq, Real.norm_of_nonneg h.1.freq_pos.le]
    have he : ∀ x : X 3, len x = 1 → ‖x‖ ≤ max 1 C :=
      fun x hx => (norm_le_len x).trans (hx.trans_le (le_max_left ..))
    exact max_le (he _ h.1.len_dir) (max_le (h.2.2.trans (le_max_right ..))
      (max_le (he _ h.1.len_e₁) (he _ h.1.len_e₂)))

lemma continuousAt_four {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {x : α} {a b c d : α → β} (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hc : ContinuousAt c x) (hd : ContinuousAt d x) :
    ContinuousAt (fun x => ![a x, b x, c x, d x]) x := /-impl-/ by
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

lemma frame_cont (hl : L.Ok) : ContinuousAt Label.frame L := /-impl-/ by
  have cons (r : ℝ) {v : Label → X 3} (hv : Continuous v) :
      ContinuousAt (fun M => X.cons r (v M)) L :=
    (X.continuous_cons.comp (continuous_const.prodMk hv)).continuousAt
  unfold Label.frame
  apply smooth_tp.continuous.continuousAt.comp
  apply continuousAt_four
  · exact Label.continuous_freq.continuousAt.smul (cons 1 Label.continuous_dir)
  · exact cons 0 Label.continuous_e₁
  · exact cons 0 Label.continuous_e₂
  · exact ((continuous_const.mul Label.continuous_freq).continuousAt.inv₀
      (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hl.freq_ne)).smul (cons (-1) Label.continuous_dir)

variable {ι : Type*} {l : Filter ι}

lemma frame_limit {c : Seat} {c' : ι → Seat} {L'}
    (hc : Coframe g c.A) (hl : L.Ok)
    (hc' : Tendsto (fun i => (c' i).A) l (𝓝 c.A)) (hl' : Tendsto L' l (𝓝 L)) :
    Tendsto (fun i => (c' i).frame (L' i)) l (𝓝 (c.frame L)) := /-impl-/
  (hc'.mat_inv hc.det_ne).mm ((frame_cont hl).tendsto.comp hl')

lemma center_limit {c : Seat} {c' : ι → Seat} {L'}
    (hc' : Tendsto (fun i => (c' i).A) l (𝓝 c.A)) (hl' : Tendsto L' l (𝓝 L)) :
    Tendsto (fun i => ((c' i).center (L' i)).2) l (𝓝 (c.center L).2) := /-impl-/
  X.continuous_tail.continuousAt.tendsto.comp
    (hc'.tp.mv
      (Label.continuous_cov.continuousAt.tendsto.comp hl'))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount

module
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
import OAI.NumberTheory.BSD.RADCOM.ST.SeparatorBridge
import OAI.NumberTheory.BSD.RADCOM.ST.Low
import OAI.NumberTheory.BSD.RADCOM.ST.Finish
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open OAI.NumberTheory.BSD.RADCOM.ST Profile Sheet Filter

variable [EvalTheory] [KernelTheory] [PrSlotTheory]
  {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}

private theorem Seeded.layer (h : F.Seeded R) : Layerable F.Test where
  inf := fun _ _ => h.k.test_inf
  sup := fun _ _ => h.k.test_sup
  bump z _ hU _ _ hh hδ := by
    obtain ⟨V, hV, D, hD⟩ := (h.sep one_pos).bump hU (add_pos hh hδ)
    obtain ⟨P, l, b, u, s, r, -⟩ := hD 0
    rw [Z.tau_zero, rt_one] at r
    exact ⟨P, ⟨r, l⟩, l, s, P.height_le_iff.mpr u,
      (lt_add_of_pos_right _ hδ).trans_le (b z (mem_of_mem_nhds hV))⟩

private theorem Seeded.dense_test (h : F.Seeded R) : Dense {P | F.Test P} :=
  (h.sep one_pos).dense_regular.mono (fun _ hp => ⟨hp.2, hp.1⟩)

omit [PrSlotTheory] in
private theorem Prefull.dist_ker_le (h : F.Prefull R) (w P Q) :
    dist (F.ker w P) (F.ker w Q) ≤ F.fam.ρ * dist P Q := by
  apply (h.k.dist_ker_le ..).trans_eq
  rw [h.haar, Intensity.δ_haar]

private theorem Prefull.vis (h : F.Prefull R) {A} (K : Profile G → W.G.Cut)
    (host : ∀ P, W.Host A (K P))
    (reg : ∀ P, F.Regular P → W.Reg A (K P))
    (lip : ∀ P Q, dist (K P) (K Q) ≤ F.fam.ρ * dist P Q) (P) :
    W.Visible A (K P) := by
  refine ⟨host P, Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
  obtain ⟨Q, hQ, d⟩ := h.dense_test.exists_dist_lt P (div_pos hε h.ρ_pos)
  exact ⟨K Q, reg Q hQ.regular, (lip ..).trans_lt ((lt_div_iff₀' h.ρ_pos).mp d)⟩

private theorem Prefull.lowCheap (h : F.Prefull R) (w) (P : Profile G) :
    W.Cheap (F.fam.T w) atTop (fun n => F.ker w (P.rt (Z.tau (-n)))) := by
  have a : W.Neutral (F.fam.T w) := h.rf.tape.neutral w
  refine tendsto_order.2 ⟨fun x hx => .of_forall (fun n => hx.trans_le (a.chargeDist_nonneg _)),
    fun ε hε => ?_⟩
  have hδ := div_pos (half_pos hε) h.ρ_pos
  have approx : ∀ᶠ n in atTop, ∃ Q,
      dist (F.ker w (P.rt (Z.tau (-n)))) (F.ker w Q) < ε/2 ∧
      F.h w Q ≤ ↑(ε/2 / F.fam.ρ : ℝ) := by
    rcases lt_or_ge 0 w with hw|hw
    · filter_upwards [(h.sep hw).low P hδ] with n ⟨Q, d, c⟩
      exact ⟨Q, (h.dist_ker_le ..).trans_lt ((lt_div_iff₀' h.ρ_pos).mp d), c⟩
    · have bot P : F.ker w P = ⊥ := by
        apply Cut.len_eq_zero.mp
        rw [h.interpolates, max_eq_right (sub_nonpos.mpr (hw.trans P.mass_nonneg)), mul_zero]
      exact .of_forall fun n => ⟨0, by simpa [bot] using half_pos hε, by
        rw [h.k.h_zero]; exact_mod_cast hδ.le⟩
  filter_upwards [approx] with n ⟨Q, d, c⟩
  have r := F.h_ne_top.mp (c.trans_lt (EReal.coe_lt_top _)).ne
  apply (a.chargeDist_le _ r).trans_lt
  rw [h.k.h_eq r, EReal.coe_le_coe_iff, div_le_div_iff_of_pos_right h.ρ_pos] at c
  exact (add_lt_add_of_lt_of_le d c).trans_eq (add_halves ε)

private theorem Prefull.approxLaw (h : F.Prefull R) : Law F where
  layerable := h.layer
  dense := h.dense_test
  visible w := h.vis _ (h.k.host_ker w) (fun _ r => h.k.reg_ker r _) (h.dist_ker_le w)
  visible_slotKer B w := h.vis _ (h.k.host_slotKer B w) (fun _ r => r.reg ..) (by
    intro P Q
    rw [h.k.dist_slotKer, h.haar, Intensity.δ_haar]
    exact mul_le_mul_of_nonneg_left (dist_inf_right_le ..) h.ρ_pos.le)
  low := h.lowCheap
  focus hw z _ hε := by
    obtain ⟨P, l, r, t, m, c⟩ := (h.sep hw).focus z hε
    rw [h.haar, Intensity.M_haar] at c
    exact ⟨P, ⟨r, l⟩, t, m, c⟩

end OAI.NumberTheory.BSD.RADCOM.PhaseRF

namespace OAI.NumberTheory.BSD.RADCOM.ST
open PhaseRF

public theorem upgrade [EvalTheory] [KernelTheory] [PrSlotTheory] [CheapService] :
    UpgradeService where
  prefull := prefull_of_haar
  law := Prefull.approxLaw

end OAI.NumberTheory.BSD.RADCOM.ST

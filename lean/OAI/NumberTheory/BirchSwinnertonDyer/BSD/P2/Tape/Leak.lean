module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Unison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Upper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap

/-!
# Pin leakage estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

namespace Tape

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]

theorem pin_leak (F : Level) (v : Place F) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (w : ℝ) (y : TimeAxis) {p q : Profile}, p.Regular F → q.Regular F →
      p ≤ q → q.mu < w → (q-p).Within F y δ →
      GapLE (sat (T.kernel w p ⊓ T.cut w (s • (Cell.place F v).pole)))
        (sat (T.kernel w q) ⊔
          (A.shiftAt F ((F.res y.g)⁻¹ • v) (y.R * s)).down _)
        (ε * y.R * (q-p).mu) := by
  rcases hs.eq_or_lt with e|g
  · refine ⟨1, one_pos, fun w y p q _ _ pq _ _ ↦ ?_⟩
    subst s
    rw [mul_zero, Shift.of_nonpos _ le_rfl, Depth.zero_down, sup_top_eq]
    exact (GapLE.of_le le_top).weaken (mul_nonneg (mul_nonneg hε.le y.R_pos.le)
      (Profile.mu_nonneg (sub_nonneg.mpr pq)))
  obtain ⟨δ,hδ,k⟩ := T.stage v g hε
  refine ⟨δ,hδ,fun w y p q hp hq pq qm wd ↦ ?_⟩
  have i : Inc F w p q := ⟨hp,⟨hq,qm⟩,pq⟩
  specialize k y i wd (T.amplified_anchor v g ((Profile.mu_nonneg hq.nonneg).trans_lt qm))
  rw [wall, wall, cylL, cylL, cylL, ← inf_tensorCut, inf_comm (T.mute ..),
    ((T.rational_safe i.lo).inf (T.clear_mute _ hs _).rational).sat_tensor_top,
    (T.rational_safe i.hi).sat_tensor_top, Depth.gap_tensor_top, mass_obj] at k
  rw [Depth.gapLE_sup_down]
  simpa [wind, mute] using k

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

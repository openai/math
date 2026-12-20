module

public import OAI.NumberTheory.BSD.C10.Local.Sites
import OAI.NumberTheory.BSD.C10.Local.Slots
import OAI.NumberTheory.BSD.C10.Local.Basic
import OAI.NumberTheory.BSD.C10.Local.Noise
import OAI.NumberTheory.BSD.C10.Match.Boxes
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Mass

Ranks on a row via the product formula for box intervals.
The expected rank doesn't depend on matching, just on coefficient
volume. Thus weights proportional to coefficient volume are
exactly weights proportional to the expected rank in these intervals,
as needed in the variation theorem.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Letter

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.Full] [C.TensorVol] [C.TensorFlat]
variable {pos row : Type} [Fintype pos]
variable (L : Letter C pos row) {s : Sites C}

theorem vol_rowObj (hs : s.Good) (θ : pos × Bool → Θ) (r : row) :
    (L.rowObj s θ r).vol =
      (∏ i, s.success (θ (i,false)) (θ (L.mate r i,true))) * (L.coeff r).vol := by
  rw [L.rowObj_box s θ r hs,
    Span.vol_box (L.joint_rowSlot ..) (fun _ => hs.vol_pair ..)]
  simp_rw [hs.vol_span, hs.vol_ambient]

theorem E_vol_rowObj (hs : s.Good) (r : row) :
    s.noise.E (fun θ => (L.rowObj s θ r).vol) =
      s.avg ^ Fintype.card pos * (L.coeff r).vol := by
  simp_rw [L.vol_rowObj hs]
  rw [Noise.E_mul_const]
  congr 1
  have h := s.noise.E_prod (L.schedule.reordering r)
    (fun _ θ => s.success (θ false) (θ true))
  rw [Finset.prod_const, Finset.card_univ] at h
  exact h

variable [Fintype row]

theorem mass_eq (hs : s.Good) :
    L.mass s = s.avg ^ Fintype.card pos * L.weight := by
  unfold mass sumObj
  simp_rw [vol_pi]
  rw [s.noise.E_sum (L.continuous_vol_rowObj hs)]
  simp_rw [L.E_vol_rowObj hs]
  rw [weight, Finset.mul_sum]

variable {L}

theorem Good.mass_pos (h : L.Good) (hs : s.Good) : 0 < L.mass s := by
  rw [L.mass_eq hs]
  exact mul_pos (pow_pos hs.avg_pos _) h.weight_pos

theorem Good.E_vol_rowObj (h : L.Good) (hs : s.Good) (r : row) :
    s.noise.E (fun θ => (L.rowObj s θ r).vol) =
      L.wt.weight r * L.mass s := by
  rw [L.E_vol_rowObj hs r, h.vol_coeff, L.mass_eq hs, mul_left_comm]

end OAI.NumberTheory.BSD.C10.Letter

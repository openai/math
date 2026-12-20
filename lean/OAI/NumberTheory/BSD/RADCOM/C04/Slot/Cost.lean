module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpLoss

/-!
# Slot costs

On the tape all quotient costs are nonnegative. Therefore on slots
too when evaluation is generically epic. Via sharpness, this gives upper
bounds on increment of degree between two cuts of a slot: compare to
an *earlier* width with generically epic evaluation.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr

theorem qdeg_diff_mem {W : Coh} [W.Strict] {A B} {f : W.C.Arr}
    (on : f :ₒ A ⟶ B) (e : (W.η.arr f).Epi) (a : W.Bundle A) {Y} (b : W.Reg B Y) :
    W.qdeg B Y - W.qdeg A ((W.η.arr f).comap Y) ∈ Set.Icc 0 (W.loss f) := by
  have hxy : (W.η.arr f).map (W.η.ob A).full = (W.η.ob B).full := by
    rwₒ [map_full, e.im, (W.η.arr_on on).tgt]
  have eq : W.qdeg B Y - W.qdeg A ((W.η.arr f).comap Y) =
      W.cutLoss f (W.η.ob A).full Y := by
    rwₒ [W.cutLoss_eq on, inf_of_le_right, hxy, sup_of_le_left b.le,
      deg_full, deg_full, qdeg, qdeg]
    abel
  rw [eq, ← W.cutLoss_full_bot on b.bundle]
  exact ⟨W.cutLoss_nonneg on a.reg_full b,
    W.cutLoss_le_of_split on a.reg_full b.bundle.reg_bot b bot_le
      (by rw [hxy, sup_bot_eq]; exact b.le)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Arr Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {F : W.C.RF} {P : GoodSet}
  {B : Box} {p : Nat.Primes} {w u : ℝ} {X Y : W.G.Cut}

namespace BaseRF
variable (h : F.BaseRF P)
include h

theorem neutral_T (w : ℝ) : W.Neutral (F.T w) :=
  h.tape.neutral w

theorem reg_evalKer (B : Box) (w : ℝ) :
    W.Reg (F.T w) (F.evalKer B w) :=
  (h.bundle_T w).reg_ker (h.valid.eval B w).src

theorem defect_le (B : Box) (w : ℝ) :
    F.defect B w ≤ W.d (F.S B w) :=
  add_le_of_nonpos_right ((h.neutral_T w).le (h.reg_evalKer B w))

variable (e : (W.η.arr (F.eval B w)).Epi)
include e

theorem defect_eq_loss : F.defect B w = W.loss (F.eval B w) := by
  rw [W.loss_of_eta_epi (h.valid.eval B w) e, (h.neutral_T w).eq, sub_zero, add_comm]
  rfl

theorem defect_nonneg : 0 ≤ F.defect B w := by
  rw [h.defect_eq_loss e]
  exact W.loss_nonneg (h.valid.eval B w) (h.bundle_S ..)

theorem d_S_nonneg : 0 ≤ W.d (F.S B w) :=
  (h.defect_nonneg e).trans (h.defect_le ..)

theorem qdeg_eval (hy : W.Reg (F.S B w) Y) :
    W.qdeg (F.S B w) Y - W.qdeg (F.T w) ((W.η.arr (F.eval B w)).comap Y)
      ∈ Set.Icc 0 (F.defect B w) := by
  rw [h.defect_eq_loss e]
  exact qdeg_diff_mem (h.valid.eval B w) e (h.bundle_T w) hy

theorem qdeg_S_nonneg (hy : W.Reg (F.S B w) Y) :
    0 ≤ W.qdeg (F.S B w) Y := by
  refine le_trans ?_ (sub_nonneg.mp (h.qdeg_eval e hy).1)
  rw [qdeg, (h.neutral_T w).eq, sub_nonneg]
  exact (h.neutral_T w).le (hy.comap (h.bundle_T w) (h.valid.eval ..))

theorem deg_S_le (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤ W.d (F.S B w) :=
  sub_nonneg.mp (h.qdeg_S_nonneg e hy)

end BaseRF

namespace SharpRF
variable (h : F.SharpRF P) (hp : p ∈ P) (hu : u ≤ w)
  (e : (W.η.arr (F.eval B u)).Epi)
include h hp hu e

/-- Pay for any interval above a given cut. -/
theorem deg_interval_le {X' : W.G.Cut} (hx : W.Reg (F.S B u) X')
    (move : (W.η.arr ((F.slot B).rad p u w)).map X' = X)
    (hy : W.Reg (F.S B w) Y) (le : X ≤ Y) :
    W.deg (F.S B w) Y - W.deg (F.S B w) X ≤
      W.qdeg (F.S B u) X' + B.highDepth p (w-u) * (len Y - len X) := by
  have s := h.sharp B hp hu
  have hy' := s.reg_comap hy
  have move' := s.map_comap hy.toHost
  have main := (s.deg_interval hx hy'
    ((map_le_iff_le_comap (by wt)).mp (move.le.trans le)) move move').2
  rw [W.place_weight, one_mul, ← s.generic.mono.len_map (U := X') (by wt), move,
    ← s.generic.mono.len_map (U := (W.η.arr _).comap Y) (by wt), move'] at main
  rw [qdeg]
  linarith only [main, h.deg_S_le e hy']

theorem deg_cut_le (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤
      W.d (F.S B u) + B.highDepth p (w-u) * len Y := by
  have hy0 := (h.bundle_S B u).reg_bot
  have := h.deg_interval_le hp hu e hy0 (map_bot _) hy bot_le
  rwa [hy.bundle.deg_bot, sub_zero, qdeg, hy0.bundle.deg_bot, sub_zero, Cut.len_bot,
    sub_zero] at this

omit hu e

theorem deg_cut_le_period (hw : B.h * logPrime p ≤ w) (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤
      W.d (F.S B (B.h * logPrime p)) + w * B.nuHi * len Y := by
  have := h.deg_cut_le hp hw (h.epi_eval hp le_rfl) hy
  rwa [Box.highDepth, sub_add_cancel] at this

end SharpRF

namespace IsRF

open Filter Topology

theorem eval_loss_tendsto (h : F.IsRF P) (B : Box) :
    Tendsto (fun w ↦ W.loss (F.eval B w)) atTop (𝓝 0) :=
  (h.full B).congr' ((h.eventually_epi_eval B).mono fun _ ↦ h.defect_eq_loss)

end IsRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table

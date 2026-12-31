module

public import OAI.NumberTheory.Langlands.FlagChain.FuelReadout
public import OAI.NumberTheory.Langlands.FuelShift
import OAI.MeasureTheory.Langlands.CastSum

/-!
Slicing increases fuel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L]
variable {p : L → Prop} {d : L → ℝ} {a b : L} {n : ℕ}

/-- Raw predicate on the cell. -/
def cellP (p : L → Prop) (hab : a ≤ b) (x : RankIcc hab) : Prop := p x.val

/-- Raw relative degree on the cell. -/
def cellD (d : L → ℝ) (hab : a ≤ b) (x : RankIcc hab) : ℝ := d x.val - d a

theorem IsRaw.cell (h : IsRaw p d) (hab : a ≤ b) (ha : p a) (hb : p b) :
    IsRaw (cellP p hab) (cellD d hab) where
  bot := ha
  top := hb
  zero := sub_self _
  bounded := by
    obtain ⟨c, hc⟩ := h.bounded
    exact ⟨c - d a, fun x hx => sub_le_sub_right (hc _ hx) _⟩

theorem GoodRaw.cell (h : GoodRaw p d) (hab : a ≤ b) (ha : p a) (hb : p b) :
    GoodRaw (cellP p hab) (cellD d hab) where
  toIsRaw := h.toIsRaw.cell hab ha hb
  sup hx hy := h.sup hx hy
  inf hx hy := h.inf hx hy
  supermod hx hy := by
    simp only [cellD, RankIcc.val_sup, RankIcc.val_inf]
    linarith [h.supermod hx hy]

namespace FlagChain

open MeasureTheory.Langlands

variable (C : FlagChain L n) (h : GoodRaw p d) (hc : ∀ k, p (C.cut k))

include h hc

theorem goodRaw_cell (i) : GoodRaw (cellP p (C.le i)) (cellD d (C.le i)) :=
  h.cell _ (hc _) (hc _)

theorem le_sum_cellD {x} (hx : p x) :
    d x ≤ ∑ i, cellD d (C.le i) (RankIcc.cut _ x) := by
  have e := C.sum_sub (fun y => d (x ⊓ y))
  rw [inf_top_eq, inf_bot_eq, h.zero, sub_zero] at e
  rw [← e]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.supermod (h.inf hx (show p (C.hi i) from hc _))
    (show p (C.lo i) from hc _)
  rw [inf_assoc, inf_eq_right.mpr (C.le i)] at this
  rw [cellD, RankIcc.val_cut]
  linarith

variable [Ranked L] [CutOK L]

theorem rawProfit_le_sum (t) :
    rawProfit p d t ≤ ∑ i, rawProfit (cellP p (C.le i)) (cellD d (C.le i)) t := by
  refine h.toIsRaw.profit_le fun x hx => (sub_le_sub_right (C.le_sum_cellD h hc hx) _).trans ?_
  rw [← C.sum_rk_cut x, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ =>
    (C.goodRaw_cell h hc i).toIsRaw.net_le (x := RankIcc.cut _ x) ?_ t
  exact h.sup (h.inf hx (hc _)) (hc _)

theorem kernel_le_sum (t) :
    fuelKernel p d t ≤ ∑ i, fuelKernel (cellP p (C.le i)) (cellD d (C.le i)) t := by
  unfold fuelKernel
  rw [Finset.sum_sub_distrib]
  refine sub_le_sub (C.rawProfit_le_sum h hc t) (le_of_eq ?_)
  split
  · simp only [cellD,
      RankIcc.val_top, rk_top_cell]
    rw [Finset.sum_sub_distrib, sum_sub, h.zero, sub_zero, ← Finset.mul_sum, sum_mass]
  · simp

omit h hc [CutOK L] in
theorem chainFuel_eq (p : L → Prop) (d : L → ℝ) :
    C.chainFuel p d = ∑ i, fuel (cellP p (C.le i)) (cellD d (C.le i)) := rfl

theorem fuel_le_chainFuel :
    fuel p d ≤ C.chainFuel p d := by
  rw [chainFuel_eq]
  simp_rw [fuel]
  rw [← Finset.mul_sum, ← lintegral_finsetSum]
  · refine mul_le_mul_right (lintegral_mono fun t => ?_) _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      (C.goodRaw_cell h hc i).toIsRaw.kernel_nonneg t)]
    exact ENNReal.ofReal_le_ofReal (C.kernel_le_sum h hc t)
  exact fun i _ => (C.goodRaw_cell h hc i).toIsRaw.measurable_kernel.ennreal_ofReal

omit h hc [CutOK L] in
theorem cellD_add_bonus (s i) :
    cellD (fun x => d x + C.bonus s x) (C.le i) =
      fun x => cellD d (C.le i) x + s i * rk x := by
  ext x
  rw [← bonus_slice]
  unfold cellD
  ring

theorem chainFuel_add_bonus (s) :
    (C.chainFuel p (fun x => d x + C.bonus s x) : EReal) =
      (C.chainFuel p d : EReal) + ↑(2 * C.readout d s + C.normSq s : ℝ) := by
  rw [readout, normSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [chainFuel_eq, ereal_sum_enn, ereal_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cellD_add_bonus, (C.goodRaw_cell h hc i).toIsRaw.fuel_shift, mul_assoc]
  rfl

theorem fuel_add_bonus_le {s} (hs : Antitone s) :
    (fuel p (fun x => d x + C.bonus s x) : EReal) ≤
      (C.chainFuel p d : EReal) + ↑(2 * C.readout d s + C.normSq s : ℝ) := by
  rw [← C.chainFuel_add_bonus h hc]
  exact_mod_cast C.fuel_le_chainFuel (C.goodRaw_add_bonus hs h) hc

end OAI.NumberTheory.Langlands.FlagChain

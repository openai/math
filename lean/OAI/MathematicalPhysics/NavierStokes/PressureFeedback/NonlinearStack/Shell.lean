module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Account
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World

/-!
# Seller's receipt and broker conversion

A single actuator transaction, as seen by the construction actually
selling an island of slots. No prior or changed dial positions
enter the computation.

* Given Receipt R (stress command).
* Dealer specifies dial increment, costing within agreed speed.
  This generates a stress response in the island by `reply`.
* To verify: after possibly adding the receipt of a pose, this was
  sold: it matches the receipt of the stress response, modulo a cheap
  refund.
* This `Shell` can be used in any account which includes this island’s
  specified slots in the leader and funds the transaction. It then
  gives a `Deal`.

There is closure under addition of sales in the same `Portfolio`
(same slots, same fee limits). We reuse the same dials for
combined sales; this works by linearity of response on ratchets.
No need to check the seller's formulas on a simultaneous collection
of aperture addresses. No assumption of remaining inside
candidate bounds when summing the dials (the fee limits needn’t
be within a candidate budget).

`Sells` for a stress means the stress is regular and we obtain
`Shell` on its receipt.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer
open Motor StressInverse
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

namespace Banner

/-- Quoted cost of a dial increment for the slots participating in a sale.
Similar to the unit ball of the wallet, but checking only these slots. -/
def Affordable (b : Banner I J) (slots : Finset (Slot J)) (fee : Slot J → ℝ)
    (x : Rack I J) : Prop :=
  ∀ i ∈ slots, b.Ratchet i (x i) ∧ ∀ z ∈ b.S, ‖x i z‖ ≤ fee i

namespace Affordable

variable {b : Banner I J} {slots : Finset (Slot J)} {fee : Slot J → ℝ} {x y : Rack I J}

lemma zero (h : ∀ i ∈ slots, 0 ≤ fee i) : b.Affordable slots fee 0 :=
  fun i hi => ⟨.zero, fun _ _ => norm_zero.le.trans (h i hi)⟩

lemma add (hx : b.Affordable slots fee x) (hy : b.Affordable slots fee y) :
    b.Affordable slots fee (x + y) :=
  fun i hi => ⟨(hx i hi).1.add (hy i hi).1, fun z hz =>
    um_add ((hx i hi).2 z hz) ((hy i hi).2 z hz)⟩

end Affordable
end Banner

namespace Isle

variable {w : World I}

variable (u : Isle w J) (b : Banner I J) (slots : Finset (Slot J))

/-- Marketed stress of a group of slots. -/
def lot (x : Rack I J) : DifferentialLayer.Mat3 w.Sym :=
  ∑ i ∈ slots, (b.ell i.castSucc) ^ 2 • u.offer i (x i)

/-- Total response for the group. -/
def returnLot (x : Rack I J) : DifferentialLayer.Mat3 w.Sym :=
  ∑ i ∈ slots, (b.ell i.castSucc) ^ 2 • u.reply i (x i)

/-- Ready to take combinations of such sales at the same fees. -/
structure Portfolio (fee : Slot J → ℝ) : Prop where
  facts : ∃ l t, ∀ i ∈ slots, u.Facts b l t i
  paid : ∀ i ∈ slots, 0 ≤ fee i

variable [Params] [HarmonicTransfer.Return.Baseline] (d : ProbeBudget)

/-- Seller's receipt. -/
def Shell (speed : Slot J → ℝ) (R : Receipt) : Prop :=
  ∃ x, b.Affordable slots speed x ∧ Carry d R (w.draw (u.returnLot b slots x))

/-- Selling a (regular) stress. -/
def Sells (fee : Slot J → ℝ) (S : Stress) : Prop :=
  RegularOn S d.D ∧ u.Shell b slots d fee (d.stress S)

/-- A leader markets a group of slots: it responds on them just
like the island's lot. -/
def Markets (L : Rack I J → Stress) : Prop :=
  ∀ ⦃x y⦄, (∀ i ∉ slots, x i = y i) →
    L x - L y = w.draw (u.lot b slots x - u.lot b slots y)

variable {u b slots d} {x y : Rack I J}
variable {pu fee : Slot J → ℝ}
variable {R : Receipt} {L : Rack I J → Stress}

section
omit [Params] [HarmonicTransfer.Return.Baseline]

namespace Facts

variable {l : Pantry w} {t : Terms J} {i : Slot J} (h : u.Facts b l t i)
  {x y : Knurl I}
include h

lemma reply_add (hx : b.Ratchet i x) (hy : b.Ratchet i y) :
    u.reply i (x + y) = u.reply i x + u.reply i y := by
  simpa only [one_smul] using h.reply_move hx hy 1

lemma reply_smul (hx : b.Ratchet i x) (c : 𝓡) :
    u.reply i (c • x) = c • u.reply i x := by
  simpa only [h.reply_zero, zero_add] using h.reply_move .zero hx c

end Facts

lemma Portfolio.return_add (h : u.Portfolio b slots fee)
    (hx : b.Affordable slots fee x) (hy : b.Affordable slots fee y) :
    u.returnLot b slots (x + y) = u.returnLot b slots x + u.returnLot b slots y := by
  obtain ⟨l, t, hf⟩ := h.facts
  unfold returnLot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Pi.add_apply, (hf i hi).reply_add (hx i hi).1 (hy i hi).1, smul_add]

lemma Portfolio.return_zero (h : u.Portfolio b slots fee) :
    u.returnLot b slots 0 = 0 := by
  obtain ⟨l, t, hf⟩ := h.facts
  exact Finset.sum_eq_zero fun i hi => by rw [Pi.zero_apply, (hf i hi).reply_zero, smul_zero]

theorem lot_congr (h : ∀ i ∈ slots, x i = y i) : u.lot b slots x = u.lot b slots y :=
  Finset.sum_congr rfl (fun i hi => by rw [h i hi])

end

lemma Shell.add (h : u.Portfolio b slots fee) (hd : d.Office) {Q}
    (hr : u.Shell b slots d fee R) (hq : u.Shell b slots d fee Q) :
    u.Shell b slots d fee (R + Q) := by
  obtain ⟨x, hx, fx⟩ := hr
  obtain ⟨y, hy, gy⟩ := hq
  refine ⟨x + y, hx.add hy, ?_⟩
  rw [h.return_add hx hy, map_add]
  exact Carry.add hd fx gy

namespace Sells

variable {S T : Stress}

/-- Purchases can be redirected, in particular sliced. -/
lemma carry (hd : d.Office) (hr : Carry d R S) (hs : u.Sells b slots d fee S) :
    u.Shell b slots d fee R := by
  obtain ⟨_, x, hx, hs⟩ := hs
  exact ⟨x, hx, hr.trans hd hs⟩

variable (h : u.Portfolio b slots fee) (hd : d.Office)
include h hd

lemma zero : u.Sells b slots d fee 0 := by
  refine ⟨.const _, 0, .zero h.paid, ?_⟩
  rw [hd.stress_zero, h.return_zero, map_zero]
  exact Carry.zero hd

lemma add (hs : u.Sells b slots d fee S) (ht : u.Sells b slots d fee T) :
    u.Sells b slots d fee (S + T) :=
  ⟨hs.1.add ht.1, (hd.stress_add hs.1 ht.1).symm ▸ Shell.add h hd hs.2 ht.2⟩

lemma sum {ι : Type} [Fintype ι] {S : ι → Stress} (hs : ∀ i, u.Sells b slots d fee (S i)) :
    u.Sells b slots d fee (∑ i, S i) :=
  Finset.sum_induction _ _ (fun _ _ => add h hd) (zero h hd) (fun i _ => hs i)

lemma waves {m : Masks} {v : Waves}
    (hi : ∀ i, u.Sells b slots d fee (fun q => v i q.1 • m i q)) :
    u.Sells b slots d fee (broadcast m v) := by
  rw [show broadcast m v = ∑ i, fun q => v i q.1 • m i q by
    funext; simp only [broadcast, Finset.sum_apply]]
  exact sum h hd hi

end Sells

theorem Shell.deal
    (h : u.Shell b slots d fee R)
    (hL : u.Markets b slots L)
    {l : Pantry w} {t : Terms J}
    (hu : ∀ i ∈ slots, u.Facts b l t i)
    (h₀ : ∀ i ∈ slots, b.Ratchet i (x i))
    (hp : ∀ i, 0 ≤ pu i)
    (hp' : ∀ i ∈ slots, fee i ≤ pu i)
    (r : ℝ) :
    Deal d (b.wallet pu) x r L R := by
  obtain ⟨k, hk, h⟩ := h
  let s (i) := if i ∈ slots then k i else 0
  refine ⟨s, _, ?_, h, ?_⟩
  · intro i
    rw [mul_one]
    by_cases hi : i ∈ slots
    · rw [show s i = k i from ite_eq_left hi]
      exact ⟨(hk i hi).1, fun z hz => ((hk i hi).2 z hz).trans (hp' i hi)⟩
    · rw [show s i = 0 from ite_eq_right hi]
      exact ⟨.zero, fun _ _ => norm_zero.le.trans (hp i)⟩
  · intro y hy c _
    rw [← sub_eq_iff_eq_add', hL (by intro i hi; simp [s, hi]), ← map_smul]
    congr 1
    rw [lot, lot, ← Finset.sum_sub_distrib, returnLot, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have r : b.Ratchet i (y i) :=
      sub_add_cancel (y i) (x i) ▸ (hy i).1.add (h₀ i hi)
    rw [Pi.add_apply, Pi.smul_apply, show s i = k i from ite_eq_left hi,
      (hu i hi).transact r (hk i hi).1, smul_add, add_sub_cancel_left, smul_comm]

end Isle

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes

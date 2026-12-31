module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
# Standalone cost and robust extension by pads
 -/

public section
noncomputable section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Oscillator OC
namespace Vertical.Pad

variable {p : ℕ} [Fact p.Prime] {N L : Type} (c : LocalScene p N)

open Literal

variable [Nontrivial N] [StripAPI] [GateAPI]

private theorem one_formula (o : Var) {r : Port} (hr : r.Good) {t b : ℝ}
    (ha : r.Active t) (hg : r.bPower < r.bRow) (hb : b < r.bRow) :
    bill c (L := Unit) ⟨Osc.single o r 0, full c.frame (0,t) (fun _ ↦ .X o) b⟩ .one =
      Probe.scalar ((cutPrice c.frame r + centerIncrement r t b : ℝ) : EReal) := by
  rw [StripAPI.center c o r hr ha hg b hb,
    (GateAPI.law c (L := Unit) 1 .empty).solo o hr hg, Probe.shift_eq,
    EReal.coe_add, Probe.scalar_add]

theorem oneCost_eq (o : Var) {r : Port} (hr : r.Good) {t b : ℝ}
    (ha : r.Active t) (hg : r.bPower < r.bRow) (hb : b < r.bRow) :
    oneCost c o r t b = cutPrice c.frame r + centerIncrement r t b := by
  rw [oneCost, one_formula c o hr ha hg hb, Probe.price_unit_scalar, EReal.toReal_coe]

variable {J : Type} [Finite J] {P : Pad J}

private def sumCost (P : Pad J) :=
  ∑ᶠ j, oneCost c (P.name j) (P.port j) P.time (P.center j)

omit [Finite J] in
private theorem bill_atom (h : P.Good) (j : J) :
    bill c ((P.atom j).kit c Unit) .one =
      Probe.scalar (oneCost c (P.name j) (P.port j) P.time (P.center j)) := by
  rw [atom_kit, one_formula c _ (h.portGood j) (h.active j) (h.row j) (h.center j),
    oneCost_eq c _ (h.portGood j) (h.active j) (h.row j) (h.center j)]

variable [Process] [Helpers]

private theorem bill_sum (h : P.Good) :
    bill c (P.kit c Unit) .one = Probe.scalar (P.sumCost c) := by
  classical
  induction hn : Nat.card J using Nat.strong_induction_on generalizing J with
  | h n ih =>
    let := Fintype.ofFinite J
    cases isEmpty_or_nonempty J with
    | inl => rw [kit_empty, bill_empty_one]; simp [sumCost, finsum_eq_sum_of_fintype]
    | inr hj =>
      obtain ⟨j⟩ := hj
      have he : (P.erase j).Good := h.sub _
      have ha : (P.atom j).Good := h.sub _
      have hlt : Nat.card {i // i ≠ j} < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := j) (by simp)
      rw [← kit_split P c j, bill_union_one (he.kit c) (ha.kit c)
        (P.fresh_atom_erase c j) Stamp.legal_one,
        ih _ hlt he rfl, bill_atom c h, mul_comm, ← Probe.scalar_add, ← EReal.coe_add]
      have hs : P.sumCost c =
          oneCost c (P.name j) (P.port j) P.time (P.center j) + (P.erase j).sumCost c := by
        simp only [sumCost, finsum_eq_sum_of_fintype]
        exact Fintype.sum_eq_add_sum_subtype_ne _ j
      rw [hs]

theorem Good.cost_sum (h : P.Good) :
    P.cost c = ∑ᶠ j, oneCost c (P.name j) (P.port j) P.time (P.center j) := by
  rw [cost, bill_sum c h, Probe.price_unit_scalar, EReal.toReal_coe]
  rfl

variable [Finite L]

theorem Good.bill (h : P.Good) : bill c (P.kit c L) .one = Probe.scalar (P.cost c) := by
  have e := bill_pull (h.kit c) Stamp.legal_one (fun _ : L ↦ ())
  rw [pull_kit, bill_sum c h, Probe.pull_scalar] at e
  rw [Stamp.pull_one] at e
  rw [h.cost_sum c]; exact e

theorem Good.total_over (h : P.Good)
    (bg : Probe c.D.data L) {K : Kit c.s p N L} (hk : K.Good) (hf : P.Fresh K)
    {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    total c bg (P.over c K) T = (total c bg K T).shift (P.cost c) := by
  rw [Pad.over, total_union_one hk (h.kit c) hf ht, h.bill, Probe.shift_eq]

theorem Good.bounded (h : P.Good) (bg : Probe c.D.data L) {K : Kit c.s p N L}
    (hk : K.Good) (hf : P.Fresh K) :
    Bounded c bg K (P.over c K) (P.cost c) (P.cost c) := by
  refine ⟨hk, h.over hk hf, P.sub_over c K, ?_⟩
  intro M _ g H hg hs ha T ht
  rw [pull_over] at ha ⊢
  rw [union_over P hs, h.total_over c _ hg ((hf.pull g).extend ha.symm) ht]
  exact ⟨le_rfl, le_rfl⟩

theorem Good.cost_eq (h : P.Good) :
    P.cost c = ∑ᶠ j, (cutPrice c.frame (P.port j) +
      centerIncrement (P.port j) P.time (P.center j)) := by
  rw [h.cost_sum c]
  exact finsum_congr fun j ↦ oneCost_eq c _ (h.portGood j) (h.active j) (h.row j) (h.center j)

theorem Good.cost_rename (h : P.Good) (e) : (P.rename e).cost c = P.cost c := by
  rw [(h.rename e).cost_eq, h.cost_eq]; rfl

theorem Good.cost_tax (h : P.Good) (x : ℝ) : (P.tax x).cost c = P.cost c := by
  rw [(h.tax x).cost_eq, h.cost_eq]
  refine finsum_congr fun j ↦ ?_
  simp only [cutPrice, centerIncrement, Pad.tax, Port.hi, Port.lo, add_sub_add_right_eq_sub]
  congr 2
  funext z
  simp only [← add_assoc, max_add_add_right, add_sub_add_right_eq_sub]

end Vertical.Pad
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

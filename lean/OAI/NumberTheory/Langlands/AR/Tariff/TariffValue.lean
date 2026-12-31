module

public import OAI.NumberTheory.Langlands.AR.Warehouse
public import OAI.NumberTheory.Langlands.AR.Boxes.BoxesPrice
import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Floor identity for fixed-window tariffs

Reading D from floor a, lifted to a reading problem in [-T,T] ("back").
Price difference is independent of D.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Tariff

open scoped Ac
open Boxes

variable {I V Ω : Type} {n : I → ℝ} (p : Tariff n V) {a t : V → ℝ} {R : AR n}

abbrev drop (R : AR n) (v : V) X (r : ℝ) :=
  (R.win (p.e v) X).ch (-p.T) p.T r p.T

def back {X} (D : Stack p.e R X a t) : p.Bundle R X :=
  fun v => (p.drop R v X (a v)).pull
    (((R.win (p.e v) X).ch (a v) (t v) (a v) p.T).push (D v))

abbrev low (_ : V) := -p.T
abbrev high (_ : V) := p.T

def Inside (a : V → ℝ) := p.low ≤ a ∧ a ≤ p.high

theorem low_le_high : p.low ≤ p.high := fun _ => neg_le_self p.T_nonneg

theorem prolong_back {S : AR n} {F : Hom R S} (h : F.Scales 1)
    {X} (D : Stack p.e R X a t) (ha : p.low ≤ a) (ht : t ≤ p.high) :
    p.prolong F (p.back D) = p.back (climb F D) := by
  funext v
  rw [prolong, back, drop, h.winSub_pull_ch (ha v) le_rfl,
    h.winSub_push_ch le_rfl (ht v)]
  rfl

private theorem gap_pull {C : Ac} [Abel C] [Measured C] {X Y : C} {f : Mor X Y}
    (hf : f.Epic) (U : Sb Y) (S : Sb X) :
    gap (f.pull U) S =
      gap U (f.push S) + (len C X - len C Y - (rk S - rk (f.push S))) := by
  have pull (V : Sb Y) : rk (f.pull V) = rk V + rk f.ker := by
    change (len C).sb _ = _
    rw [Length.sb_pull, hf.range, inf_top_eq]; rfl
  have ht := pull ⊤
  rw [Mor.pull_top, Sb.rk_top, Sb.rk_top] at ht
  rw [gap_eq, sup_comm, ← Mor.pull_sup_push, pull, sup_comm, gap_eq, ht]
  ring

theorem gap_back {X} (D : Stack p.e R X a t) (U)
    (ha : p.low ≤ a) (hat : a ≤ t) (ht : t ≤ p.high) v :
    gap (p.back D v) (R.sp (p.e v) U (-p.T) p.T) =
      residue D U v + (p.T + a v) * (len _ (R.gen X) - rk U) := by
  have h : -p.T ≤ a v := ha v
  have k : a v ≤ p.T := (hat v).trans (ht v)
  have s := R.sp_strict (p.e v) U
  rw [back, drop, gap_pull ((R.win_law (p.e v) X).cut h k).epic, s.push h k,
    Mor.gap_gc, s.pull (hat v) (ht v),
    R.len_win, R.len_win, R.rk_sp, R.rk_sp,
    max_eq_left (sub_nonneg.mpr (h.trans k)), max_eq_left (sub_nonneg.mpr k), residue]
  congr 1; ring

variable [Fintype V]

private theorem shift_inf {α : Type} (x : α → EReal) (b : ℝ) :
    (⨅ i, x i + b) = (⨅ i, x i) + b :=
  le_antisymm
    ((EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot b)) (.inl (EReal.coe_ne_top b))).mp
      (le_iInf fun i => EReal.sub_le_of_le_add (iInf_le _ i)))
    (le_iInf fun i => add_le_add_left (iInf_le _ i) _)

theorem fee_dot : p.fee = dot n p.e p.high := rfl

theorem estimate_back {X} (D : Stack p.e R X a t) (U)
    (ha : p.low ≤ a) (hat : a ≤ t) (ht : t ≤ p.high) :
    p.estimate R (p.back D) U =
      score D U + (((p.fee - Boxes.degree n p.e a) * len _ (R.gen X) : ℝ) : EReal) := by
  have e := funext (p.gap_back D U ha hat ht)
  rw [estimate, score, add_assoc, ← EReal.coe_add, e]
  rw [show p.sum = dot n p.e from rfl, dot_add, dot_mul, dot_add, Boxes.degree, fee_dot]
  unfold high
  apply congrArg; apply congrArg; ring

variable {Z : Ladder n Ω} {L : Panel.Law Ω} (h : Z.Good L) (i : ℕ)
include h

theorem bound_back (N : ℕ) {X} (D : Stack p.e (Z.R i) X a t)
    (ha : p.low ≤ a) (hat : a ≤ t) (ht : t ≤ p.high) :
    p.bound Z N i X (p.back D) =
      drill Z N i X D +
        (((p.fee - Boxes.degree n p.e a) * len _ ((Z.R i).gen X) : ℝ) : EReal) := by
  induction N generalizing i with
  | zero => simp only [bound, drill, p.estimate_back D _ ha hat ht, shift_inf]
  | succ N ih =>
    rw [bound, drill, p.prolong_back (h.tower.valid i).toScales D ha ht, ih, step_len h]

theorem value_back {X} (D : Stack p.e (Z.R i) X a t)
    (ha : p.low ≤ a) (hat : a ≤ t) (ht : t ≤ p.high) :
    p.value Z i (p.back D) =
      price Z i D +
        (((p.fee - Boxes.degree n p.e a) * len _ ((Z.R i).gen X) : ℝ) : EReal) := by
  simp only [value, price, p.bound_back h i _ D ha hat ht, shift_inf]

theorem value_end {X} (ha : p.low ≤ a) (hat : a ≤ t) (ht : t ≤ p.high) :
    p.value Z i (p.back (⊤ : Stack p.e (Z.R i) X a t)) =
      (((p.fee - max (Boxes.degree n p.e t) 0) * len _ ((Z.R i).gen X) : ℝ) : EReal) := by
  rw [p.value_back h i _ ha hat ht, price_top h i hat, ← EReal.coe_add]
  congr 1; ring

theorem value_top {X} :
    p.value Z i (⊤ : p.Bundle (Z.R i) X) = ((p.fee * len _ ((Z.R i).gen X) : ℝ) : EReal) := by
  have hb : p.back (⊤ : Stack p.e (Z.R i) X p.high p.high) = ⊤ := by
    funext v
    simp [back, high]
  rw [← hb, p.value_end h i p.low_le_high le_rfl le_rfl, Boxes.degree, ← fee_dot,
    max_eq_right (neg_nonpos.mpr (p.fee_nonneg (Z.R i))), sub_zero]

end OAI.NumberTheory.Langlands.AR.Tariff

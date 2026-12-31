module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair sweep layer count (slot convention)

Filter by earlier row probes, then within each layer by the earlier
sweep constraints. In the current row probe, elements satisfying the
earlier constraints modulo earlier rows can be paired with an entire
column probe. Incremental rank detected by the new constraint gives
the required contribution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open ArithmeticIntersections.Packet

/-- Obtained by successively joining good probes. -/
inductive Joins {α : Type*} [SemilatticeSup α] (lo : α) (good : α → Prop) : α → Prop
  | base : Joins lo good lo
  | step {v a} : Joins lo good v → good a → Joins lo good (v ⊔ a)

variable {S : RankPP Mat ℝ}

/-- Abstract rectangle sweep count data. -/
structure GridCount (n : ℕ) (δ z floor : Cut S) (s : ℕ → Cut S) (rate : ℕ → ℝ) where
  /-- Admissible row subspaces (e.g., supported in certain wires). -/
  row : Cut S → Prop
  floor_row : row floor
  s_row (k) : row (s k)
  floor_le (k) : floor ≤ s k
  sup {a b} : row a → row b → row (a ⊔ b)
  inf {a b} : row a → row b → row (a ⊓ b)
  nn (k) : 0 ≤ rate k
  cyl : Cut S → Cut S
  cyl_mono : Monotone cyl
  /-- Constraint k with variable row test. -/
  veil : ℕ → Cut S → Cut S
  veil_mono (k) : Monotone (veil k)
  veil_ge (k) {a} : row a → cyl a ≤ veil k a
  veil_z (k) : k < n → z ≤ veil k (s k)

variable {n : ℕ} {δ z floor : Cut S} {s : ℕ → Cut S} {rate : ℕ → ℝ}

namespace GridCount

variable (D : GridCount n δ z floor s rate)

/-- A row probe admitting a matched column probe with the desired charges. -/
def Hit (a : Cut S) : Prop :=
  D.row a ∧ ∃ R : Cut S → Cut S,
    Monotone R ∧ (∀ u, D.row u → R u ≤ D.cyl u) ∧ R a ≤ δ ∧
    ∀ k, k < n → ∀ u v, D.row u → D.row v →
      u.gap v * rate k ≤ (R u).gap (D.veil k v)

private theorem gap_inc (a b s : Cut S) :
    (b ⊔ a).gap s = a.gap (b ⊔ s) + b.gap s := by
  rw [Cut.gap_eq, Cut.gap_eq, Cut.gap_eq, sup_comm b a, sup_assoc]
  abel

private theorem gap_dec {a u : Cut S} (h : u ≤ a) (y : Cut S) :
    a.gap y = a.gap (u ⊔ y) + u.gap y := by
  simpa [sup_of_le_right h] using gap_inc a u y

/-- Charge for a probe layer. -/
private theorem layer {x : ℕ → Cut S} (hx : ∀ k i, i < k → x k ≤ s i)
    {a b} (hit : D.Hit a) (hb : D.row b) :
    (∑ k ∈ Finset.range n, (a.gap (b ⊔ s k) - a.gap (b ⊔ x k)) * rate k) ≤
      (δ ⊓ D.cyl a).gap (D.cyl b ⊔ z) := by
  obtain ⟨ha,R,M,C,Ra,pay⟩ := hit
  let u : ℕ → Cut S := fun k : ℕ => Nat.rec a (fun i v => v ⊓ (b ⊔ s i)) k
  have row (k) : D.row (u k) := by
    induction k with
    | zero => exact ha
    | succ k ih => exact D.inf ih (D.sup hb (D.s_row k))
  have le (k i) (h : i ≤ k) : a ⊓ (b ⊔ x k) ≤ u i := by
    induction i with
    | zero => exact inf_le_left
    | succ i ih =>
      exact le_inf (ih (Nat.le_of_succ_le h)) (le_trans inf_le_right
        (sup_le_sup_left (hx k i h) b))
  let Y := D.cyl b ⊔ z
  calc
    _ ≤ ∑ k ∈ Finset.range n, ((R (u k)).gap Y - (R (u (k+1))).gap Y) := by
      apply Finset.sum_le_sum
      intro k hk
      have kn := Finset.mem_range.mp hk
      have hgap : a.gap (u k) ≤ a.gap (b ⊔ x k) :=
        sub_le_sub_left (Cut.rk_mono (le_inf inf_le_left (le k k le_rfl))) _
      have rowV := D.sup hb (D.s_row k)
      calc
        _ ≤ (u k).gap (b ⊔ s k) * rate k :=
          mul_le_mul_of_nonneg_right
            (sub_le_iff_le_add'.mpr ((Cut.gap_triangle a (u k) _).trans (by gcongr)))
            (D.nn k)
        _ ≤ (R (u k)).gap (D.veil k (b ⊔ s k)) := pay k kn _ _ (row k) rowV
        _ ≤ _ := by
          have leR : R (u (k+1)) ≤ R (u k) := M inf_le_left
          rw [gap_dec leR Y, add_sub_cancel_right]
          apply Cut.gap_anti_right
          exact sup_le ((M inf_le_right).trans ((C _ rowV).trans (D.veil_ge k rowV)))
            (sup_le ((D.cyl_mono le_sup_left).trans (D.veil_ge k rowV))
              ((D.veil_z k kn).trans (D.veil_mono k le_sup_right)))
    _ ≤ (R a).gap Y := by
      rw [Finset.sum_range_sub' (fun i => (R (u i)).gap Y)]
      exact sub_le_self _ (Cut.gap_nonneg ..)
    _ ≤ _ := Cut.gap_mono_left (le_inf Ra (C _ ha)) _

theorem count {a} (span : Joins floor D.Hit a)
    {x : ℕ → Cut S} (hx : ∀ k i, i < k → x k ≤ s i) :
    (∑ k ∈ Finset.range n, (a.gap (s k) - a.gap (x k)) * rate k) ≤ δ.gap z := by
  suffices D.row a ∧
    (∑ k ∈ Finset.range n, (a.gap (s k) - a.gap (x k)) * rate k)
    ≤ (δ ⊓ D.cyl a).gap z from
    this.2.trans (Cut.gap_mono_left inf_le_left z)
  induction span with
  | base =>
    refine ⟨D.floor_row, le_trans (Finset.sum_nonpos ?_) (Cut.gap_nonneg ..)⟩
    intro k _
    rw [Cut.gap_of_le (D.floor_le k)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Cut.gap_nonneg ..)) (D.nn _)
  | @step b a _ hit ih =>
    refine ⟨D.sup ih.1 hit.1, ?_⟩
    have inc := add_le_add (D.layer hx hit ih.1) ih.2
    rw [← Finset.sum_add_distrib] at inc
    refine le_trans ?_ (inc.trans ?_)
    · apply Finset.sum_le_sum
      intro k _
      rw [gap_inc a b (s k), gap_inc a b (x k)]
      exact le_of_eq (by ring)
    · rw [gap_dec (a := δ ⊓ D.cyl (b ⊔ a)) (u := δ ⊓ D.cyl b)
        (inf_le_inf le_rfl (D.cyl_mono le_sup_left))]
      exact add_le_add (Cut.gap_mono
        (inf_le_inf le_rfl (D.cyl_mono le_sup_right))
        (sup_le_sup inf_le_right le_rfl)) le_rfl

end GridCount

namespace Joins

variable {α : Type*} [SemilatticeSup α]
variable {lo : α} {good pred : α → Prop} {a b : α}

theorem le (h : Joins lo good a) : lo ≤ a := by
  induction h with
  | base => exact le_rfl
  | step _ _ ih => exact ih.trans le_sup_left

theorem sup (h : Joins lo good a) (k : Joins lo good b) :
    Joins lo good (a ⊔ b) := by
  induction k with
  | base => simpa [sup_of_le_left h.le]
  | step _ hit ih => rw [← sup_assoc]; exact .step ih hit

theorem single (hle : lo ≤ a) (h : good a) : Joins lo good a := by
  simpa [sup_of_le_right hle] using step (base (lo := lo)) h

theorem bind (h : Joins lo good a) (k : ∀ x, good x → Joins lo pred x) :
    Joins lo pred a := by
  induction h with
  | base => exact .base
  | step _ hit ih => exact ih.sup (k _ hit)

theorem finset [OrderBot α] {ι : Type*} (s : Finset ι) (f : ι → α)
    (h : ∀ i ∈ s, Joins lo good (f i)) :
    Joins lo good (lo ⊔ s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,sup_bot_eq]; exact .base
  | @insert i s _ ih =>
    rw [Finset.sup_insert, sup_left_comm]
    exact (h i (by simp)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Joins

end OAI.NumberTheory.Langlands.BlochKato.Square

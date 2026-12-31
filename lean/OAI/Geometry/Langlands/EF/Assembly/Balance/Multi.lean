module

public import OAI.Geometry.Langlands.EF.Assembly.Balance.Defs
public import Mathlib.Data.Nat.Pairing
import OAI.Geometry.Langlands.EF.Assembly.Balance.Potential
import Mathlib.Tactic.Linarith

/-!
# Multi-stage assignment

Repeated binary splits to assign ranks into many groups.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Balance
open Finset

variable {I : Type} (p : Balance I)

/-- Refine keys by current group. -/
def splitBy (f : ℕ → ℕ) : Balance I :=
  { p with key := fun i => Nat.pair (p.key i) (f (p.rank i)) }

def round (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  2 * f r + ((p.splitBy f).favor r).toNat

def assign : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | d+1 => p.round (assign d)

lemma assign_lt (d r : ℕ) : p.assign d r < 2^d := by
  induction d with
  | zero => simp [assign]
  | succ d ih =>
    rw [assign, round, pow_succ]
    cases ((p.splitBy (p.assign d)).favor r) <;> simp <;> omega

private lemma round_eq_iff (f : ℕ → ℕ) (r z : ℕ) :
    p.round f r = z ↔ f r = z/2 ∧ (p.splitBy f).favor r = decide (z % 2 = 1) := by
  rw [round]
  cases (p.splitBy f).favor r <;> simp [eq_comm (a := (_ : Bool)) (b := decide _)] <;> omega

variable [Fintype I]

private def load (k : ℕ) (f : ℕ → ℕ) (z : ℕ) : ℕ :=
  #{i | p.key i = k ∧ f (p.rank i) = z}

private lemma load_le (k f z) : p.load k f z ≤ #{i | p.key i = k} :=
  card_le_card (monotone_filter_right _ fun _ _ h => h.1)


set_option backward.isDefEq.respectTransparency.types false in
/-- The load in each group is at most its mean plus D, provided
D ≥ Mu + 2B(total)/M with 2^u ≥ cap and batching bound B. -/
theorem balance_assign {B u D : ℕ}
    (hM : 0 < p.M) (hsmall : 2 * B ≤ p.M) (hu : cap I ≤ 2^u)
    (hbatch : ∀ r, #{i | p.rank i = r} ≤ B)
    (k : ℕ) (hD : p.M^2 * u + #{i | p.key i = k} * (2 * B) ≤ D * p.M)
    (d z : ℕ) :
    2^d * #{i | p.key i = k ∧ p.assign d (p.rank i) = z} ≤
      #{i | p.key i = k} + 2^d * D := by
  have step (f z) : 2 * p.load k (p.round f) z ≤ p.load k f (z/2) + D := by
    have hs : p.load k (p.round f) z * (2 * p.M) ≤
        p.M^2 * u + p.load k f (z/2) * (p.M + 2*B) := by
      have hb := (p.splitBy f).balance hM hsmall hu hbatch (Nat.pair k (z/2))
        (decide (z%2 = 1))
      simp only [load, p.round_eq_iff]
      simpa only [splitBy, Nat.pair_eq_pair, and_assoc] using hb
    refine Nat.le_of_mul_le_mul_right ?_ hM
    have ht := Nat.mul_le_mul_right (2*B) (p.load_le k f (z/2))
    linarith only [hs, ht, hD]
  change 2^d * p.load k (p.assign d) z ≤ _
  induction d generalizing z with
  | zero =>
    rw [pow_zero, one_mul]
    exact (p.load_le ..).trans (Nat.le_add_right ..)
  | succ d ih =>
    rw [assign, pow_succ]
    linarith only [Nat.mul_le_mul_left (2^d) (step (p.assign d) z), ih (z/2)]

end OAI.Geometry.Langlands.EF.Assembly.Balance

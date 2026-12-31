module

public import OAI.NumberTheory.Langlands.GridAPI
public import OAI.NumberTheory.Langlands.Degree.EnergyAPI
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# Grid charges and prefixes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

variable {n : ℕ} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

abbrev Cash (D : Degree L) (A : FlagChain L n) :=
  D.total = 0 ∧ ∀ i, D.Regular (A.cut i)

abbrev slope (D : Degree L) (A : FlagChain L n) (i) : Score (A.Cell i) :=
  (D.slice' (A.le i)).hn

def quote (D : Degree L) (A : FlagChain L n) (s : Fin n → ℝ) :=
  ∑ i, s i * (slope D A i).mean

def energy (D : Degree L) (A : FlagChain L n) :=
  ∑ i, (slope D A i).pair (slope D A i)

/-- Prefix sums of a step quantity. -/
def prefixSum (w : Fin n → ℝ) (i : Fin (n+1)) :=
  ∑ j, if j.castSucc < i then w j else 0

@[simp] theorem prefix_zero (w : Fin n → ℝ) : prefixSum w 0 = 0 := by
  simp [prefixSum]

@[simp] theorem prefix_last (w : Fin n → ℝ) :
    prefixSum w (Fin.last n) = ∑ j, w j := by
  simp [prefixSum]

@[simp] theorem prefix_inc (w : Fin n → ℝ) (i) :
    prefixSum w i.succ - prefixSum w i.castSucc = w i := by
  unfold prefixSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · have e : j.castSucc < i.castSucc := h
      rw [ite_eq_left (e.trans i.castSucc_lt_succ), ite_eq_left e, sub_self]
    · have e : i.succ ≤ j.castSucc := h
      rw [ite_eq_right e.not_gt, ite_eq_right (i.castSucc_lt_succ.le.trans e).not_gt, sub_self]
  · simp

private theorem prefix_of (f : Fin (n+1) → ℝ) (w)
    (z : f 0 = 0) (eq : ∀ i : Fin n, f i.succ - f i.castSucc = w i) (i) : prefixSum w i = f i := by
  induction i using Fin.induction with
  | zero => simp [z]
  | succ k ih =>
    have e := prefix_inc w k
    rw [ih, ← eq] at e
    exact sub_left_inj.mp e

theorem prefix_mass (A : FlagChain L n) (i) : prefixSum A.mass i = rk (A.cut i) :=
  prefix_of (rk <| A.cut ·) _ (by simp) (fun _ => rfl) i

variable {D : Degree L} {A : FlagChain L n}

theorem increment (fin : ∀ i, D (A.cut i) ≠ ⊥) (i : Fin n) :
    (D (A.cut i.succ)).toReal - (D (A.cut i.castSucc)).toReal = (slope D A i).mean := by
  rw [slope, Degree.mean_hn, Degree.total_slice' _ (A.le i) (fin _) (fin _)]
  rfl

theorem prefix_mean (fin : ∀ i, D (A.cut i) ≠ ⊥) (i) :
    prefixSum (fun j => (slope D A j).mean) i = (D (A.cut i)).toReal :=
  prefix_of (fun i => (D (A.cut i)).toReal) _ (by simp) (increment fin) i

theorem sum_zero (h : D.total = 0) (fin : ∀ i, D (A.cut i) ≠ ⊥) :
    ∑ i, (slope D A i).mean = 0 := by
  rw [← prefix_last, prefix_mean fin, A.cut_last]
  exact h

theorem mean_sum (a : Cash D A) : ∑ i, (slope D A i).mean = 0 :=
  sum_zero a.1 (fun i => (a.2 i).finite)

variable [Degree.EnergyAPI.{0}]

theorem slope_l2 (a : Cash D A) (i) : (slope D A i).L2 :=
  (a.2 i.castSucc).hn_slice (a.2 i.succ) (A.le i)

end OAI.NumberTheory.Langlands.BlochKato.Crossover

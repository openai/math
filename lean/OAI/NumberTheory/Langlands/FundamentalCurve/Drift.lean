module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Drift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Sequence
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Uniform drift bounds
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology

lemma repeat_bound {f : ℕ → ℝ} (hz : f 0 = 0)
    (ha : ∀ m n, f (m+n) ≤ f m + f n) {ε : ℝ} {m} (h : f m ≤ m * ε) (k : ℕ) :
    f (m*k) ≤ m * k * ε := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.cast_succ,mul_add,mul_one,add_mul]
    exact (ha _ _).trans (add_le_add ih h)

public lemma subadditive_common_multiple {ι : Type*} {f : ι → ℕ → ℝ} {ε : ℝ}
    (hz : ∀ i, f i 0 = 0) (ha : ∀ i m n, f i (m+n) ≤ f i m + f i n)
    (ht : ∀ σ : ℕ → ι, ∃ m : ℕ, 0 < m ∧
      ∀ᶠ j in (hyperfilter ℕ).toFilter, f (σ j) m ≤ m * ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ i k, f i (m*k) ≤ m * k * ε := by
  suffices h : ∃ m : ℕ, 0 < m ∧ ∀ i, f i m ≤ m * ε by
    obtain ⟨m, hm, h⟩ := h
    exact ⟨m, hm, fun i => repeat_bound (hz i) (ha i) (h i)⟩

  by_contra! h
  choose σ hσ using fun j : ℕ => h _ (Nat.factorial_pos j)
  obtain ⟨m, hm, t⟩ := ht σ
  have u : ∀ᶠ j in (hyperfilter ℕ).toFilter, m ≤ j :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  obtain ⟨j, hj, h⟩ := (u.and t).exists
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hj
  specialize hσ j
  rw [hk, Nat.cast_mul] at hσ
  exact hσ.not_ge (repeat_bound (hz _) (ha _) h k)

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Sequence

open Filter Topology

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable {L : ℕ → Type*} [∀ n, Lattice (L n)] (s : Sequence k R L)
variable {X Y : System k R}

lemma tight (A : s.latSeq) (h : ∀ n, (s.lat n).Tight X (A.val n)) :
    s.data.Tight X A := by
  refine le_antisymm (s.data.le_low fun C =>
    le_of_tendsto_of_tendsto' (s.tendsto_gain X A) (s.tendsto_gain X C) fun n => ?_)
      (s.data.low_le _ _)
  exact mul_le_mul_of_nonneg_left
    ((h n).le.trans ((s.lat n).low_le _ _)) (s.nonneg n)

lemma tendsto_δ (A B : s.latSeq) :
    Tendsto (fun n => s.scale n * (s.lat n).δ (A.val n) (B.val n))
      (hyperfilter ℕ) (𝓝 (s.data.δ A B)) := s.tendsto_deg_sub _ _

lemma tendsto_drift_step (X Y : System k R) (A : s.latSeq) (m : ℕ) :
    Tendsto (fun n => s.scale n * (s.lat n).drift X Y (A.val n) m)
      (hyperfilter ℕ) (𝓝 (s.data.drift X Y A m)) := by
  simpa only [drift, act_val] using s.tendsto_δ (s.data.act (X^m) A) (s.data.act (Y^m) A)


public theorem exists_late_step (A : s.latSeq)
    (h : ∀ n, (s.lat n).Tight X (A.val n))
    (i : ∀ n, (s.lat n).Tight Y (A.val n))
    {ε : ℝ} (hb : s.data.alpha |X.term - Y.term| < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in (hyperfilter ℕ).toFilter,
      s.scale n * (s.lat n).drift X Y (A.val n) m ≤ m * ε := by
  have hl : s.data.alpha ((X.term ⊔ Y.term) - X.term) < ε := by
    refine lt_of_le_of_lt (OrderHomClass.monotone _ ?_) hb
    rw [sub_le_iff_le_add]
    apply sup_le
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [← sub_le_iff_le_add,abs_sub_comm]
      exact le_abs_self _
  obtain ⟨m, hm, hm'⟩ := (((tendsto_drift (s.tight A h)
    (s.tight A i)).eventually (gt_mem_nhds hl)).and (eventually_gt_atTop 0)).exists
  rw [div_lt_iff₀ (by positivity), mul_comm] at hm
  exact ⟨m, hm', (s.tendsto_drift_step X Y A m).eventually (ge_mem_nhds hm)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop.LatticeData.Sequence

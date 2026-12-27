module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Computable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor

/-!
# Effective Euler constant and zeta tails
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open FP

variable {α : Type} [Code α]

@[fun_prop] lemma logNat {u : α → ℕ} (hu : R u) :
    CR (fun x => Real.log (u x)) :=
  (CR.logRat (u:=fun x => u x) (by with_reducible_and_instances fun_prop)).congr (by simp)

@[fun_prop] lemma harmonicR {u : α → ℕ} (hu : R u) :
    R (fun x => harmonic (u x)) := by
  unfold harmonic
  with_reducible_and_instances fun_prop

open Real Filter

@[fun_prop] lemma gamma : CR (fun _ : α => eulerMascheroniConstant) := by
  have lo (q : ℝ) :
      q < eulerMascheroniConstant ↔ ∃ n, q < eulerMascheroniSeq n :=
    ⟨fun h => (tendsto_eulerMascheroniSeq.eventually (lt_mem_nhds h)).exists,
     fun ⟨n,h⟩ => h.trans (eulerMascheroniSeq_lt_eulerMascheroniConstant _)⟩
  have hi (q : ℝ) :
      eulerMascheroniConstant < q ↔ ∃ n, eulerMascheroniSeq' n < q :=
    ⟨fun h => (tendsto_eulerMascheroniSeq'.eventually (gt_mem_nhds h)).exists,
     fun ⟨n,h⟩ => (eulerMascheroniConstant_lt_eulerMascheroniSeq' _).trans h⟩
  apply CR.cuts
  · simp only [lo,eulerMascheroniSeq,← Nat.cast_add_one]; fun_prop
  · simp only [hi,eulerMascheroniSeq']; fun_prop

lemma tail_bound (a n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) :
    |(∑ k ∈ Finset.range m, 1 / (a+k+1 : ℝ)^n) - Page.tail a n| ≤ (m:ℝ)⁻¹ := by
  let f (k : ℕ) := 1 / (a+k+1 : ℝ)^n
  let s i := ∑ k ∈ Finset.range i, f k
  have nn (k) : 0 ≤ f k := by unfold f; positivity
  have h : Monotone s := monotone_nat_of_le_succ fun k => by
    unfold s
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (nn _)
  have u (k) (hk : m ≤ k) : s k + (k:ℝ)⁻¹ ≤ s m + (m:ℝ)⁻¹ := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk' : 0 < (k:ℝ) := by exact_mod_cast hm.trans_le hk
      apply le_trans _ ih
      unfold s
      rw [Finset.sum_range_succ,add_assoc,add_le_add_iff_left,
        ← le_sub_iff_add_le,Nat.cast_add_one]
      have : (k:ℝ)⁻¹ - ((k:ℝ)+1)⁻¹ = 1 / ((k:ℝ)*(k+1)) := by field_simp; ring
      rw [this]
      refine one_div_le_one_div_of_le (by positivity)
        (le_trans ?_ (pow_le_pow_right₀ (by linarith) hn))
      rw [sq]
      gcongr <;> linarith
  have b (k) : s k ≤ s m + (m:ℝ)⁻¹ := by
    rcases le_total k m with l|l
    · exact (h l).trans (le_add_of_nonneg_right (by positivity))
    exact (le_add_of_nonneg_right (by positivity)).trans (u _ l)
  have lim : Tendsto s atTop (nhds (Page.tail a n)) :=
    (summable_of_sum_range_le nn b).hasSum.tendsto_sum_nat
  change |s m - _| ≤ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h.ge_of_tendsto lim m))]
  exact sub_le_iff_le_add'.mpr (le_of_tendsto lim (Eventually.of_forall b))

@[fun_prop] lemma tailCR {a n : α → ℕ} (ha : R a) (hn : R n) :
    CR (fun x => Page.tail (a x) (max 2 (n x))) := by
  apply CR.limit (v := fun x => ∑ k ∈ Finset.range (2^x.2),
    1 / ((a x.1+k+1:ℕ):ℝ)^max 2 (n x.1))
  · with_reducible_and_instances fun_prop
  intro x k
  push_cast
  simpa [ulp] using tail_bound (a x) (max 2 (n x)) (2^k) (le_max_left ..) (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus

module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Finsupp.Order

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04

variable {α : Type*}

/-- Legality of a thickness vector; the subgroup is for rational thickness.
`G` designates the allowed entries. -/
structure IndexLegal (H : AddSubgroup ℝ) (G : α → Prop) (x : α →₀ ℝ) : Prop where
  nonneg : 0 ≤ x
  mem (i : α) : x i ∈ H
  valid {i : α} : x i ≠ 0 → G i

namespace IndexLegal

open Finsupp

variable {H : AddSubgroup ℝ} {G : α → Prop} {x y : α →₀ ℝ}

lemma mono (hx : IndexLegal H G x) {G' : α → Prop} (h : ∀ i, G i → G' i) :
    IndexLegal H G' x :=
  ⟨hx.nonneg, hx.mem, fun hi => h _ (hx.valid hi)⟩

lemma off (hx : IndexLegal H G x) {i : α} (hi : ¬G i) : x i = 0 :=
  not_ne_iff.mp fun hz => hi (hx.valid hz)

lemma zero : IndexLegal H G 0 :=
  ⟨le_rfl, fun _ => H.zero_mem, fun h => (h rfl).elim⟩

lemma single {i : α} {t : ℝ} (hi : G i) (hn : 0 ≤ t) (ht : t ∈ H) :
    IndexLegal H G (Finsupp.single i t) := by
  classical
  refine ⟨single_nonneg.mpr hn, ?_, ?_⟩
  · intro j
    rw [single_apply]
    split
    · exact ht
    · exact H.zero_mem
  · intro j
    rw [single_apply]
    split
    · next h => exact fun _ => h ▸ hi
    · exact fun h => (h rfl).elim

lemma add (hx : IndexLegal H G x) (hy : IndexLegal H G y) : IndexLegal H G (x + y) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg, fun i => H.add_mem (hx.mem i) (hy.mem i), ?_⟩
  intro i h
  by_contra hn
  exact h (by simp [hx.off hn, hy.off hn])

lemma sub (hx : IndexLegal H G x) (hy : IndexLegal H G y) (hyx : y ≤ x) :
    IndexLegal H G (x - y) := by
  refine ⟨sub_nonneg.mpr hyx, fun i => H.sub_mem (hx.mem i) (hy.mem i), ?_⟩
  intro i h
  by_contra hn
  exact h (by simp [hx.off hn, hy.off hn])

lemma of_select (hx : IndexLegal H G x) (hy : IndexLegal H G y)
    {z : α →₀ ℝ} (h : ∀ i, z i = x i ∨ z i = y i) :
    IndexLegal H G z := by
  constructor
  · intro i; cases h i <;> rename_i e
    · rw [e]; exact hx.nonneg i
    · rw [e]; exact hy.nonneg i
  · intro i; cases h i <;> rename_i e
    · rw [e]; exact hx.mem i
    · rw [e]; exact hy.mem i
  · intro i; cases h i <;> rename_i e
    · rw [e]; exact hx.valid
    · rw [e]; exact hy.valid

lemma sup (hx : IndexLegal H G x) (hy : IndexLegal H G y) :
    IndexLegal H G (x ⊔ y) :=
  hx.of_select hy fun _ => max_choice _ _

lemma inf (hx : IndexLegal H G x) (hy : IndexLegal H G y) :
    IndexLegal H G (x ⊓ y) :=
  hx.of_select hy fun _ => min_choice _ _

lemma nsmul (hx : IndexLegal H G x) (n : ℕ) : IndexLegal H G (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

lemma sum {ι : Type*} {s : Finset ι} {f : ι → α →₀ ℝ}
    (h : ∀ i ∈ s, IndexLegal H G (f i)) : IndexLegal H G (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IndexLegal H G) (fun _ _ => add) zero h

lemma erase (hx : IndexLegal H G x) (i : α) : IndexLegal H G (x.erase i) := by
  classical
  apply hx.of_select zero
  intro j
  rw [erase_apply]
  split <;> simp

lemma single_le (hx : IndexLegal H G x) (i : α) {t : ℝ} (h : t ≤ x i) :
    Finsupp.single i t ≤ x := by
  classical
  intro j
  rw [single_apply]
  split
  · subst j; exact h
  · exact hx.nonneg _

/-- Induction adding positive thickness to fresh labels. -/
lemma induction (hx : IndexLegal H G x) {P : (α →₀ ℝ) → Prop} (zero : P 0)
    (step : ∀ y i t, IndexLegal H G y → G i → y i = 0 → 0 < t → t ∈ H → P y →
      P (y + Finsupp.single i t)) : P x := by
  classical
  induction x using Finsupp.induction with
  | zero => exact zero
  | single_add i t y hi ht ih =>
    have hyi := notMem_support_iff.mp hi
    have e : (Finsupp.single i t + y) i = t := by simp [hyi]
    have hy : IndexLegal H G y := by
      apply hx.of_select IndexLegal.zero
      intro j
      by_cases h : i = j
      · subst j; right; exact hyi
      · left; simp [h]
    rw [add_comm]
    refine step y i t hy (hx.valid (ne_of_eq_of_ne e ht)) hyi ?_ ?_ (ih hy)
    · refine lt_of_le_of_ne ?_ (Ne.symm ht)
      simpa only [e, zero_apply] using hx.nonneg i
    · simpa only [e] using hx.mem i

end IndexLegal

/-- Digit index. -/
abbrev DI := Nat.Primes →₀ ℝ

namespace DI

/-- Weight of a digit index. -/
def wt : DI →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ => 1

abbrev Legal (G : Nat.Primes → Prop) (x : DI) := IndexLegal ⊤ G x

variable {G : Nat.Primes → Prop} {x y : DI}

lemma legal_iff : Legal G x ↔ 0 ≤ x ∧ ∀ i, x i ≠ 0 → G i :=
  ⟨fun h => ⟨h.nonneg, fun _ => h.valid⟩, fun h => ⟨h.1, fun _ => trivial, h.2 _⟩⟩

lemma legal_single {p : Nat.Primes} (hp : G p) {t : ℝ} (ht : 0 ≤ t) :
    Legal G (Finsupp.single p t) :=
  IndexLegal.single hp ht trivial

lemma wt_eq (x : DI) : wt x = ∑ p ∈ x.support, x p := by
  simp [wt, Finsupp.linearCombination_apply, Finsupp.sum]

@[simp] lemma wt_single (p : Nat.Primes) (t : ℝ) :
    wt (Finsupp.single p t) = t := by simp [wt]

lemma wt_nonneg (hx : 0 ≤ x) : 0 ≤ wt x := by
  rw [wt_eq]
  exact Finset.sum_nonneg fun p _ => hx p

lemma wt_strictMono : StrictMono wt := by
  intro x y h
  rw [← sub_pos, ← map_sub, wt_eq]
  have hp : 0 < y - x := sub_pos.mpr h
  have hn : (y - x).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt Finsupp.support_eq_empty.mp hp.ne')
  exact Finset.sum_pos (fun p h => lt_of_le_of_ne (hp.le p)
    (Ne.symm (Finsupp.mem_support_iff.mp h))) hn

end DI
end OAI.NumberTheory.BSD.RADCOM.C04

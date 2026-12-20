module

public import OAI.NumberTheory.BSD.C14.Many.Cell
public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Prod.Lex

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many
open HeckeWeil.AR HeckeWeil.JM ShaFiniteness
open scoped BigOperators

variable {X : Type*} [Flags X]

/-- Decomposition of the slot into cells. -/
structure Page (b : Bench X) {n : ℕ} (ι : Type*) [Fintype ι]
    (k : Fin n → ℝ) (θ fee : ℝ) (R : Obj X) where
  bins : Blocks (Obj X) ι
  slot_bins (i) : bins.block i ∈ b.slot
  z : ι → ℝ
  z_center : (𝔼 i, z i) = 0
  age : Fin (n+1) → Obj X
  mono : Monotone age
  start : age 0 = ⊥
  stop : age (Fin.last n) = R
  len_age (l) : len (age l) = len R * (l.val : ℝ) / n
  slot_age (l) : age l ∈ b.slot
  len_bin (l i) : len (bins.block i ⊓ age l) = len (age l) / Fintype.card ι
  edge (l) : value (age l) b.Λ = 0
  row : Fin n → ι → TestRow b
  size (l i) : len (row l i).B = k l
  test (l i) : len (row l i).I = θ
  test_lower (l) : -fee ≤ 𝔼 i, value (row l i).I (row l i).H
  cells (l i) {d} : d ∈ b.slot →
    (∀ j, z i < z j → bins.block j ⊓ age l.succ ≤ d) →
    Nonempty (Cell (row l i) (z i) d (d ⊔ bins.block i ⊓ age l.succ))

namespace Page

variable {b : Bench X} {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {k : Fin n → ℝ} {θ fee : ℝ} {R : Obj X}
variable (p : Page b ι k θ fee R)
include p

private lemma split (l) : p.bins.Split (p.age l) := by
  rw [p.bins.split_iff_len]
  simp_rw [p.len_bin]
  simp
  field_simp

omit [Nonempty ι] in
private lemma step_len (l : Fin n) :
    len (p.age l.succ) - len (p.age l.castSucc) = len R / n := by
  rw [p.len_age, p.len_age]
  simp
  ring

omit [Nonempty ι] p in
private lemma exists_order (z : ι → ℝ) :
    ∃ _ : LinearOrder ι, ∀ i j, z i < z j → j < i := by
  let code := Fintype.equivFin ι
  let f : ι → ℝ ×ₗ Fin (Fintype.card ι) := fun i => toLex (-z i, code i)
  have hf : Function.Injective f := fun _ _ h =>
    code.injective <| congrArg (fun x => (ofLex x).2) h
  exact ⟨LinearOrder.lift' f hf, fun i j h => Prod.Lex.left _ _ (neg_lt_neg h)⟩

private lemma telescope (l : Fin n) (f : Obj X → ℝ) (price : ι → ℝ)
    (step : ∀ i d c, Cell (p.row l i) (p.z i) d c →
      f c - f d ≤ (len c - len d) * price i) :
    f (p.age l.succ) - f (p.age l.castSucc) ≤ len R * (𝔼 i, price i) / n := by
  classical
  obtain ⟨_, sort⟩ := exists_order p.z
  have h : p.age l.castSucc ≤ p.age l.succ := p.mono Fin.castSucc_lt_succ.le
  let state (A : Set ι) :=
    p.bins.glue fun i => if i ∈ A then p.age l.succ else p.age l.castSucc
  have st0 : state ∅ = p.age l.castSucc := by
    simp only [state, Set.notMem_empty, ↓reduceIte]
    exact p.split _
  have st1 : state Set.univ = p.age l.succ := by
    simp only [state, Set.mem_univ, ↓reduceIte]
    exact p.split _
  have add {i : ι} {A : Set ι} (ha : i ∈ A) : p.bins.block i ⊓ p.age l.succ ≤ state A :=
    le_iSup_of_le i (by simp only [ha, ↓reduceIte, le_rfl])
  rw [← st0, ← st1, ← Blocks.sum_prefix_diff (fun A => f (state A)),
    Finset.mul_expect, Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  let d := state (Set.Iio i)
  let c := state (Set.Iic i)
  let new := p.bins.block i ⊓ p.age l.succ
  have ec : c = d ⊔ new := by
    apply le_antisymm
    · apply p.bins.glue_le
      intro j
      rcases lt_trichotomy j i with lt|rfl|gt
      · rw [ite_eq_left (show j ∈ Set.Iic i from lt.le)]
        exact (add (A := Set.Iio i) lt).trans le_sup_left
      · rw [ite_eq_left (by exact le_rfl)]
        exact le_sup_right
      · refine le_trans ?_ le_sup_left
        exact le_iSup_of_le j (by simp [gt.not_ge, gt.not_gt])
    · refine sup_le (p.bins.mono_glue (fun j => ?_)) (add (A := Set.Iic i) le_rfl)
      simp only [Set.mem_Iio, Set.mem_Iic]
      by_cases lt : j < i
      · rw [ite_eq_left lt, ite_eq_left lt.le]
      rw [ite_eq_right lt]
      split
      · exact h
      · exact le_rfl
  have fill : Nonempty (Cell (p.row l i) (p.z i) d c) := by
    rw [ec]
    apply p.cells
    · refine b.slot.iSup_mem (fun j => b.slot.inf_mem (p.slot_bins j) ?_)
      dsimp only
      split <;> exact p.slot_age _
    · exact fun j lt => add (A := Set.Iio i) (sort i j lt)
  have ed : d ⊓ new = p.bins.block i ⊓ p.age l.castSucc := by
    unfold d state new
    rw [← inf_assoc, inf_comm _ (p.bins.block i), p.bins.block_inf_glue, ite_eq_right (by simp),
      inf_assoc, inf_eq_left.mpr h]
  refine (step _ _ _ fill.some).trans_eq ?_
  have mass : len c - len d = (len R / n) / Fintype.card ι := by
    calc
      _ = len new - len (d ⊓ new) := by rw [ec]; linarith [len_val d new]
      _ = _ := by rw [ed, p.len_bin, p.len_bin, ← sub_div, p.step_len]
  rw [mass]
  ring

omit p in
private lemma telescope2 (f : Fin (n+1) → ℝ) (price : Fin n → ℝ) (mass : ℝ)
    (step : ∀ l : Fin n, f l.succ - f l.castSucc ≤ mass * price l / n) :
    f (Fin.last n) - f 0 ≤ mass * (𝔼 l, price l) := by
  rw [Finset.mul_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_div]
  apply le_trans _ (Finset.sum_le_sum (fun l _ => step l))
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

lemma rank : len R * (𝔼 l, k l) ≤ len (R ⊓ b.V) := by
  let f x := - len (x ⊓ b.V)
  have step (l : Fin n) : f (p.age l.succ) - f (p.age l.castSucc) ≤ len R * -k l / n := by
    simpa using (p.telescope l f (fun _ => -k l) (fun i d c x => by
      have h := x.rank
      rw [p.size] at h
      unfold f
      linarith only [h]))
  have h := telescope2 (fun l => f (p.age l)) (fun l => -k l) (len R) step
  simpa [f, p.stop, p.start, Finset.expect_neg_distrib] using h

lemma floor (l) : θ ≤ k l := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa only [p.size, p.test] using len_mono (p.row l i).test_span

variable [NeZero n]

lemma floor_rank : len R * θ ≤ len (R ⊓ b.V) :=
  le_trans (mul_le_mul_of_nonneg_left (Finset.le_expect (Finset.univ_nonempty) (fun l _ => p.floor l))
    (len_nonneg _)) p.rank

variable [CutTheory X] [ScoreTheory X]

omit [NeZero n] in
private lemma step_bound (l : Fin n) :
    potential b (k l) (p.age l.succ) - potential b (k l) (p.age l.castSucc) ≤
      len R * (3 * b.a * (k l - θ) + fee) / n := by
  refine (p.telescope l (potential b (k l)) (fun i =>
    3 * b.a * (k l - θ) - value (p.row l i).I (p.row l i).H - k l * p.z i)
    (fun i d c x => by simpa only [p.size, p.test] using x.potential_bound)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (len_nonneg _)
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.mul_expect, p.z_center]
  linarith only [p.test_lower l]

lemma bound {δ : ℝ} (hk : ∀ l, k l ≤ θ + δ) :
    value (R ⊓ b.V) b.Λ - value (R ⊓ b.V) b.J ≤
      len R * (3 * b.a * δ + fee) + (2 * b.h) * (len (R ⊓ b.V) - len R * 𝔼 l, k l) := by
  have step (l : Fin n) :
      potential b 0 (p.age l.succ) - potential b 0 (p.age l.castSucc) ≤
        len R * ((3 * b.a * δ + fee) - (2 * b.h) * k l) / n := by
    have q : len R * (3 * b.a * (k l - θ) + fee) / n ≤ len R * (3 * b.a * δ + fee) / n := by
      have ha := b.a_nonneg
      have hb := len_nonneg R
      gcongr
      linarith only [hk l]
    have h := (p.step_bound l).trans q
    simp only [potential, p.edge] at h ⊢
    linear_combination h - (2 * b.h) * k l * p.step_len l
  have h := telescope2 (fun l => potential b 0 (p.age l))
    (fun l => ((3 * b.a * δ + fee) - (2 * b.h) * k l)) (len R) step
  rw [p.stop, p.start, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect] at h
  simp [potential, value_bot] at h
  linear_combination h

end Page

end OAI.NumberTheory.BSD.C14.Many

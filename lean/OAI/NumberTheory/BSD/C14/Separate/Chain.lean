module

public import OAI.NumberTheory.BSD.C14.Separate.Budget
public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs
import OAI.NumberTheory.HeckeWeil.AR.Gap

/-!
# Call chaining

Pass from a small-call estimate within each dyadic cell to an
estimate on the trace of a whole join. Instead of an explicit tree
we prove this inductively for sets up to a given cardinality.
Thin the set by choosing one element per occupied cell at the
appropriate scale; refinements need not be compatible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Separate
open Real HeckeWeil.AR

/-- Call budget per edge. The divisor bounds the number of children,
i.e. the total number of edges at that depth. -/
@[money_unfold] def maxCall (r : ℝ) (d k : ℕ) : ℝ :=
  ask r k / (dy (k+1) : ℝ)^(2*d)

private def paid (r : ℝ) (k : ℕ) : ℝ :=
  (2 / r^2) * (1 - 1 / ((k : ℝ) + 1))

variable {ι X : Type*} [ShiftLat X]

lemma maxCall_nonneg (r : ℝ) (d k : ℕ) : 0 ≤ maxCall r d k := by
  unfold maxCall ask; positivity

private lemma paid_diff {r : ℝ} (hr : 0 < r) (k : ℕ) :
    paid r k + 2 * ask r k ≤ paid r (k+1) := by
  unfold paid ask
  rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  field_simp
  linarith

private lemma sup_call {s : Finset ι} (hs : s.Nonempty) (p : ι → X) (x : X) (z : ℝ) :
    call x (s.sup' hs p) z ≤ ∑ i ∈ s, call x (p i) z := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Finset.sup'_singleton, Finset.sum_singleton]
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    simpa only [sup_idem, call] using
      (gap_sup_le (p a) (s.sup' hs p) (shift x z) (shift x z))

/-- Small-call criterion for a whole join.
For each dyadic depth `k` with `2^k ≤ n`, use an arbitrary partition
(`code`) into at most `(2^k)^(2*d)` cells. -/
lemma chain {s : Finset ι} (hs : s.Nonempty) (p : ι → X) (d n : ℕ) {r : ℝ}
    (hr : 3 ≤ r) (rateX : rate X = 1) (hp : ∀ i ∈ s, len (p i) ≤ 1 / r^2)
    (hn : ∃ k, n = dy k)
    (hc : s.card ≤ (2*n)^(2*d))
    (h : ∀ k, dy k ≤ n → ∃ (β : Type) (_ : Finite β) (code : ι → β),
       Nat.card β ≤ dy k ^ (2*d) ∧
       ∀ i ∈ s, ∀ j ∈ s, code i = code j →
         call (p i) (p j) (ask r k) ≤ maxCall r d k) :
    len (s.sup' hs p) ≤ 1 / r := by
  classical
  have a : 0 < r := by linarith
  obtain ⟨l,rfl⟩ := hn
  suffices ∀ k ≤ l+1, ∀ t ⊆ s, ∀ ht : t.Nonempty, t.card ≤ dy k ^ (2*d) →
      len (t.sup' ht p) ≤ 1 / r^2 + paid r k by
    apply (this _ le_rfl _ (Finset.Subset.refl _) hs (by
      rwa [dy_eq, pow_succ', ← dy_eq])).trans
    unfold paid
    field_simp
    nlinarith
  intro k hk
  induction k with
  | zero =>
    intro t ts ht tc
    rw [dy_eq, pow_zero, one_pow] at tc
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm tc (Finset.card_pos.mpr ht))
    rw [Finset.sup'_singleton]
    simpa [paid] using hp i (ts (Finset.mem_singleton_self i))
  | succ k ih =>
    intro t ts ht tc
    obtain ⟨β, hβ, code, hcard, edge⟩ := h k (by
      rw [dy_eq, dy_eq]
      exact pow_le_pow_right₀ (by decide) (Nat.le_of_succ_le_succ hk))
    let := Fintype.ofFinite β
    -- retain one point in each occupied cell
    obtain ⟨u, ut, hinj, him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
      (f := code) (↑t) (t.image code) (by rw [Finset.coe_image]; exact Set.surjOn_image ..)
    have us : u ⊆ s := fun _ hi => ts (ut hi)
    have uc : u.card ≤ dy k ^ (2*d) := by
      apply le_trans _ hcard
      rw [Nat.card_eq_fintype_card, ← Finset.card_image_iff.mpr hinj]
      exact Finset.card_le_univ _
    have hu : u.Nonempty :=
      Finset.image_nonempty (f := code) |>.mp (him.symm ▸ Finset.image_nonempty.mpr ht)
    let x := u.sup' hu p
    have hx : len x ≤ _ := ih (by omega) u us hu uc
    let y := t.sup' ht p
    have cxy : call x y (ask r k) ≤ ask r k := calc
      _ ≤ _ := sup_call ht ..
      _ ≤ ∑ _ ∈ t, maxCall r d k := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨i, hi, e⟩ := Finset.mem_image.mp
          (him.symm ▸ Finset.mem_image_of_mem code hj)
        refine le_trans ?_ (edge i (us hi) j (ts hj) e)
        exact gap_anti_right _ (shift_mono _ (Finset.le_sup' p hi))
      _ ≤ (dy (k+1) : ℝ)^(2*d) * maxCall r d k := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast tc) (maxCall_nonneg ..)
      _ = ask r k := by
        have : 0 < dy (k+1) := NeZero.pos _
        rw [maxCall, mul_div_cancel₀ _ (by positivity)]
    have cost : len y ≤ len x + 2 * ask r k := by
      rw [call, gap_eq_sup, len_shift, rateX] at cxy
      have : len y ≤ len (y ⊔ shift x (ask r k)) := len_mono le_sup_left
      linarith only [cxy, this]
    change len y ≤ _
    linarith only [hx, cost, paid_diff a k]

end OAI.NumberTheory.BSD.C14.Separate

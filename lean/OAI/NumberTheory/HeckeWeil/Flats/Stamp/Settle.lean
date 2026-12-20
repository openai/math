module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Series

/-!
# Turning a dual stencil into a balanced block
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

/-- Dual stencil of short header. -/
def Stencil (M : Market) (r : Request M.S D) (k n h : ℕ) (u : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (T : I → Term M r),
    Fintype.card I ≤ 2 ^ n ∧
    (∀ i, qty (T i).width ≤ k * r.mass ∧ M.markHom (T i).width ≤ r.mark ∧
      M.charge (T i).width ≤ u) ∧
    Test h (fun i => (T i).core) ask

/-- Adjusted structural constant for headers and fallback. -/
def bump (M : Market) (k : ℕ) := k + 10 + 10 * M.overhead

variable {k n L H : ℕ} {u : ℝ}

private lemma add_headers (hn : n ≤ r.mass)
    (B : Block M r) (hl : B.len ≤ 4 * n)
    (hr : B.reserve = u + 4 * n * M.overhead) (hu : 0 ≤ u) (j : B.J)
    (h :
      (qty (B.leaf j).width ≤ k * r.mass ∧ M.markHom (B.leaf j).width ≤ r.mark ∧
        M.charge (B.leaf j).width ≤ u) ∨
      ((B.leaf j).width = M.publicLen (2 * qty r.width) ∧
        (B.leaf j).lo + (B.leaf j).hi = r.mass)) :
    qty (B.packed j) ≤ bump M k * r.mass ∧ M.markHom (B.packed j) ≤ r.mark ∧
      M.charge (B.packed j) ≤ B.reserve + bump M k *
        ((B.leaf j).lo + ((B.leaf j).hi : ℝ)) := by
  rw [Block.packed, qty_add, map_add, M.mark_public, add_zero, map_add, hr]
  have q := (M.public_qty B.len).trans (Nat.mul_le_mul_right _
    (hl.trans (Nat.mul_le_mul_left _ hn)))
  have c : M.charge (M.publicLen B.len) ≤ 4 * n * M.overhead :=
    (M.public_charge _).trans (by gcongr; exact_mod_cast hl)
  rcases h with ⟨w, m, a⟩ | ⟨e, s⟩
  · exact ⟨(add_le_add w q).trans (by unfold bump; nlinarith), m,
      le_add_of_le_of_nonneg (add_le_add a c) (by positivity)⟩
  · rw [e, M.mark_public, ← Nat.cast_add, s]
    have w := (M.public_qty (2 * qty r.width)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 r.qty_le))
    refine ⟨(add_le_add w q).trans (by unfold bump; nlinarith), Nat.zero_le _, ?_⟩
    have a : M.charge (M.publicLen (2 * qty r.width)) ≤ 2 * r.mass * M.overhead :=
      (M.public_charge _).trans (by push_cast; gcongr; exact r.qty_le)
    have lt : 2 * M.overhead ≤ bump M k := by unfold bump; omega
    rify at lt
    nlinarith

private lemma len_bound {t} {I} [Fintype I]
    (pos : 0 < n) (ht : t ≤ 2 ^ n) (hi : Fintype.card I ≤ 2 ^ n) :
    Nat.clog 2 (Fintype.card (Fin t ⊕ (Fin t ⊕ (I × Fin t)))) ≤ 4 * n := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  oom

lemma Stencil.settle (pos : 0 < n) (hn : n ≤ r.mass) (hL : 0 < L)
    (hs : Stencil M r k n (H * r.mass) u) (hu : 0 ≤ u)
    (big : L * (bump M k * r.mass) + H * r.mass + 2 + 1 ≤ 2 ^ n) :
    ∃ B : Block M r, B.Good (bump M k) L H ∧ B.reserve = u + 4 * n * M.overhead := by
  obtain ⟨I, _, T, hi, widths, ht⟩ := hs
  let h := H * r.mass
  let m := bump M k * r.mass
  let d := L * m
  have m₀ : k * r.mass + 10 * r.mass ≤ m := by
    unfold m bump; rw [add_mul, add_mul]; omega
  have ml : r.mass ≤ m := by omega
  have hm : 2 ≤ m := by omega
  have le : 3 * (2 * r.mass) + k * r.mass + 1 + L * r.mass ≤ d := by
    have : 3 * (2 * r.mass) + k * r.mass + 1 ≤ m - r.mass := by omega
    have a := Nat.mul_le_mul_right (m - r.mass) hL
    rw [show Nat.succ 0 = 1 by rfl, one_mul, Nat.mul_sub] at a
    unfold d; omega
  obtain ⟨lo, up, a, hl, hu', ha, total⟩ := Lattice.transfer r.card_le
    (hi.trans (by gcongr ; omega)) rs_coeff
    (fun i x => ((T i).core_coeff x).mono (widths i).1) ht
    (show _ ≤ d by omega)
  let t := d + h + 2
  let e := -(d : ℤ)
  obtain ⟨l, s, p⟩ := fallback_series (M := M) (r := r) (m := t) r.mass 0 e
    (fun x => (hl x).mono (by unfold t; omega))
  obtain ⟨l', s', p'⟩ := fallback_series (M := M) (r := r) (m := t) 0 r.mass (e + h) hu'
  choose ls st pt using fun i =>
    term_series (m := t) e (T i) ((ha i).mono (by unfold t h; omega))
  let B : Block M r := {
    J := Fin (t + 1) ⊕ (Fin (t + 1) ⊕ (I × Fin (t + 1)))
    leaf := Sum.elim l (Sum.elim l' (fun ij => ls ij.1 ij.2))
    reserve := u + 4 * n * M.overhead
  }
  have all (x) : (∑ j, (B.leaf j).ticket x) = ask x := by
    simp only [B, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      p, p', pt, ← Finset.mul_sum]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, mul_assoc, ← add_assoc,
      ← mul_add, ← mul_add, total, ← mul_assoc]
    simp [e]
  have len : B.len ≤ 4 * n := len_bound pos big hi
  have bd (j) := add_headers (k := k) hn B len rfl hu j (by
    rcases j with j | j | ⟨i, j⟩
    · exact .inr ⟨(s j).1, by simp [B, (s j).2.1, (s j).2.2.1]⟩
    · exact .inr ⟨(s' j).1, by simp [B, (s' j).2.1, (s' j).2.2.1]⟩
    · exact .inl (by simpa [B, (st i j).1] using widths i))
  refine ⟨B, ⟨pos.trans_le hn, all, fun x => ?_, fun j => (bd j).1,
    fun j => (bd j).2.1, fun j => (bd j).2.2⟩, rfl⟩
  apply balance_of_low (b := r.mass) hm B.leaf x (all x)
  · change |∑ i, (l i).ticket x| ≤ _
    rw [p]
    exact abs_scaled le (hl x)
  · exact fun i => (s i).2.1
  · rintro (j | ⟨i, j⟩)
    · exact (s' j).2.1
    · exact (st i j).2.1
  · rintro (j | j | ⟨i, j⟩)
    · simpa [B, (s j).2.2.1, e, d] using (s j).2.2.2
    · simp only [B, Sum.elim_inl, Sum.elim_inr, (s' j).2.2.1]
      rw [sub_eq_add_neg, add_comm]
      exact (s' j).2.2.2
    · simpa [B, (st i j).2.2.1, e, d] using (st i j).2.2.2

end OAI.NumberTheory.HeckeWeil.Flats.Stamp

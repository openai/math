module

public import OAI.NumberTheory.Langlands.AG.Cup.API

/-! # Repeating a class in a cup -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.Cup
open Space GD _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [ChartChow k]
variable {O X : Space k} {G : GD O} {H : GD X} {f : X ⟶ O} {n : ℤ}

lemma Values.replicate_smul_append (v : Values O) (f : X ⟶ O)
    (r : ℝ) (x : H.lineR) (d : ℕ) (ls : List H.lineR) (z : ECy X n) :
    v.app H f (List.replicate d (r • x) ++ ls) z =
      r ^ d * v.app H f (List.replicate d x ++ ls) z := by
  induction d generalizing ls with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append,
      List.cons_append, v.smul, v.perm _ (List.perm_middle.symm), ih,
      v.perm _ List.perm_middle, smul_eq_mul, ← mul_assoc, pow_succ']

lemma Values.replicate_smul (v : Values O) (f : X ⟶ O)
    (r : ℝ) (x : H.lineR) (d : ℕ) (z : ECy X n) :
    v.app H f (List.replicate d (r • x)) z =
      r ^ d * v.app H f (List.replicate d x) z := by
  simpa using v.replicate_smul_append f r x d [] z

namespace Covariant
variable {v : Values O}

lemma replicate_mono_append (h : Covariant G v)
    (st : Stage G H f) (dim : DimLE X n)
    {x y : H.lineR} (xp : x ∈ port H) (yp : y ∈ port H)
    (xw : x ∈ H.weak) (yw : y - x ∈ H.weak)
    (d : ℕ) {ls : List H.lineR} (lp : ∀ l ∈ ls, l ∈ port H) (lw : ∀ l ∈ ls, l ∈ H.weak)
    {z : ECy X n} (hz : z.Effective) :
    v.app H f (List.replicate d x ++ ls) z ≤ v.app H f (List.replicate d y ++ ls) z := by
  have y0 : y ∈ H.weak := by simpa using H.weak.add_mem yw xw
  induction d generalizing ls with
  | zero => exact le_rfl
  | succ d ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    apply le_trans (b := v.app H f (y :: (List.replicate d x ++ ls)) z)
    · have hh := v.add f (List.replicate d x ++ ls) (y-x) x z
      rw [sub_add_cancel] at hh
      rw [hh, le_add_iff_nonneg_left]
      refine h.nonneg st dim ?_ ?_ hz
      · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate]
        exact ⟨(port H).sub_mem yp xp, Or.inr xp, lp⟩
      · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate]
        exact ⟨yw, Or.inr xw, lw⟩
    · rw [v.perm _ List.perm_middle.symm, v.perm _ List.perm_middle.symm]
      exact ih (List.forall_mem_cons.mpr ⟨yp, lp⟩) (List.forall_mem_cons.mpr ⟨y0, lw⟩)

lemma replicate_mono (h : Covariant G v)
    (st : Stage G H f) (dim : DimLE X n)
    {x y : H.lineR} (xp : x ∈ port H) (yp : y ∈ port H)
    (xw : x ∈ H.weak) (yw : y - x ∈ H.weak)
    (d : ℕ) {z : ECy X n} (hz : z.Effective) :
    v.app H f (List.replicate d x) z ≤ v.app H f (List.replicate d y) z := by
  simpa using h.replicate_mono_append st dim xp yp xw yw d (ls := []) (by simp) (by simp) hz

lemma replicate_nonneg (h : Covariant G v)
    (st : Stage G H f) (dim : DimLE X n)
    {x : H.lineR} (xp : x ∈ port H) (xw : x ∈ H.weak)
    (d : ℕ) {z : ECy X n} (hz : z.Effective) :
    0 ≤ v.app H f (List.replicate d x) z :=
  h.nonneg st dim (List.forall_mem_replicate.mpr (Or.inr xp))
    (List.forall_mem_replicate.mpr (Or.inr xw)) hz

end Covariant

end OAI.NumberTheory.Langlands.AG.Cup

module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.TCore
import OAI.MathematicalPhysics.NewtonianGravity.Pass

/-!
# Composing bounded-cost passages

Passages compose and can be reversed, with pathwise cost bounds;
these lemmas use regularization results on `Mass.Pass`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

open Set

variable {D : Dim} {i : StickIdx D.Body D.Ext} {m : Mass D.Body} {lam a b : ℝ}
  {x y z : D.State} {t u : ℝ} {fwd : Bool}

namespace PaidPass

theorem symm (h : D.PaidPass i m lam a x y t) : D.PaidPass i m lam a y x (-t) := by
  refine ⟨h.pos, h.lam_pos, by rw [abs_neg]; exact h.duration, h.pass.symm h.pos, ?_⟩
  intro s z hs hp
  have mono : Monotone (fun v => t + v) := fun _ _ e => add_le_add le_rfl e
  have hts : t + s ∈ uIcc 0 t := by
    rw [uIcc_comm]; simpa using mono.mapsTo_uIcc hs
  obtain ⟨h₁, h₂, h₃⟩ := h.bounds hts (h.pass.trans hp h.pos)
  exact ⟨h₁, h₃, h₂⟩

theorem trans (h : D.PaidPass i m lam a x y t) (g : D.PaidPass i m lam b y z u) :
    D.PaidPass i m lam (a + b) x z (t + u) := by
  refine ⟨h.pos, h.lam_pos, (abs_add_le ..).trans (add_le_add h.duration g.duration),
    h.pass.trans g.pass h.pos, ?_⟩
  intro s w hs hp
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hs with hs | hs
  · obtain ⟨h₁, h₂, h₃⟩ := h.bounds hs hp
    have le := le_add_of_nonneg_right (a := a) g.nonneg
    refine ⟨h₁.trans le, h₂.trans (mul_le_mul_of_nonneg_left le h.lam_pos.le), ?_⟩
    rw [mul_add]
    exact (dist_triangle ..).trans (add_le_add h₃ g.symm.stick)
  · have mono : Monotone (fun v => -t + v) := fun _ _ e => add_le_add le_rfl e
    have hs' : -t + s ∈ uIcc 0 u := by simpa using mono.mapsTo_uIcc hs
    obtain ⟨h₁, h₂, h₃⟩ := g.bounds hs' (h.symm.pass.trans hp h.pos)
    have le : b ≤ a + b := le_add_of_nonneg_left h.nonneg
    refine ⟨h₁.trans le, ?_, h₃.trans (mul_le_mul_of_nonneg_left le h.lam_pos.le)⟩
    rw [add_comm a b, mul_add]
    exact (dist_triangle ..).trans (add_le_add h₂ h.stick)

end PaidPass

namespace SinglePass

theorem trans (h : D.SinglePass i m lam a fwd x y t)
    (g : D.SinglePass i m lam b fwd y z u) :
    D.SinglePass i m lam (a + b) fwd x z (t + u) := by
  refine ⟨h.toPaidPass.trans g.toPaidPass, ?_⟩
  cases fwd
  · exact add_neg h.sign g.sign
  · exact add_pos h.sign g.sign

theorem symm (h : D.SinglePass i m lam a fwd x y t) :
    D.SinglePass i m lam a (!fwd) y x (-t) := by
  refine ⟨h.toPaidPass.symm, ?_⟩
  cases fwd
  · exact neg_pos.mpr h.sign
  · exact neg_neg_of_pos h.sign

end SinglePass

theorem Pass.trans (h : D.Pass i m lam a fwd x y) (g : D.Pass i m lam b fwd y z) :
    D.Pass i m lam (a + b) fwd x z := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, g⟩ := g
  exact ⟨_, h.trans g⟩

theorem Pass.composable : Pass.Composable := by
  intro D i m lam a b fwd x y z
  exact Pass.trans

theorem Pass.symm (h : D.Pass i m lam a fwd x y) :
    D.Pass i m lam a (!fwd) y x := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.symm⟩

/-- Iterate a sequence of passages with uniform cost. -/
theorem Pass.iterate {n : ℕ} (hn : n ≠ 0) (x : ℕ → D.State)
    (h : ∀ j < n, D.Pass i m lam a fwd (x j) (x (j + 1))) :
    D.Pass i m lam (n * a) fwd (x 0) (x n) := by
  induction n with
  | zero => exact (hn rfl).elim
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      rw [Nat.cast_one, one_mul]
      exact h 0 (Nat.lt_succ_self 0)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (ih h0 (fun j hj => h j (Nat.lt_succ_of_lt hj))).trans (h n (Nat.lt_succ_self n))

end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

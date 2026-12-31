module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponents in Sobolev product estimates

A shared definition for the classical torus estimates, Moser and cylinder calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

/-- Admissible Sobolev exponents for a bilinear estimate
`H^s × H^t → H^u`. Includes non-endpoint and endpoint cases. -/
def SobProd (n : ℕ) (s t u : ℝ) : Prop :=
  (0 ≤ s + t ∧ u ≤ s ∧ u ≤ t ∧ (n : ℝ) / 2 < s + t - u) ∨
  (0 < s + t ∧ u < s ∧ u < t ∧ (n : ℝ) / 2 ≤ s + t - u)

namespace SobProd

variable {n : ℕ} {s t u : ℝ}

theorem symm (h : SobProd n s t u) : SobProd n t s u := by
  unfold SobProd
  rw [add_comm t s]
  exact h.imp (fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩) (fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩)

theorem mono {s' t' u' : ℝ} (h : SobProd n s t u) (hs : s ≤ s') (ht : t ≤ t') (hu : u' ≤ u) :
    SobProd n s' t' u' :=
  have hst := add_le_add hs ht
  have hfull := sub_le_sub hst hu
  h.imp
    (fun ⟨a, b, c, d⟩ => ⟨a.trans hst, hu.trans (b.trans hs),
      hu.trans (c.trans ht), d.trans_le hfull⟩)
    (fun ⟨a, b, c, d⟩ => ⟨a.trans_le hst, hu.trans_lt (b.trans_le hs),
      hu.trans_lt (c.trans_le ht), d.trans hfull⟩)

theorem self_right (hs : (n : ℝ) / 2 < s) (ht : -s ≤ t) (ht' : t ≤ s) : SobProd n s t t :=
  .inl ⟨neg_le_iff_add_nonneg'.mp ht, ht', le_rfl, by simpa using hs⟩

theorem self_left (ht : (n : ℝ) / 2 < t) (hs : -t ≤ s) (hs' : s ≤ t) : SobProd n s t s :=
  (self_right ht hs hs').symm

theorem self (hs : (n : ℝ) / 2 < s) : SobProd n s s s :=
  self_right hs (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl

end SobProd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

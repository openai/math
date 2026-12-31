module

public import OAI.NumberTheory.Langlands.Digit.Physical

/-!
# Positive lattice tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

variable (p : ℕ) [Fact p.Prime]

/-- Single coefficient on a cyclic digit label. This presents the target as
A modulo p^k. -/
def DA.ofCoeff (k : ℕ) : AinfC p →ₗ[AinfC p] DA p (ZMod (p^k)) :=
  LinearMap.toSpanSingleton _ _ (DA.ι p 1)

lemma DA.ofCoeff_apply (k : ℕ) (a : AinfC p) : DA.ofCoeff p k a = a • DA.ι p 1 := rfl

/-- Test by a single row at a prescribed depth profile.
The profile takes log-frequency u as input. -/
structure Row (D : Type) [AddCommGroup D] where
  k : ℕ
  f : DA p D →ₗ[AinfC p] DA p (ZMod (p^k))
  depth : ℝ → ℝ

variable {p} {D : Type} [AddCommGroup D]

/-- Test lattice: impose the row on the standard lattice. -/
def Row.lat (r : Row p D) : DShell p D :=
  fun u => std p _ ⊓ (shift (r.depth u) (std p _)).comap (locMap r.f)

/-- Impose a list of row tests. -/
def rows (rs : List (Row p D)) : DShell p D :=
  (fun _ => std p _) ⊓ ⨅ r ∈ rs, r.lat

lemma mem_rows_iff {rs : List (Row p D)} {u : ℝ} {x : Loc p (DA p D)} :
    x ∈ rows rs u ↔ x ∈ std p _ ∧
      ∀ r ∈ rs, locMap r.f x ∈ shift (r.depth u) (std p _) := by
  simp only [rows, Row.lat, Pi.inf_apply, iInf_apply, Submodule.mem_inf, Submodule.mem_iInf,
    Submodule.mem_comap]
  exact ⟨fun h => ⟨h.1, fun r hr => (h.2 r hr).2⟩, fun h => ⟨h.1, fun r hr => ⟨h.1, h.2 r hr⟩⟩⟩

end OAI.NumberTheory.Langlands.Digit

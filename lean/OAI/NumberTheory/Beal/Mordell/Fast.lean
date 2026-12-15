module

public import OAI.NumberTheory.Beal.Mordell.Checker
import OAI.NumberTheory.Beal.Tactic.InlineNat

/-!
Optimizing the checker for the kernel. Inline it all (down to Nat
primitives) as a DAG, and prove equality by reflexivity. We do this
parametrically in the recursor to avoid reducing folds at
optimization/proof time.

Before inlining, insert cuts at layer boundaries. These are meant
to improve how much of the DAG gets rebuilt at each call. We retain
a function boundary (using a trivial identity fence) but break up
the form argument into its six naturals to enable more sharing.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

def hold {α : Type} (x : α) := x

def cut {α : Type} (test : Form → α) (f : Form) : α :=
  hold (fun a b c₁ c₂ d₁ d₂ => test ⟨a, b, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩)
    f.a f.b f.c.plus f.c.minus f.d.plus f.d.minus

def staged (r : Recursor) : ℕ → ℕ → Test :=
  letI : Folds := ⟨@r⟩
  search (cut (form (cut (sieve (cut (solve (cut angle)))))))

set_option maxRecDepth 2000 in
def quick : Recursor → ℕ → ℕ → Test := inline_nat [hold] staged

theorem quick_eq (r : Recursor) : quick (@r) = @checker ⟨@r⟩ := by inline_nat_rfl

def fast := quick (@Nat.rec)

theorem fast_eq : fast = checker := quick_eq _

end OAI.NumberTheory.Beal.Mordell.Check

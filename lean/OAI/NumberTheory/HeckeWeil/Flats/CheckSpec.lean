module

public import OAI.NumberTheory.HeckeWeil.Flats.Sign

/-!
# Signed contractions with permutation tags

Cost specification.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical

/-- Guess-and-check sign sum, with bounds on guesses and deterministic gates. -/
def Checks {α : Type} [Bus α] (f : α → ℚ) (g k : ℕ) : Prop :=
  ∃ b ≤ g, ∃ s : α × Bits b → SignType, Gates s k ∧
    ∀ x, f x = ∑ u, (s (x, u) : ℚ)

/-- Assignment to pins of a Tag call. -/
@[ext] structure Call (n w : ℕ) where
  dst : Fin n → Fin n
  src : Fin n → Bits w
  tgt : Fin n → Bits w

variable {n w : ℕ}

derive_bus Call n w

namespace Call

instance : Fintype (Call n w) := .ofFinite _

def Valid (c : Call n w) : Prop :=
  Function.Bijective c.dst ∧ ∀ i, c.tgt (c.dst i) = c.src i

def eval (c : Call n w) : ℚ := if c.Valid then 1 else 0

def idle (n w : ℕ) : Call n w := ⟨id, fun _ _ => false, fun _ _ => false⟩

instance : Inhabited (Call n w) := ⟨idle ..⟩

@[simp] theorem valid_idle : (idle n w).Valid :=
  ⟨Function.bijective_id, fun _ => rfl⟩

@[simp] theorem eval_idle : (idle n w).eval = 1 := ite_eq_left valid_idle

end Call

/-- Cut open a number of Tag calls and present the rest by guess-and-check.
Call pins are not counted among guesses. -/
def Tagged {α : Type} [Bus α] (f : α → ℚ) (n w count g k : ℕ) : Prop :=
  ∃ t ≤ count, ∃ F : α × (Fin t → Call n w) → ℚ, Checks F g k ∧
    ∀ x, f x = ∑ cs, F (x, cs) * ∏ i, (cs i).eval

end OAI.NumberTheory.HeckeWeil.Flats

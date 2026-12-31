module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp

/-!
# Gleam on the digit warp

Specialize Chimes to the standard prime-power coefficient system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Local Studio

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {S : Spools R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe} {C : Carillon S n G}
variable (L : Chimes C) (p : ℕ) [Fact p.Prime]

lemma gleam_primary (m : ℕ) : PPrimary p (digit p m) := by
  refine ⟨m, fun x => ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The Gleam along the single-digit rail. -/
def Chimes.gleam : Gleam p (S.warp p) n where
  clock m := L.clock p _ (gleam_primary p m)
  down h _ _ i := L.natural i (gleam_primary p _) (gleam_primary p _) (digit.down p h)

lemma Chimes.gleam_clock (m) :
    (L.gleam p).clock m = L.clock p _ (gleam_primary p m) := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Local

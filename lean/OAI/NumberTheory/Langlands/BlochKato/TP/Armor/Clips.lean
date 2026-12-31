module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Cash

/-!
# Clipping exponents on coefficient systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio



lemma clips {R D : Type} [Ring R] [PartialOrder D] (S : Spools R D)
    {U : Coef} {N : ℕ} (h : ∀ x : U, N • x = 0) : Clips N (S.F U) := by
  intro d x
  have e : N • AddMonoidHom.id U = 0 := AddMonoidHom.ext h
  have f := S.wmap_nsmul N (M := U) (AddMonoidHom.id U) d
  rw [e, S.wmap_zero, S.wmap_id] at f
  exact congrArg (fun g => g.f x) f.symm

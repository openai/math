module

public import OAI.NumberTheory.Langlands.DG.Basic
public import Mathlib.Algebra.Module.Torsion.Field

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

theorem Deg.unique {G : Gr} {i j : ℤ} {x : G} (hi : Deg i x) (hj : Deg j x) (hx : x ≠ 0) :
    i = j := by
  have e : (i:ℚ) • x = (j:ℚ) • x := hi.symm.trans hj
  have : (i:ℚ) = j := smul_left_injective ℚ hx e
  exact_mod_cast this

theorem deg_pure {n : ℤ} {V : Type} [AddCommGroup V] [Module ℚ V] (x : Gr.pure n V) :
    Deg n x := rfl

end OAI.NumberTheory.Langlands.DG

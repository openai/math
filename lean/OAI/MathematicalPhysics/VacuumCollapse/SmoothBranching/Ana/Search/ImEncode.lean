module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search.Search

/-!
# Consensus from effective compactness

This is the computational step in Im3. The search is sandwiched between
`Strong` and `Weak` from the semantic candidate specification in `Search`.
It is enough to have *some* strong candidate. A priori different weak
candidates might have different cylinder metrics etc.; just require
consensus on the values in question.

Compare Im3: very similarly we use consistency conditions on jets, effective
compactness and uniqueness. Here we use the geometric uniqueness criterion
so we need not single out a particular computational gauge, and include in
the compact search the ray and Jacobi fields themselves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search

set_option autoImplicit false

public section

class ImEncode : Prop where
  run {d : Data} {δ j C : ℝ} (hd : Eff d) (hδ : Eff δ) (hj : Eff j) (hC : Eff C)
      (hδp : 0 < δ) (hCl : 1 < C) (hex : ∃ c, Strong d δ j C c)
      {L : ℝ} {b v : V 3} {f : ℝ → ℝ}
      (h : ∀ c, Weak d δ j C c →
        c.L = L ∧ c.base = b ∧ c.dir = v ∧ ∀ q : ℝ, 0 ≤ q → c.value q = f q) :
      Eff L ∧ Eff b ∧ Eff v ∧ Eff (fun q : Set.Ici (0 : ℝ) => f q)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search

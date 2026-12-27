module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Prelude
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Exit

/-!
# Producing motions
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

namespace Net

variable {E : Type} [Fintype E]
variable {p : Nat.Primes} {N : Net (E ⊕ Bool) X}

/-- Motions from transitivity. -/
theorem viaTrans
    (hX : 0 < len X) (hk : ((p : ℕ) : End X) = 0) (hc : 4 ≤ Fintype.card E)
    (hG : N.Graded) (hP : N.Passage)
    (q : Phase p) (h : ∀ r > 0, phase p r = q → N.Transitive r) :
    ThinAt p N q := by
  exact motions hX hk hc hG hP q h

/-- Finding a phase with motions, from coincidence and rescaling. -/
theorem viaCoin
    (hX : 0 < len X) (hk : ((p : ℕ) : End X) = 0) (hc : 4 ≤ Fintype.card E)
    (hG : N.Graded) (hP : N.Passage)
    (h : ∃ e r s, N.Coincidence (early e) r s)
    (scale : ∀ j : ℤ, ∃ N' : Net (E ⊕ Bool) X, N'.Graded ∧
      (∀ e r s, N.Click (early e) r s ↔ N'.Click (early e) r s) ∧
      (∀ r s, N.Click late r s ↔ N'.Click late ((p : ℝ)^j * r) ((p : ℝ)^j * s))) :
    ∃ q : Phase p, ThinAt p N q := by
  exact (transitive_of_coin hX hk hc hG hP h scale).imp (viaTrans hX hk hc hG hP)

end Net

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

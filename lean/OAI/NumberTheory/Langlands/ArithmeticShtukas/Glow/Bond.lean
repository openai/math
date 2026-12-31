module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-!
# A small-payment bond

One economic input to P5 vertical detection at an actual yearly station,
on the active X side. A single mask and aperture, and a fixed static
satellite width. Asks that the beta arrow (whole-mask cash flow) and
the sub-mask cash flows from sources after charging a small X fee
are jointly epic. Uniformly at all sufficiently large active widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Peak PIT Supply Lab Wall Rees
open scoped Ac

variable {r : Roster} {S : Shape r} {I : Type} {B : Machine I}
    {x y : Pod S B} {v : Arena S B} {H : Heart} {K : Type}

/-- Charge the active X fee, ignoring prior X yaw. -/
def surcharge (a : Bracket x y) (z : x.P.Yaw) : Bracket x y :=
  {a with left := {a.left with yaw := z}}

/-- The identity of portfolios, from the surcharged one. -/
def refund (a : Bracket x y) (z : x.P.Yaw) : Lots (surcharge a z) a :=
  fun _ => Mat.id _ _ _

def Shared (b : Bourse x y H K) (j : ℚ) (full : K)
    (a : Bracket x y) (z : x.P.Yaw) :=
  ∀ ⦃Z⦄ (q : Mor ((b.delta j).obj a) Z),
    b.beta j full a ≫ₐ q = 0 →
    (∀ k, b.base.map (refund a z) ≫ₐ b.beta j k a ≫ₐ q = 0) →
    q = 0

def Bond (p : Duo x y v) (b : Bourse x y H K) (h : ℚ) (j : Window h)
    (sat : Qty) (full : K) (e : x.P.E) :=
  ∃ R δ : ℚ, 0 < δ ∧ ∀ a : Bracket x y,
    Bracket.Open p h a →
    a.left.yaw = 0 → a.right.yaw = 0 →
    R • x.F.extend x.H ≤ a.left.width →
    a.right.width = sat →
    ∀ d : ℚ, 0 ≤ d → d ≤ δ →
      Bracket.Open p h (surcharge a (d • e.val)) →
      Shared b j full a (d • e.val)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Equipped.Vest

/-!
# Vest interface

Fitting markers on the loft.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code Mirror Spindle Var Hull.Cross
open scoped Ac Space

variable [Division] [TorsionData] [Phases]

variable {C D N : Ac.{0}} [Tensor C] [Abel C] [Space C] [Abel N] [Space N]
  [Tensor D] [Abel D] [Measured D] [LengthComplete D] [Space D]
  {I Λ : Type} [Fintype Λ] {x : I → C} {Z : D} {M : ModeAlg}

/-- Compatibility with Studio, and partition into cells offered at zero. -/
structure Tailored (s : Studio M Z) (e : Exhibition Λ x Z) : Prop where
  works (w c p K) : e.bid w c p K →
    s.reg w c K ∧ ∀ t : Ticket M w, t.Transverse p → t.degree s c K = 0
  cell (w l) : e.bid w .one 0 (e.cell w l)
  total (w K) : (∀ l, e.cell w l ≤ K) → (⊤ : Sb (w.eval Z)) ≤ K
  proj (w l) : ∃ f, (e.cell w l).incl ≫ₐ f = aid _ ∧
    ∀ m, l ≠ m → (e.cell w m).incl ≫ₐ f = 0

/-- Any loft wears these markers. -/
def Dresses {e : Exhibition Λ x Z} (t : Stamp N e) (s : Studio M Z)
    (c : Compass Z) (y : Yaw Z) : Prop :=
  ∀ (w : Tree) {G : Ac.{0}} [Abel G] [Measured G] {S : Atelier G (Ticket M w)}
    {U : G} {r : S.M U} {g : AF G D} {i : Lens g U (w.eval Z)},
    S.Illustration r s i → S.Runway r →
    ∃ (A : Diagram w.channel G) (F : Cloth S A) (_ : Space G) (h : U = A 0),
      Equipped F s (ink D) c y (h ▸ i) ∧ ∀ l, Seal F (h ▸ i) (t.post w l)

class CoatAPI : Prop where
  dress {C D N : Ac.{0}} [Tensor C] [Abel C] [Space C] [Abel N] [Space N]
    [Tensor D] [Abel D] [Measured D] [LengthComplete D] [Space D]
    {I Λ : Type} [Fintype Λ] {x : I → C} {Z : D} {M : ModeAlg}
    {s : Studio M Z} {e : Exhibition Λ x Z} {t : Stamp N e}
    (ht : t.Valid) (anchor : Tailored s e) (color : ∀ Y : D, Linear (tRight Y)) :
    ∃ c y, c.Steady ∧ y.Coherent ∧ Dresses t s c y

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

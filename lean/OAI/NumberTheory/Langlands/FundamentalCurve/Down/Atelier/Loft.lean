module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Generated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ticket

/-! Basic interface of Atelier-to-Studio realization. An illustration is a root
model identified with the Studio column object, with all fees at all cuts
given by the corresponding charges on regular Studio cuts. The loft upgrade
(`LoftAPI`) supplies the necessary tightness and Euler properties.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
  {M : ModeAlg} {w : Tree}
  {G : Ac.{0}} [Abel G] {Z : G}

namespace Atelier

variable (S : Atelier G (Ticket M w))

/-- Good root model for the list exposures. -/
structure Stock (x : S.M Z) : Prop where
  generate : S.Generated x
  total (t) : S.d t x ⊤ = 0
  nonpos (t) (c) (U) : S.d t (S.col c x) U ≤ 0
  currency {Y} (y : S.M Y) (U) :
    (fun t => S.d t y U) ∈ Currency M w

/-- Exhibits the regular-column part of a Studio at a given word. -/
structure Illustration [Measured G] (x : S.M Z)
    {X : C} (s : Studio M X) {g : AF G C} (i : Lens g Z (w.eval X)) :
    Prop extends S.Stock x where
  shell : Shell i (s.reg w)
  charge (t) (c) (U) :
    S.d t (S.col c x) U = t.degree s c ((i.col c).cut U)

end Atelier

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

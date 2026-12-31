module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Loft
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CensorAPI

/-! Passenger interface of the Euler and column toolkit.
"G" is a regular-cut abelian category; root with Illustration tracks actual
Studio cuts via a `Shell`. Plus tightness, power duets and paid packs.
Loft module designer takes as spec to construct from Valid Studio.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var
open scoped Ac

variable {M : ModeAlg} {w : Tree}
  {G : Ac.{0}} [Abel G] [Measured G]

namespace Atelier

variable (S : Atelier G (Ticket M w)) {Z : G}

/-- Additional strength of the root in a loft, for filling out
invariant tickets. -/
structure Runway (x : S.M Z) : Prop extends S.Stock x where
  tame : S.Tame
  spans : S.Spans
  duet (p xs ys zs) : Rich (xs ++ ys) → Slide xs ys zs →
    ∀ n, S.PowerDuet ⟨p,xs⟩ ⟨p,ys⟩ ⟨p,zs⟩ n x
  pay (p qs) : Rich qs → ∀ c xs ys,
    S.Pays (S.col c x) ⟨p,qs⟩ ⟨p,xs⟩ (Ticket.blend p xs ys) 0
  rebate (p qs) : Rich qs → ∀ c u v,
    S.Pays (S.col c x) ⟨p,qs⟩ (.hit p u)
      (Ticket.blend p [u] [v]) (bonus (M.a)⁻¹ (.hit p u) (.hit p v) (.hit p (u+v)))

end Atelier

class LoftAPI : Prop where
  build {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {M : ModeAlg} {X : C} (s : Studio M X) (hs : s.Valid) (w : Tree)
    {D : Ac.{0}} [Abel D] [Measured D] {a : AF D C} {Y : D}
    (j : Lens a Y (w.eval X)) (ha : TightAF a)
    (clear : ∀ c U, s.reg w c U → ∃ V, (j.col c).cut V = U) :
    ∃ (G : Ac.{0}) (_ : Abel G) (_ : Measured G) (S : Atelier G (Ticket M w)) (Z : G)
        (x : S.M Z) (g : AF G D) (i : Lens g Z Y),
      TightAF g ∧ S.Runway x ∧ S.Illustration x s (i.seq j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

module

public import OAI.NumberTheory.EllipticRank.Inv.Spacing
public import OAI.NumberTheory.EllipticRank.Inv.Palette

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette

open Lean.Parser.Tactic

/-- `pay [h,...]` is shorthand for `grains P.s.grain [h,...]`,
unfolding `dust`, `fee`, `slack` and `disc`. As with `grains`, not gathering facts
from ambient locals unless `pay * ...`. The local variable `P` must be
named literally. -/
syntax (name := tacticPay) &"pay" optConfig (" *")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

macro_rules
  | `(tactic| pay $c:optConfig $[*%$a]? $[[$hs,*]]? $[unfold [$us,*]]?) => do
    let ds := #[``Scale.dust, ``Scale.fee, ``Scale.slack, ``Scale.disc].map Lean.mkIdent
    let unfoldings := ds ++ (us.map (·.getElems)).getD #[]
    let p := Lean.mkIdent `P
    `(tactic| grains $c:optConfig (Scale.grain (Palette.s $p)) $[*%$a]? $[[$hs,*]]?
        unfold [$unfoldings,*])

end OAI.NumberTheory.EllipticRank.Inv.Palette

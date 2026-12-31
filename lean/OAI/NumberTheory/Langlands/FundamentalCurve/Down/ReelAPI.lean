module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Score

/-! Master-meter construction. One word at a time, starting after transverse
Marker geometry on the loft. Includes extension of any given meter on Pool
(in particular the Ledger refinement). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var
open scoped Ac

class ReelAPI [Division] : Prop where
  exists_reel {M : ModeAlg} {w : Tree} {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    (F : Cloth S A) [F.Still]
    (ready : S.Runway (F.m 0)) (weft : Weft F)
    {s : Pigment G} (tints : S.Tints s) (sketch : Sketches (gallery s) A)
    {Λ : Type} [MeasurableSpace Λ] [StandardBorelSpace Λ] (base : Meter F.Pool Λ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
        (r : Reel F Ω) (label : Ω → Λ) (h : Measurable label),
      r.m.map label h = base ∧ r.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

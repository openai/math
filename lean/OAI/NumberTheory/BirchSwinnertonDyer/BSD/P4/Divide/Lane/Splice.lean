module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Lane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Pennies

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound


open LegTwist
variable {C : Context} {W : WX C} {ι : Type} [Fintype ι]

/-- Patch Tate transport corrected by time. A pure archimedean fee
suffices even though we may introduce finite-place costs
when separating the pieces. -/
theorem Lane.patch (m : Lane W) (h : Pattern W.b.u ι)
    {w} (hw : W.Valid w) (z ζ : Cut W.P)
    (hx : ∀ i, h.price i • Pole.H ≤ z.val i)
    (hy : ∀ i, h.ε • Pole.H ≤ ζ.val i) :
    ∃ f : Oar h.N (pack m.x h.a w) (pack m.y h.b w)
        [m.e h.total] (pinCut m.x z + pinCut m.y ζ : Cut W.T).val,
      ∀ j, m.Spliced (dip (m.thinTo (h.le_total j)) f) := by
  exact m.patched h hw z ζ hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

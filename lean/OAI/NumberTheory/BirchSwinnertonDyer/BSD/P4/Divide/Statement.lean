module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 BSD.Bound SharedCat


structure Divide.RateOK (C : Context) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  kill {W : WX C} (light : W.b.Light) {w} (hw : W.Valid w)
    (x : W.I) {q r} (hq : Lin W.b.u q) (hr : Lin W.b.u r) (le : q ≤ r)
    (l : Cut W.L) (hl : ∀ i, l.val i = Leg.band (q i) (r i))
    {N : W.α → ℝ} (nn : ∀ i, 0 ≤ N i)
    (p : Cut W.P) (hp : ∀ i, (K * Real.exp (r i) * N i) • Pole.H ≤ p.val i) :
    QSlot.Killed ((⟨w,[LegTwist.legCut x l]⟩ : W.Tray).slotPrec N) (LegTwist.pinCut x p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

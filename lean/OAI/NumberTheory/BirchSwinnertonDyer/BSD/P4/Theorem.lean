module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Statement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Implementation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 BSD.Bound SharedCat



lemma Divide.exists_rate (C : Context) : ∃ K, Divide.RateOK C K := by
  exact Divide.prove_rate C

namespace Context

def divideRate (C : Context) : ℝ := (Divide.exists_rate C).choose

lemma one_le_divideRate (C : Context) : 1 ≤ C.divideRate :=
  (Divide.exists_rate C).choose_spec.one_le

lemma killed_leg {C : Context} {W : WX C} (light : W.b.Light) {w} (hw : W.Valid w)
    (x : W.I) {q r} (hq : Lin W.b.u q) (hr : Lin W.b.u r) (le : q ≤ r)
    (l : Cut W.L) (hl : ∀ i, l.val i = Leg.band (q i) (r i))
    {N : W.α → ℝ} (nn : ∀ i, 0 ≤ N i)
    (p : Cut W.P) (hp : ∀ i, (C.divideRate * Real.exp (r i) * N i) • Pole.H ≤ p.val i) :
    QSlot.Killed ((⟨w,[LegTwist.legCut x l]⟩ : W.Tray).slotPrec N) (LegTwist.pinCut x p) :=
  (Divide.exists_rate C).choose_spec.kill light hw x hq hr le l hl nn p hp

end Context
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

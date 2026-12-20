module
public import OAI.NumberTheory.BSD.C11.A.Twin.Available
public import OAI.NumberTheory.BSD.C11.A.Twin.CanPad
public import OAI.NumberTheory.BSD.C11.H.W.Limit
public import OAI.NumberTheory.BSD.Central.Deck.Sum

/-!
# Simultaneous realizations on W

Alongside producing W on the pure degree side, transfer realizations from
its source systems to the centered W script. This also gives full tensor
degree compatibility for that script.
-/

public section

namespace OAI.NumberTheory.BSD.C11

class TwinFinish : Prop where
  finish {G : PhaseGroup} {D : Deck G} {I : ℕ → Type}
      (e : ∀ n, D.Shop (I n))
      (sum : Deck.Shop.Sum wFilter e)
      (pad : ∀ n, ∃ s : D.Story, CanPad s ∧ Nonempty ((e n).Flashback s))
      {a : ℝ} {β : Set.Ioc (0 : ℝ) 1}
      {R : RawW (fun n => (e n).M)}
      (av : ∀ n, Twins.Available (e n) β (R.P n).S)
      {p : R.Print sum.PM}
      (lim : p.Limit sum.ultra_PM a β) :
      (∃ T : Twins true sum.shop (Fin 2) p.Y, T.Final p.ctr) ∧ p.ctr.Warps

end OAI.NumberTheory.BSD.C11

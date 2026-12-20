module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Service
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Stock

/-! Retaining launch properties. -/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy
universe uI uL

public class Retention : Prop where
  strong {B : Blocks} {v : Dims B} {O : Orchard.{uI, uL} v}
      {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Linear KB]
      {I : Type} [Fintype I] [DecidableEq I]
      {K γ : ℝ} {n : ℕ} {τ : ℝ}
      {Z : PermObj C O.Lane I} (hK : 1 ≤ K) (hw : Z.GoodWidth K γ n)
      (W : O.Launch Z.X Z.F (-τ * Real.sqrt n))
      {P : O.Path} {H : P.Hull} (h0 : P.stage 0 = W.stage)
      (hn : ∀ t, P.Named (W.lifts t)) (g : H.Best) :
    (H.band g.toBasic).Strong Z.π K γ n τ

end OAI.NumberTheory.BSD.RADCOM.Orchard

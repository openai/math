module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Kite
public import OAI.NumberTheory.Langlands.FundamentalCurve.ArchMatch

/-! # Horizontal gauge from Kite -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve

class KiteAPI : Prop where
  gauge {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    {z : L.Z} {v v' : B.R.Place} {d d' ε : ℝ} :
    0 ≤ d → 0 ≤ d' → Kite L z v v' d d' ε →
    ∃ g : Gauge L.H,
      let i := (L.horiz false).realize.toTMap
      g.Approx i v d ε ∧ g.Approx ((L.D.translate false z).toTMap.seq i) v' d' ε

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JetAPI.JetAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Complete
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.NibPrice
import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PackProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Wax
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Slice
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure

/-! # Closure for Jet -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

theorem jetAPI : JetAPI := by
  let := RadAPI.proved
  apply jetAPI_of_gold
  · intro D _ _ _ _ _ _ _ _ m _ i a L c H t hc hH ht
    have p : D.Pearls m i := Desk.pearls Pack.proved m i
      (fun c => D.B.gauge_ball D.E m D.closed c (D.leaves (Coef.pair m)).subtype)
    exact p.lever hc a L H t hH ht
  · intro K _ _ _ _ _ _ A w ha d
    exact A.vol_bench w ha d

end OAI.NumberTheory.Langlands.BlochKato.TP.Local

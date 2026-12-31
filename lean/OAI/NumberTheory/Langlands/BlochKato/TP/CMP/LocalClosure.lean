module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.PunctAPI.LocalAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Compose
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Chime.Pitch
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Fuel
import OAI.NumberTheory.Langlands.FinPlace.Residue

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

theorem punctAPI [SysAPI] [HaveSpray] (h : Point.Completion) : PunctAPI := by
  constructor
  intro K _ _ _ _ _ _ _ _ _ S B A L p f w b rate pix ℓ prime
  obtain ⟨R,v⟩ := rate
  have : Fact ℓ.Prime := ⟨prime⟩
  exact Punct.punctual h p.toPrimed f w b
    (fun r => r.F.fuel R (p.weft _) (p.elite _) pix)
    (Punct.Chime.played (fun q => q.resCard_comp))

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

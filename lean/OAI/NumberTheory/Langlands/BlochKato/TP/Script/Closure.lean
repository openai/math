module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.API
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Pre
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Produce
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Mount.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Lift

/-! # Script engine closure -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Registry

public theorem api : API := by
  intro _ _ _ _ _ P V _ _ _ _ _ _ _ _ R Good E b h pin eng hg pad hm hH hp sc hr up
  have hs := regulated hm hH E h
  refine produce hs hr.toValid ?_ (fun a => hp _) eng pad up ?_
  · intro r
    rw [← map_smul, ← hp]
    exact hH r
  intro n hn
  have hn' : 0 < n := by omega
  have : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨D,d,_,hv,hw,hu,he⟩ := hr.stage n hn
  apply Compiler.Mount.mount hg hs.valid (D := 2) (by norm_num) hm hH hu
  refine pre hs ?_ hn' sc hv hw ?_
  · intro a r
    change b.pin _ = _ • b.pin _
    rw [hp, hp, map_smul]
  · intro e c hc
    exact ⟨hc.1, Spike.Champ.Triggered.lift hc (he e)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script

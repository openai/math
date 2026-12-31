module

public import OAI.NumberTheory.Langlands.Arrows.AtlasPrism
import OAI.NumberTheory.Langlands.Arrows.Scene.SolarProof
import OAI.NumberTheory.Langlands.Prism.PrismSun
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BT.AptAPI

/-!
# Charge compatibility with arithmetic rooms
-/

namespace OAI.NumberTheory.Langlands.Arrows

public theorem atlasPrismTheorem : AtlasPrismTheorem where
  spec := by
    intro _ _ _ _ _ A g w v X Q x
    have h : IsSolar 0 0 ((w v).readLocal Q) := {
      norm y := by rw [← dist_eq_d₂, ← dist_eq_d₂, ← (w v).readLocal_zero Q, (w v).dist_readLocal]
      map_shift := (w v).readLocal_shift Q
      monotone := (w v).monotone_readLocal Q
    }
    have k := ((A.sun v).prism_sends g x).post h
    have e : (((A.sun v).prism g X).post h).strip = Q.prism.strip := by
      funext a b u
      rw [Prism.strip_post, Scene.Solar.prism_strip, (w v).readLocal_shift, A.strip_eq]
    have l : Q.prism.Sends (g.pack x) ((w v).readLocal Q (A.sun v x)) := by
      rwa [Prism.Sends, ← e]
    exact ⟨l, l.send_eq⟩
  continuous := by
    intro _ _ _ _ _ _ _ _ _ Q
    let := BT.cat Q
    exact ⟨Q.prism.continuous_send_sun, Q.prism.continuous_J_sun⟩

end OAI.NumberTheory.Langlands.Arrows

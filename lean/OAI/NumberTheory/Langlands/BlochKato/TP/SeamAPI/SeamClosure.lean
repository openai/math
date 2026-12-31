module

public import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.SeamProof
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure

/-!
# Closure of seam transfer
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem SeamAPI.proved : SeamAPI := by
  exact @proveSeam RadAPI.proved

end OAI.NumberTheory.Langlands.BlochKato.TP

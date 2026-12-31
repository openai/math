module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.AssemblyAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Production
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.World.Multiplier
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure

/-!
# Closure for the Y market theorem
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

theorem assemblyAPI : AssemblyAPI := by
  let := Epoch.standard
  intro _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ R _ d _ χ w W hr spark
  have := W.has_multiplier
  have := W.commute_multiplier
  have := RadAPI.proved
  have k := Pixel.kit R
  exact (get_carriage W.excellent rfl (Nat.frequently_atTop_iff_infinite.mpr hr.rendered.one)
    k.mark k.ghost hr.gallery (fun _ => hr.lit_ray) hr.lit).2 spark

end OAI.NumberTheory.Langlands.BlochKato.TP.Y

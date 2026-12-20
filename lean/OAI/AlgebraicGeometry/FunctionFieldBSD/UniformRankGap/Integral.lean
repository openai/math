module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
import OAI.NumberTheory.Transcendence.Geo.Log.Pole

/-! # Stalks detect sections of bundles on integral schemes -/

open _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} [IsIntegral X] {M : X.Mod}

public lemma VB.sections_stalk_injective (hm : M.VB) (x : X) :
    Injective (fun s : M.Sections => s x ()) := by
  intro s t e
  have h (s : M.Sections) (x : X) :
      (genericGen x).actMod M (s x ()) = s (genericPoint X) () :=
    (genericGen x).act_global s.isGlobal
  ext y
  apply (hm y).generic_injective
  rw [h, h, ← h s x, ← h t x]
  exact congrArg _ e

end OAI.NumberTheory.Transcendence.ModSh

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Tine.AbHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Tuning.Tuning

/-!
# Elliptic H¹
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology

open Common

namespace Ell

variable {K : Type} [Field K]

theorem exists_tine (E F : EC K) (b : K →+* Qbar) :
    ∃ (s : Tine E b) (t : Tine F b), s.Natural t := by
  exact Tuning.exists_tine E F b

theorem page_hol (E : EC K) (b : K →+* Qbar) : HolPlane (page E.toAV b) := by
  obtain ⟨s,-⟩ := exists_tine E E b
  exact s.hol

theorem page_odd (E : EC K) (b : K →+* Qbar)
    (hb : (starRingEnd ℂ).comp (arch b) = arch b) :
    OddPlane (page E.toAV b) := by
  exact Tuning.page_odd E b hb

theorem normalized (E : EC K) (b : K →+* Qbar) (e : Basis (Fin 1) K E.Lie) :
    ∃ s : Tine E b, s.lin (E.lieBaseChange (arch b) (e 0)) = 1 := by
  exact Tuning.normalized E b e

end Ell

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher

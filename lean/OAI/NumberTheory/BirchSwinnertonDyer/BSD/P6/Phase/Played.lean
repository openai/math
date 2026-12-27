module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Station
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Edge

/-!
Edge phase accessor.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}

private lemma accessor (h : Ready P e f F) (hw : (hs.wx u).Valid w) :
    h.edge hw = (h.exists_performed hw).choose := by
  rfl

lemma Ready.performed (h : Ready P e f F) (hw : (hs.wx u).Valid w) :
    Performed h hw (h.edge hw) := by
  rw [accessor]
  exact (h.exists_performed hw).choose_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase

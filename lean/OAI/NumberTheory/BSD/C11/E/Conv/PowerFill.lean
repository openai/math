module

public import OAI.NumberTheory.BSD.C11.E.Conv.Power
public import OAI.NumberTheory.BSD.AG.Curve.Theta
import OAI.NumberTheory.BSD.AG.Rel.FormCalc

namespace OAI.NumberTheory.BSD.C11.D.Lines
open AuxGeom AG

lemma proj_eq {P I : Type} [Fintype P] [Fintype I] (i : I) :
    proj P i = Map.lin (strip P i) := by
  classical
  apply Map.ext_proj
  intro p
  simp [proj, Map.row, strip, ite_smul]

public theorem powerAPI [Curve.CubeAPI] : PowerAPI where
  good h I _ s := by
    simp only [power]
    apply FormWith.sum
    intro i _
    rw [proj_eq]
    exact FormWith.lin (h (s i)) _

end OAI.NumberTheory.BSD.C11.D.Lines

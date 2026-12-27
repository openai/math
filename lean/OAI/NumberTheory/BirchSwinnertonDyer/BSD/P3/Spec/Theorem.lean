module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSensors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Angle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Marked.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Solution


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
open BSDSpec SAC

public theorem joint_result {u} (J : P2.Joint u) (hf : J.Full) (r : Tickets) :
    Laurent.Result (stockOf J r) := by
  intro b hb
  let A : P2.SensorAtlas := ⟨u,J,b,hb⟩
  obtain ⟨d,h⟩ := A.exists_best
  have w : Angle.AllWorld h.model := fun _ => P2.SensorAtlas.Marked.world _ _ hf
  exact ⟨_, Angle.delivers (subordinate_of_jets J r) w⟩

public theorem theoremProof : Laurent.Theorem := by
  obtain ⟨J,hf⟩ := P2.exists_joint ⟨_, Ultrafilter.of_le _⟩
  obtain ⟨r,sol⟩ := solution J hf
  exact ⟨_,_,sol,joint_result J hf r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

module

public import OAI.NumberTheory.Langlands.AG.Gr.Approximate
public import OAI.NumberTheory.Langlands.AG.Gr.Arena
import OAI.NumberTheory.Langlands.AG.Gr.StageUltra
import OAI.NumberTheory.Langlands.AG.Gr.Stadium
import OAI.NumberTheory.Langlands.AG.QC.FrameGeometry
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.FpqcTools
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.PerfectDescentClosure

/-! # Approximation criterion closure -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

@[scoped instance] theorem stadiumAPI : Gr.StadiumAPI k := by
  have := ampleAPI
  exact Gr.stadiumAPI k

@[scoped instance] theorem stageAPI : Gr.StageAPI k := by
  have := ampleAPI
  have := perfectAmpleAPI
  have := Grass.api
  apply Gr.stage_proof
  intro X _ M n h
  exact Zariski.of_openImm (h.framesIn n)

end OAI.NumberTheory.Langlands.AG.Concrete

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Pixel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cast.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.MotionTasks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Walks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.MatrixPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.TasksAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cast.Tracks


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P2 P3.Vol Log

lemma task_drift (R : Realization) (A : Finset ℝ) (k : ℝ)
    {m : ℕ × Cab k → Log.Shape} {F : MF (fun _ => End R.W.arch) (1+m) (1+m)}
    (h : ∀ G, tasks R A k G → Tracks G (testBase _) F) (hk : 0 ≤ k) (C : ℝ) :
    (Pixel.cast R A C k).Drift (fun q => Ban.matrixPi (F q))
      (fun _ => Ban.π _ (.inl ())) := by
  rw [tasks_eq] at h; exact Web.Cast.tracks R.W.finite (h _ ⟨hk,C,rfl⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion

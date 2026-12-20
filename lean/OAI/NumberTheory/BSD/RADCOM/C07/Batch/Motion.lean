module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Movement

/-!
# Motion law
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

theorem motionLaw [Coh.HorizontalAPI] [Cones.LoomTheory] : Kit.MotionLaw where
  get k := ⟨k.extern, fun _ _ h => h.timed⟩

end OAI.NumberTheory.BSD.RADCOM.Trials

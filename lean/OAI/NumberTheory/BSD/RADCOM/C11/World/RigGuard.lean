module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Ready
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Translate
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Raw

/-!
# The arithmetic guard

A raw system is guarded (relative to a diagram environment and rig)
if there exists a simultaneous realization with pre-grade readiness.
This instantiates the abstraction `Guard` for calibration.

This file: definition only.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Rig
open Sheet C11

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Strict] [D.G.Complete]
  {G : QGroup} {Φ : CoreAction W G}
  {F : W.Strong T} {L : Joint U T D}

def worldGuard (M : Rig F L Φ) (β : Beta) : Guard D.G where
  Holds {X σ} _ _ w :=
    ∃ (r : Realize G F L (QCol σ)) (v : Vis X),
      r.Sim w.words Quat.translate β w.e.correction v ∧ r.Ready M

end OAI.NumberTheory.BSD.RADCOM.Diag.Rig

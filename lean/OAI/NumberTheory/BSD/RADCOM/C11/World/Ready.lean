module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Realize
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bare

/-!
# Pre-grade readiness

For each probe, V bundles (all translates) are ready on the blank
pack, at some shift.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Diag

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W T D : Coh} [W.Here] [T.Strict]
  {G : QGroup} {Φ : CoreAction W G}
  {F : W.Strong T} {L : Joint U T D}
  {P : Type}

structure Ready (r : Realize G F L P) (M : Rig F L Φ) : Prop where
  ready (p : P) : ∃ c, M.Ready c r.blank (r.V p)

end OAI.NumberTheory.BSD.RADCOM.Realize

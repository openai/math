module
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Hear
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

/-- Provide enamel with the Costed laws. -/
theorem tested [Oven V] (c : Console E V) : c.Tested :=
  ⟨c.enamelwork,costed c⟩

module
public import OAI.NumberTheory.BSD.AG.Metric.Defs
public import OAI.NumberTheory.BSD.AG.Marks.Encode
public import OAI.NumberTheory.BSD.AG.Grade.Defs

/-!
# Sup norm on ordinary marker sections

Arithmetically this concerns horizontal registers. We take the sup norm
on **all complex points**, at all worlds. Here complex means the fixed
ambient algebraically closed field on which we have absolute values.
The norm is computed on a supporting scope; separately we prove
independence and compatibility through `encode`.

Here 'ordinary' refers to the stage flag (no division tower).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD
open RankCircuits RankCircuits.EC AG

/-- Sup norm on ordinary marker sections. -/
def supOrd (E : Geo) (W : Width) (w : World) (s : MarkVal) : ℝ :=
  let L := stage.line E Kalg.I false W.exists_in.choose W
  stage.sNorm L (algebraMap Kalg ℂ) w (decode L s)

/-- Internal implementation. -/
lemma supOrd_impl (E : Geo) (W : Width) (w : World) (s : MarkVal) :
    supOrd E W w s =
      let L := stage.line E Kalg.I false W.exists_in.choose W
      stage.sNorm L (algebraMap Kalg ℂ) w (decode L s) := by
  rfl

end OAI.NumberTheory.BSD

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks

/-!
# Global estimates on a correction

A token from an event is the quadratic correction there divided by `P`.
This gives it the same cost in estimates as an ordinary slot:
field supremum ≤ k², slice L² norm ≤ √k.

It is also localized to its source tile (for kR large).
Events needn't be close to the chosen pane time — there's automatic
smallness when far.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra RM Years Action MeasureTheory

variable [Request] [Design]

def Event.token [Moment] [Horizon] [KitPt] [StagePt] [TieSym] [RawKit]
    (e : Event) (P p q : ℝ) (x y : RunField) : RawField :=
  P⁻¹ • e.correction p q x y

variable [Scene] [RawKit]

/-- Crude price. -/
structure TokenBound (k : Hy ℝ) (v : Hy RawField) : Prop where
  point (z : Hy ESU) : fieldMag k v z ≲[faint] k ^ 2
  slice (t : Hy ℝ) :
    lpNorm (fun q => fieldMag k v (t, q)) 2 area3 ≲[faint] Real.sqrt k

variable [Pace] [Mosaic]

structure Score [Span] (i : HPane) (e : Hy Event) (v : Hy RawField) : Prop
    extends TokenBound (k := e.k) (v := v) where
  volume : lpNorm (fieldMag e.k v) 2 cylVol ≲[faint] Real.sqrt (e.k * e.tile.R)
  remote (z : Hy ESU)
      (hz : Ev (0.000002 * e.tile.R ≤ cdist z e.center))
      (hd : 1 ≺[faint] e.k * cdist z e.center) :
    fieldMag e.k v z ≺[coarse] 1
  sleep (h : ¬(Playing i e ∧ Ev (e.tile.Active e.k ∧ e.k ≤ e.tile.G))) (z : Hy ESU) :
    fieldMag e.k v z ≺[coarse] 1

class ScoreAPI [Kit] [Stage] [TieSym] : Prop where
  score [Span] [GoodSpan] {i : HPane} {x y : Hy RunField}
    (hx : Tested i x) (hy : Tested i y) {e : Hy Event} (he : Ev (e ∈ events)) (p q : Hy ℝ) :
    Score i e (e.token (P (mark i)) p q x y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

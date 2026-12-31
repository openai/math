module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampOrd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.RampPrism
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Solar reading of layer ramps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp
open Arith

variable {R : Arith} {X : R.Bundle} [Full R]

/-- Flag generating the layer ramp at height `t`. -/
def flag (r : LayerRamp X) (hx : 0 < X.rank) {t : ℝ} (ht : 0 ≤ t) :
    R.generic (X.row hx) :=
  (X.row hx).ofScore ⟨r.score.scale t, (r.scale_range ht).l2⟩

variable [HaveSun] {r : LayerRamp X} {t : ℝ}

lemma Good.canSun_flag (h : r.Good) (v : R.Place) (hx : 0 < X.rank) (ht : 0 ≤ t) :
    v.canSun (r.flag hx ht) = (r.lat v t).pt := by
  have hy := (h.sends v ht).post (v.totalSolar (X.row hx))
  exact congrArg Weight.val ((v.canSpec.sends_app (r.flag hx ht)).unique hy)

lemma Good.res_lat [SolarGrouping R] (h : r.Good) {u v : R.Place}
    (hv : v.SectorOf u) (hx : 0 < X.rank) (ht : 0 ≤ t) :
    u.res v (A := X.row hx) (r.lat u t).pt = (r.lat v t).pt := by
  rw [← h.canSun_flag _ hx ht, ← h.canSun_flag _ hx ht, SolarGrouping.res_canSun hv]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp

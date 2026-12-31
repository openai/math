module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.CaptureTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.CaptureBudget

/-!
# From a capture to a film
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Capture

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}
  {S : Arith}
  {P : PrimePlaces S} {r : ℝ} {a : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : a.Label G} {F : Filter (Profile G)}
  (c : Capture i t l F)
    [LengthComplete H] [S.Coherent] [S.NeutralTensor]

def film : Film i t where
  neutral := c.neutral
  rank := c.rank
  exact := c.exact
  dense := c.dense
  width := c.duration
  id := c.id
  trans := c.trans
  comm := c.comm
  monic := c.monic
  still := c.still
  carry p {_ _} hu h {_} M := c.carry hu p h M
  top hw := c.top hw
  bot hw := c.bot hw
  inf {_} hw {_} := c.inf hw
  pull {_} hw {_ _} := c.pull hw
  tensor {_} hw {_} := c.tensor hw
  bound {_} hw {_} M := c.bound hw M
  pair := c.pair


theorem test {w} (hw : 0 < w) {X} (M : Sb (i X)) (U) :
    U ≤ c.film.still hw M ↔ l.source.Obs F w (c.φ.sub M) (c.piece hw U) :=
  c.obs hw M U
end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

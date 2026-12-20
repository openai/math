module

public import OAI.NumberTheory.BSD.C05.Grid.Probe.Axes
public import OAI.NumberTheory.BSD.C05.Grid.Sect.DTest
public import OAI.NumberTheory.BSD.C05.Grid.Split.Good
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Freeze

/-!
# Tests for positive score (two pairs)

The score is a scaled, normalized and translated test volume on the two-pair axes.
We attach to this test the data for freezing to the first pair. A probe is OK
if its score bounded above by the normalized deficit of the frozen diagram.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05


structure Probe where
  test : DTest Probe.Ax
  width : DWidth Probe.Ax
  fee : ℝ
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  point : DFace Probe.Line
  isPoint : point.Point

namespace Probe
variable (q : Probe) {M : MarkAlg} {C : Stage}

/-- Normalized score (zero when mass is zero). -/
def score (d : GDiag M Ax C) (m : ℝ) : ℝ :=
  (q.test.vol d q.width - m * q.fee) / m * q.rate

/-- Mass factor for the freeze to first pair. -/
def factor : ℝ :=
  split.factor q.point

@[implicit_reducible] def line (d : GDiag M Ax C) : GDiag M Line C :=
  d.freeze split q.isPoint 0

/-- Normalized relative volume after the freeze to first pair. -/
def freq (d : GDiag M Ax C) (m : ℝ) (W : DWidth Line) : ℝ :=
  (q.line d).rvol ⊥ W / (m * q.factor)

variable (M) in
def OK (k : C.Scalars Kalg) : Prop :=
  ∀ (d : GDiag M Ax C) (m : ℝ),
    d.Good k m (DPairing.std (Fin 2)) → 0 < m →
    q.score d m ≤ 1 - q.freq d m 1

end Probe
end OAI.NumberTheory.BSD.C05

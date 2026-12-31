module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.ReelsAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture

import OAI.NumberTheory.Langlands.BlochKato.TP.Cark
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Spindle

/-!
# Spinning granted by good gauges

Assembly file.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Studio

theorem spinner
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {R : Rates K} [R.Valid]
    {D : Cadre K} {dye : D.Pigment}
    (B : Braid D dye) (T : TanShift D.E)
    (J : Type) [Fintype J]
    (eqp : D.Equipped R) (ok : dye.OK)
    (sg : D.ScalarGood B.sm) (sc : D.Scions dye B.sm) :
    Spinner B T J := by
  exact spinner_of (B.endorsed T eqp ok) (B.tuned T eqp sg)
    (B.crossed T eqp ok sg sc) eqp.rendered J

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit

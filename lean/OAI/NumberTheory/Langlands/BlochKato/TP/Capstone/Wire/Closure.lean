module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Assembly
import OAI.NumberTheory.Langlands.BlochKato.TP.Cark
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.CompletionClosure

/-! # Warranty from the finite kit -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire

open Studio

theorem shift (E : Point) : Nonempty (TanShift E) := by
  exact TanShift.exists_of_completion E Point.completion

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment} {R : Rates K}

theorem warranty (B : Braid D dye) (T : TanShift D.E)
    (he : D.Equipped R) (ok : dye.OK) (sg : D.ScalarGood B.sm)
    (sc : D.Scions dye B.sm) (sm : ∀ d m [NeZero m], B.sm d m m = Set.univ) :
    Warranty B T := by
  exact assembly B T he.rendered.one
    (B.crossed T he ok sg sc)
    (B.endorsed T he ok)
    (B.tuned T he sg)
    (fun d m _ x => by rw [sm]; trivial)

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire

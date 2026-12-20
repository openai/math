module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Unary
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Band

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve

variable (E : Curve) (w : ℝ) (P : E.Point KB) (b : ℝ)

/-- Kernel specification. The packet does not depend on the particular choice of matrix.
This lets us define it without requiring heavy archimedean/local infrastructure. -/
def JetSpec (J : (Mold.unary w).Mat (.unary b)) : Prop :=
  J.Global ⊤ ∧ ∀ D x, (J D).mulVec x = 0 ↔
    if usize b D < usize w D then E.Van P.toProj (usize b D) (E.bandSec KB (usize w D) x)
    else x = 0

def jetChoice : (Mold.unary w).Mat (.unary b) :=
  Classical.epsilon (E.JetSpec w P b)

end Curve

namespace Coh

variable (W : Coh) [W.Coords]

public def jet (E : Curve) (t w : ℝ) (P : E.Point KB) (b : ℝ) : W.G.Cut :=
  (W.η.arr ((W.lit.obj (.unary w)).enter t)).map
    (W.lit.map (E.jetChoice w P (min w b))).ker

end Coh
end OAI.NumberTheory.BSD.RADCOM

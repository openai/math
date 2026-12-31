module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook

/-!
# Ring by pairing

A final piece of information wanted from a book: on a primary,
without launch, measure the slot against the ground column. Due to the
two time periods and shifts this is an approximate formula; the fee is
very favorable compared to the payloads of interest. The inner time
mean is taken with fixed slow angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Book

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

variable {f : Gateway} (q : Book f)

/-- Read the residual by pairing the demand with the wave. -/
def reading (j : f.Glider) (b : GLine) (s : K) : KC :=
  let d := f.c.b.a * (2 * K.pi)
  let period := 2 * K.pi / f.c.y.time.inherited
  (∫ᶻ y in (0 : K)..d, ∫ᶻ x in (-1 : K)..1, ∫ᶻ t in (0 : K)..period,
    contract (star (q.wave j (x, y)))
      (b ((t, s - f.c.y.time.slow * t), x, y))) / d / period

def Audible : Prop :=
  ∀ (j : f.Glider) ⦃n b⦄, Ask f n (.primary j 1) b 0 →
    ∀ ⦃p⦄, Price p b → ∀ s, Price (p + f.c.f * f.c.m.v 234.4)
      (q.mass j * q.ring (.primary j 1) (b, 0) s - q.reading j b s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Book

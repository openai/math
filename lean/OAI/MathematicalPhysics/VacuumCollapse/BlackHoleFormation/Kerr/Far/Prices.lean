module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Market
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.WaveLaw

/-!
# Pointwise budget table

The bounds we take as input to tame estimates on nonlinear interactions at
a bulk probe. The costs of the differences include an extra factor ε; the
two waves individually have little-o gains; the curvature in the second
wave is controlled through one more derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Jet
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

structure Market.Rates (s : Market d) (L : Law P W A) (w w' : Wave d P W A) :
    Prop extends Good s where
  u : Quote s.c s.ε s.U true w.u w'.u s.R
  u_more : Bill s.c.succ s.U true w'.u s.R
  v : Quote s.c s.ε s.V true (L.v w) (L.v w') (s.X * s.R)
  v_more : Bill s.c.succ s.V true (L.v w') (s.X * s.R)
  a : Quote s.c s.ε s.G true w.a w'.a 1
  deep : Quote s.c s.ε (boost s.U) true (L.deep w) (L.deep w') s.y
  p : Quote s.c s.ε 1 true w.p w'.p 1
  q : Quote s.c s.ε s.G true w.q w'.q 1

abbrev Prices (L : Law P W A) (w w' : Wave d P W A)
    (l : Level) (n : ℕ) (ε : Hy ℝ) (p : Probe d.zone) (y : Hy ℝ) :=
  Market.Rates ⟨l, n, ε, p, y⟩ L w w'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

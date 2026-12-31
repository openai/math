module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI

/-!
# Replay through the overlap (Cl4)

Here is why the cost of the launch alone isn't sufficient.
The soft solver is accurate up to and some way past exponent b.
Above that threshold, the high wave solver is accurate, but we
have to check an overlap. On the overlap itself the launch cost looks
negligible. But tracing from this band **backwards** in time,
a frequency can increase to the actual launch frequency.

We construct a comparison field spanning both bands by patching
the soft field (localized about a red station) and a solution
built from echoed messages with a defect correction.

Below and through overlap we compare directly with soft. Above,
we test its wave operator *minus* corresponding launches.
For the latter we need only spatially high frequencies further
above: this helps in dealing with terms (especially in red field
priors) having better space than time estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Cal Low

variable [Device] [Drum]

/-- Passing paid errors through the local wave operator. -/
class Handler : Prop where
  pays_lWave [Scale] {n f : Hy Fld} {x k : Hy (V 4)} {r v a : Hy ℝ} :
    ValidN n → InCh x → Freq k r → Ev (b0 < r) → Std YY v →
    (∀ y : Hy (V 4), Mic 0 x y → Jet 2 0 v f y) → Std YY a →
    (∀ k' : Hy (V 4), ‖k' - k‖ ≲[sub] hh ^ (-b0) → Pays f x k' a) →
      Pays (lWave n f) x k (a - 2*r - 1)

variable [Servo] [Playback] [RedRead] [Low.Program] [Pulse]

structure Comparison [Scale] (c : Hy ℝ) (R B : Hy Fld) : Prop where
  regular : Ch 1 0 B
  overlap {x k : Hy (V 4)} {r : Hy ℝ} :
    InCh x → NearTime c (x 0) → Freq k r → Ev (b ≤ r ∧ r ≤ 1.1 * b) →
      Pays (B - Bsoft R) x k (r * S + 1.80 * A)
  residual {x k : Hy (V 4)} {r : Hy ℝ} :
    InCh x → NearTime c (x 0) → Freq k r → Ev (b ≤ r) → (Ev (r < 2*b) ∨ Freq (sp k) r) →
      Pays (lWave (softN R) B - R - launch (softN R)) x k (r * S + 1.80 * A)

class Replayed : Prop where
  replay [Scale] {R : Hy Fld} {c : Hy ℝ} :
    Force A R → Alive c → ∃ B : Hy Fld, Comparison c R B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

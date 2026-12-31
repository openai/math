module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroTwin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthPathShortSecond

-- internal

/-!
# Short boxes for host waves
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Clock

set_option autoImplicit false
public section
noncomputable section

open ShortWave
open Ep (K)

variable [Epoch] {R : Region} {c : Clock} {b : ℋ ShortWave.Box}

/-- Slack-adjustable short box. -/
@[expose] def Fits (c : Clock) (R : Region) (b : ℋ ShortWave.Box) : Prop :=
  Ev (b.dt ∈ Set.Ioc 0 (100*c.d) ∧
    b.r ∈ Set.Icc (0.01*√c.d) (10*√c.d) ∧
    R.safeAt (0.4*c.δ) (X.cons b.lo b.x))

theorem Good.powerBox (h : c.Good R) (hb : c.Fits R b) (k : Shape) :
    PowerBox K R.soft b (k.wave R.frozen R.host) := /-impl-/
  h.install hb k

open Filter Topology

/-- Uniqueness modulo negligible errors, for solutions supported with margin. -/
theorem Good.unique (h : c.Good R) (hb : c.Fits R b)
    {k : Shape} {C : ℋ (Coupler k)} {u : ℋ k.Field}
    (coupled : ∃ x, (View.of K b.zone).Cap x C.host)
    (smooth : ∀ p : ℋ (X 4), Ev (p ∈ b.slab) → UCAt ⊤ u p)
    (support : Ev (∀ p ∈ b.slab, 9*b.r/10 < dist (X.tail p) b.x → u p = 0))
    (initial : Ev (∀ p ∈ b.zone, p 0 = b.lo → u =ᶠ[𝓝 p] 0))
    (null : (View.of K b.zone).Null ((C.back R).act u)) :
    (View.of K b.slab).Null u := /-impl-/
  (h.powerBox hb k).unq (A := C.back R) coupled smooth support initial null

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Clock

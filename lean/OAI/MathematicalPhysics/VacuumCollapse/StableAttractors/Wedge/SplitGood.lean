module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Split
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame

/-!
# Good geometry and scales

Side conditions for many split estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Gauge-controlled drum geometry, standard rates, zone radius
equal to the tail parameter, good stripes. -/
structure GoodSlow (G : Gauge) (S : ℋ Slow) : Prop extends
    Tail.Tidy G S.toDrum, Striped G S where
  fixed : ∃ b : Cyl.Rates, Ev (S.b = b)
  radi : Ev (S.radi = S.tail)

/-- Moving to weaker cap/stripe bounds, same domain.
Use `GoodSlow.le` or check caps by hand. -/
structure SlowLE (G : Gauge) (S T : ℋ Slow) : Prop where
  drum : Ev (S.toDrum = T.toDrum)
  radi : Ev (S.radi = T.radi)
  R : G.Dom S.R T.R
  cap {x : ℋ (X 4)} (hx : Ev (x ∈ S.active ∩ S.punct)) (i : Fin 4) :
    G.Dom (S.cap x i) (T.cap x i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

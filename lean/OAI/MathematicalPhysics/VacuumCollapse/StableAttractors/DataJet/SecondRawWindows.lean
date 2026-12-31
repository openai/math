module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRawPlays
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Trace

/-!
# Periodic windows for raw recovery

Hypotheses on fixed-stage solutions, also used for the periodic surgery
argument. See `Raw.Upgrade`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet

set_option autoImplicit false
@[expose] public section
noncomputable section

open Aug Set
open Source (Config)
variable {c : Config}

/-- Shared safety and input bounds; already enough to estimate the cusp
as a joint function of its arguments (`Raw.Cusp`). -/
structure WindowData (K : Scale) (s : Stage) (p : ℋ (Play c)) : Prop where
  valid : s.Valid
  stage : Ev (p.toStage = s)
  feed : Ev (p.feed.Good c)
  rates : ∃ v, Cv p.rates v ∧ Source.Good c v ∧ |v.s - (c.r + 1/2 : ℝ)| < 1/10
  metric (x : ℋ (X 4)) : Ev (x ∈ s.D) →
    ∃ g, Cv (p.G x) g ∧ Temporal (ER.unpack g)
  slots (t : ℋ ℝ) : ∃ z : Source.Slots c, Cv (p.slots t) z ∧ z.pose.Valid
  inputs : ∃ (B : Set (X 3)) (r : ℋ ℝ), Box B ∧ K.Modt r ∧
    Ev (p.feed.Bound c B (forceReg c) r)

/-- Low-regularity solution with controlled windows of higher Sobolev data.

This sits *below* the level of `PolyBase` (though many of the corresponding
hypotheses match). In particular we must run the raw recovery analysis
without assuming a moderate high-order monitor: we use this analysis
to *provide* ambient high regularity and bounds.

The ray assumption is a uniform bound, not merely a polynomial bound.
We need ordinary safety also of quantities built from these jets as
inputs in the slot ODE. -/
structure PolyWindow (K : Scale) (s : Stage) (p : ℋ (Play c)) (n : ℕ) : Prop
    extends WindowData K s p where
  period : Ev p.Periodic
  settings : Ev p.Settings
  sol : Ev (p.Sol univ)
  ray (t : ℋ ℝ) (w : List (Fin 4)) : w.length ≤ c.W →
    ordinary.Dom (pds w p.g (p.ray t)) 1
  high (t : ℋ ℝ) :
    ∃ v : ℋ (State c),
      Ev (Snap.Agree (p.slice t) (p.snap t).ofReal v.decode ∧ (level c).Has n v) ∧
      K.Modt ((level c).norm n v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet

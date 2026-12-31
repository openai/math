module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPatchSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore

/-!
# Sliding printing spots

Rules on the envelopes in a solution at the printing interaction
and its outgoing legs. The inputs are specified at that interaction.
Use one rule for spatial and cap arguments, a second to propagate
translated plots in precisely those directions needed to solve the
emission problem.

Velocity hypotheses in physical units unless otherwise noted. Rates:

* `w` = inverse scale exponent for narrow spot tube.
* `x` = tail velocity threshold; moves need only be straight, and
  satisfy modulation-velocity constraints, through that precision.
* `y` = strict lower bound on velocity cost. The gap `x−y` may be
  large (even compared to r) if only one beam present; otherwise
  at most l.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

/-- For general inputs to the printing interaction, there or on legs:
every non-negligible harmonic needs a source; cap propagation. -/
structure PrintRuled (c : ℋ Cell) (f : ℋ LF) (u : ℋ Feed) : Prop where
  needs (tag : FieldTag) (x : ℋ (X 4)) (_ : (Cell.view c).has x)
      (p : ℋ Port) (n : ℋ ℤ)
      (_ : Ev (c.Has p))
      (_ : Ev (.harm p n ∈ carrier.charges))
      (_ : ¬ K.Negl (c.run f u tag (.harm p n) x)) :
    ∃ (Y : ℋ (X 3)) (m' : ℋ ℤ),
      K.Bd (-e/2) (H.val⁻¹ • Y - (c.tube p).labels x) ∧
      ¬ K.Negl (u (c.slot p) m' Y)

  cap (tag : FieldTag) (y : ℝ) (_ : e ≤ y ∧ y ≤ 0.051)
      (_ : LFGood y 1.001 f) (_ : Fed c.root.inputs y 30 u)
      (q : ℋ Far.Charge) (_ : Ev (q ∈ carrier.charges)) :
    (Cell.view c).Cap y (c.run f u tag q)

/-- Family of inputs presenting up to two beams, and zero to two
modulation constraints among those. For each constrained beam we
require a prescribed velocity component. Thus, e.g., displacing to
compensate a simultaneous rotation of all atoms on the beam.

In general the velocity constraint can be dropped away from the
narrow tube, even if the beam itself is present more broadly. -/
structure Slide (c : ℋ Cell) (s : ℋ Spot) (x y w : ℝ)
    (onBeam fast : Bool → Prop) (d : Bool → ℋ ℝ)
    (f : ℋ LF) (u : ℋ (ℝ → Feed)) : Prop where
  range : e ≤ y ∧ y ≤ x ∧ x ≤ 0.051 ∧ x ≤ 1.5 * y
  narrow : r/2 ≤ w ∧ w ≤ 2 * r
  two (_ : ∀ b, onBeam b) : x - y ≤ l
  fast_on (b : Bool) : fast b → onBeam b
  cost (b : Bool) (_ : fast b) : K.Fine y (d b)
  ok : Ev c.Ok
  place : Ev (c.vertex = .print s.loom.sender)
  ready : ∃ t, Spot.Ready t s
  lf : LFGood y 1.001 f
  fed (t : ℋ ℝ) (_ : K.Bd 0 t) : Fed c.root.inputs x 30 (u t)

  /-- Support in the wide dab. -/
  source (a : ℋ Addr) (_ : Ev (a ∈ c.root.inputs))
      (n : ℋ ℤ) (Y : ℋ (X 3))
      (t : ℋ ℝ) (_ : K.Bd 0 t)
      (_ : ¬ K.Negl (u t a n Y)) :
    ∃ b : Bool, onBeam b ∧ Ev (a = (s.loom.beam b).gate) ∧
      K.Bd (-r/2) (H.val⁻¹ • Y - spotY s b)

  /-- Test on straight paths (width coordinates for Y and v). -/
  motion (b : Bool) (_ : onBeam b) (n : ℋ ℤ) (Y v : ℋ (X 3))
      (_ : K.Fine (y - a) v)
      (_ : fast b → K.Bd (-w) (H.val⁻¹ • Y - spotY s b) →
        Ev (s.fastDir b ⬝ᵥ (H.val⁻¹ • v) = d b)) :
    K.Plot .arc (fun t => u t (s.loom.beam b).gate n (Y + t • v))

/-- Move along the cell, respecting the beams present here. -/
structure GlidePath (c : ℋ Cell) (s : ℋ Spot) (x y w : ℝ)
    (fast : Bool → Prop) (d : Bool → ℋ ℝ)
    (p v : ℋ (X 4)) (R : ℋ (ℝ → X 4)) : Prop where
  start : (Cell.view c).has p
  fine : K.Fine y v
  path : K.Plot .arc R
  error (t : ℋ ℝ) (_ : K.Bd 0 t) : K.Fine x (R t)
  respect (b : Bool) (_ : fast b)
      (_ : Ev (c.Has (s.loom.beam b).port)) (_ : InDab w c s b p) :
    K.Fine x ((s.fastDir b ⬝ᵥ (jac (c.tube (s.loom.beam b).port).labels p).mv v) - d b)

/-- Printing propagation, fixed and sliding. -/
class SlideKit : Prop where
  ruled (c : ℋ Cell) (_ : Ev c.Ok) (_ : Ev (∃ b, c.vertex = .print b))
      (f : ℋ LF) (_ : LFGood 0.051 1.001 f)
      (u : ℋ Feed) (_ : Fed c.root.inputs 0.051 30 u) :
    PrintRuled c f u

  moving {c : ℋ Cell} {s : ℋ Spot} {x y w : ℝ}
      {onBeam fast : Bool → Prop} {d : Bool → ℋ ℝ}
      {f : ℋ LF} {u : ℋ (ℝ → Feed)}
      (_ : Slide c s x y w onBeam fast d f u)
      {p v : ℋ (X 4)} {R : ℋ (ℝ → X 4)}
      (_ : GlidePath c s x y w fast d p v R)
      (tag : FieldTag) (q : ℋ Far.Charge) (_ : Ev (q ∈ carrier.charges)) :
    K.Plot .arc (fun t => c.run f (u t) tag q (p + t • v + R t))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

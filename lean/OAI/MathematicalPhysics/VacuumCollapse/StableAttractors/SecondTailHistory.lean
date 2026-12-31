module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.State
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Repair

/-!
# Inputs and regularity classes for the wedge upgrade

See [V] H3; for upgrade theorems see
`Clear` and `Upgrade`.
In `Nominal`, a play on the wedge satisfies the augmented
equations and low regularity bounds. We work with families near
a fixed limiting station in low norms. Use also constant families
to deduce qualitative smoothness for single plays; no passing to the
standard part of a constructed hyper-object is required.

The linearized input (`History`) uses an envelope and possibly
only covers a past interval (no endpoint). We even handle acceleration
forces with their own wedge tail of sufficiently high order (useful in
[V] K). These conditions on envelope and force are imposed separately
where needed.

`Clear`, `LinClear` are the upgraded regularity criteria for a
play or its linearization. Here as usual we test *ambient* regularity
at boundary points. Thus to obtain this we can work with a slightly
larger wedge (strictly larger off axis), or for the linearization
we can repair the extension off the domain (`extendRun`). The repair
is retarded: we don't have to specify the past interval in the function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Set Aug
open Source (Config)
variable {c : Config}

/-- Interior station restricted to the drum wedge. -/
def Station.deckPlay (s : Station c) (D : Drum) : Play c :=
  { s.orbit with D := D.wedge }

namespace Tail

def extendRun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : Play c) (x : Run c E) : Run c E :=
  (extend p.domain x.g, x.slots)

/-- State on a slice: Sobolev level bound by restriction. -/
def SnapBd (G : Gauge) (k : ℕ) (d : ℋ (Set (X 3))) (x : ℋ (Snap c ℂ)) (w : ℋ ℝ) : Prop :=
  ∃ v : ℋ (State c), Ev (Snap.Agree d x v.decode ∧ (level c).Has k v) ∧
    G.Dom ((level c).norm k v) w

/-- Solution hypotheses on the wedge. The reference station supplies
the sharp transport criterion in the limit. -/
structure Nominal (G : Gauge) (s : Station c) (D : ℋ Drum) (p : ℋ (Play c)) : Prop where
  exact : Ev (p.D = D.wedge ∧ D.b = s.v ∧ p.L = s.L ∧ p.rates = s.v ∧ p.par = s.orbit.par)
  tidy : Tidy G D
  guards : Ev (D.Guards p.aligned D.wedge)
  inward : ∃ δ : ℝ, 0 < δ ∧ Ev (D.InwardImage p.phi δ)
  solves : Ev (p.Solves ∧ p.Settings ∧ p.feed.Good c ∧ p.force = 0)
  slots (t : ℋ ℝ) (js : List Unit) (h : js.length ≤ c.W) :
    Cv (pds js p.slots t - pds js s.slots t) 0
  g (x : ℋ (X 4)) (hx : Ev (x ∈ p.domain)) (js : List (Fin 4)) (h : js.length ≤ c.W) :
    Cv (pds js p.g x - pds js s.orbit.g x) 0
  profile (y : ℋ (X 3)) : G.Sym ⊤ p.profile y 1 1
  contained : Contained G p.profile
  fits : Ev (FitsLow D p.profile)
  snap (t : ℋ ℝ) : SnapBd G (workHi c) (p.slice t) (p.snap t).ofReal 1
  periodic : Ev (Cyl.Periodic D.r p.L)

/-- Post-upgrade regularity of a play: `smooth` is all-orders control
of the composed metric (`p.G`); `tail` the same with higher order
of decay after subtracting the explicit cusp term. -/
structure Clear (G : Gauge) (b : Cyl.Rates) (D : ℋ Drum) (p : ℋ (Play c)) : Prop where
  slots (t : ℋ ℝ) : G.Sym ⊤ p.slots t 1 1
  smooth : WSmooth G D univ 1 (Source.m b) p.G
  tail : WSmooth G D univ 1 (order c) p.tail
  cusp : PureTail G D univ 1 (Source.m b) p.cusp

variable (G : Gauge)

/-- Low hypotheses on a linearized solution (`p.Lin`).
The acceleration hypothesis is separate. -/
structure History (D : ℋ Drum) (p : ℋ (Play c))
    (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ))
    (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) : Prop where
  past : Ev (Past I)
  lin : Ev (p.Lin I u x)
  speed : Ev (u.speed = 0)
  profile (t : ℋ ℝ) (ht : Ev (t ∈ I)) (y : ℋ (X 3)) :
    G.Sym ⊤ u.profile y 1 (w t)
  contained : Contained G u.profile
  valid : Ev (Source.Valid u.profile)
  fits : Ev (FitsLow D u.profile)
  slots (t : ℋ ℝ) (ht : Ev (t ∈ I)) : G.Sym c.W x.slots t 1 (w t)
  g (y : ℋ (X 4)) (hy : Ev (y ∈ p.lab I)) : G.Sym c.W x.g y 1 (w (y 0))
  snap (t : ℋ ℝ) (ht : Ev (t ∈ I)) :
    SnapBd G (workHi c) (p.slice t) (p.linSnap u x t).ofReal (w t)

/-- Post-upgrade regularity of a linearization. Includes costlier
control on the lab metric variation pulled into the aligned chart
(loses one power versus varying `p.G` itself). -/
structure LinClear (b : Cyl.Rates) (D : ℋ Drum) (p : ℋ (Play c))
    (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ))
    (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) : Prop where
  slots (t : ℋ ℝ) (ht : Ev (t ∈ I)) : G.Sym ⊤ x.slots t 1 (w t)
  smooth : WSmooth G D I w (Source.m b) (p.linG x)
  tail : WSmooth G D I w (order c) (p.linTail u x)
  cusp : PureTail G D I w (Source.m b) (p.linCusp u x)
  lab : WSmooth G D I w (Source.m b - 1) (x.g ∘ p.phi)

end Tail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

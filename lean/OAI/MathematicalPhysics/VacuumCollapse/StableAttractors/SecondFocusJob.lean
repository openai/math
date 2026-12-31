module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs

/-!
# A node configuration

Common to [V] I–N and Carve. This stores the *fixed* data (base,
packet configuration and order). Within that configuration the actual
packet data can vary with frequency (even concentrating further in time
and angle). Geometry in aligned coordinates of the base.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Wedge ER Veil Aug
open Source (Config)
variable {c : Config}

namespace Aug.Play

/-- Packed aligned metric. Uses `p`'s own slot chart; tensor pullback,
as opposed to `p.G` (composition only). -/
def pull (p : Play c) : TenF := pullTen p.phi p.g

/-- Pulled-back settings, with channels already frozen. -/
def ice (p : Play c) : Frozen := pullFrozen p.phi p.frozen

end Aug.Play

namespace Focus

/-- Frequency to minus a quarter. -/
def a (k : ℝ) : ℝ := k ^ (-(1/4 : ℝ))

/-- Standard data for a focused construction. No hypotheses included;
see e.g. `Ground`, `Venue.Sound`. -/
structure Job (c : Config) where
  root : Station c
  D : Drum
  /-- Compact set for profile support (primitive, comoving coordinates). -/
  box : Set (X 3)
  /-- Wave insertion order. 1: stabilization (or linear probe).
  At least 8: Carve. -/
  order : ℕ
  count : ℕ
  beam : Fin count → Beam
  /-- Fixed label width. Geometry extends to width `32*w`.
  Used e.g. for the phase region in `Image`. -/
  w : ℝ

namespace Job
variable (j : Job c)

/-- Interior augmented play on the wedge. Same as
`j.root.deckPlay j.D` of `Tail.History` (but with lighter imports). -/
def base : Play c where
  D := j.D.wedge
  L := j.root.L
  par := j.root.par .inner
  feed := (j.root.v, j.root.profile, 0)
  path := (j.root.g .inner, j.root.slots)

/-- Node index (mod period). -/
abbrev Id := Fin j.count

/-- Wedge off the source ray. -/
def arena : Set Pt := j.D.wedge ∩ j.D.punct

/-- Packet geometry uses precisely this matrix field. -/
abbrev G : Pt → Mat 4 := tensor j.base.pull

def tv (i : j.Id) : ℝ := (j.beam i).o 0

def vertex (i : j.Id) : Pt := (j.beam i).a.pos (j.tv i)

def echo (n : ℤ) (x : Pt) : Pt := x + X.cons (n * j.root.L) 0

/-- Swept tubes of label width `b`, at all nodes and echoes.
Not limited to the wedge. -/
def tubes (b : ℝ) : Set Pt :=
  {x | ∃ i n, j.echo (-n) x ∈ (j.beam i).tube j.G b}

/-- Corresponding vertex segments. -/
def vertices (b : ℝ) : Set Pt :=
  {x | ∃ i n t, j.echo (-n) x = (j.beam i).a.pos t ∧ |t - j.tv i| ≤ b}

abbrev lines := j.tubes 0
abbrev nodes := j.vertices 0

end Job

end Focus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

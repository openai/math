module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck

/-!
# Mounting a lineup

For a good station with ready parameters. One chooses any `Home`,
a forge with widths affording both the base profile and the box for
additional probes. A lineup whose limiting tail positions lie in the
interior of this box can then be mounted as a prepared venue with
these rays, small exit margin and canonical axes.
See `Lineup.mount`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology Focus Wedge Veil Kernel
variable {c : Source.Config} {N : ℕ}

/-- Forge with enough room for these profile positions. -/
structure Home (s : Station c) (F : Forge) (box : Set (X 3)) : Prop where
  engine : s.Engine F
  compact : IsCompact box
  packed : ∀ x ∈ box ∪ tsupport s.profile, Packed (F.drum F.upper 0) x

/-- The beam data to continue a lineup into a job and venue. -/
structure Cast (N : ℕ) where
  beam : Fin N → Beam
  heart : Fin N → Heart
  sail : Fin N → Sail

namespace Cast
variable (a : Cast N) (s : Station c) (D : Drum) (box : Set (X 3)) (w : ℝ) (order : ℕ)

/-- Final job from beam data. -/
def job : Job c :=
  { root := s
    D := D
    box := box
    order := order
    count := N
    beam := a.beam
    w := w }

def venue (T : ℝ) : (a.job s D box w order).Venue :=
  { T := T
    heart := a.heart
    sail := a.sail }

end Cast

/-- Extra information about a venue built in this way. `η` controls
the terminal excess time over nominal horizon crossing. -/
structure Cast.Mounted (a : Cast N) (s : Station c) (p : Fin N → Port) (η : ℝ) : Prop where
  nominal : ∀ i, Port.onAxis (a.beam i).a (a.beam i).o = p i
  axis : ∀ i, (a.beam i).a = Axis.atPoint s.glass (p i).1
  hi : ∀ i, (a.beam i).hi < s.reach (p i) + η

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

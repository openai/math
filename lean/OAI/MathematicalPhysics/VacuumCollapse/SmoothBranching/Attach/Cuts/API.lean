module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Join
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Bay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI

/-!
# Cuts and labels

At the stage where both exterior caps are attached to the cylinder
seams, we still have to choose the cuts: the disk supporting launch
data (with outer leg), and the fold. This file records the geometry of
that choice. See Za,Ak; we use the variant where the leg follows
a temporal-radius level of the cylinder out to merger with the
future seam.

## Guide to the cut choice

The task here is like the second paragraph of Ak4 (and Lc1.4).
`Attach.Join` gives us a door, with the outer seams, on a final
vessel (metric still in cylinder coordinates; so already in inner
units). Each seam has quiet attachment information at the
corresponding end of time. Now we need inner cuts. Prepare an
inner I disk through the launch patch and an inner E annulus reaching
the vessel boundary, and continue via a common leg, into the seams.
There are two important *intervening slabs*: from disk back to
the minus seam, and fold forward to the plus seam. These are
our two layers. They'll be available, e.g., when prepending
spacetime to the quiet caps.

This is reference geometry: it's not where we have to launch an
actual solution or propagate a horizon. For example, the null sheet
we take through a layer in this section (closed case) is read off
the vessel that we're given — part of why we can now proceed
both locally and geometrically.

**Corner.** Follow Za5.1, corner at zero. The inner disk is τ = 0
through its core; toward the exterior *both* cuts take this route
on the common leg. The fold also has the E annulus t = 0, and a
little piece between: the rounding of the corner in the first
quadrant where a smooth min of τ and t vanishes.

**Turn.** A variant that works particularly simply with our
coordinates and outer seams. With r denoting the radial clock
(equaling τ+t in the overlap), turn onto r = 6.3 instead of
turning twice to head out on a negative r level. Indeed as
we (schematically) continue on this r level we'll meet the
*plus* seam plateau where it's t = T. We turn onto the
plateau and follow the seam, hence meet the minus seam too
when the seams merge.

The numbers differ a bit from the paper. For example the station
patch we match extends to launch radius .1323, within clock 6,
leaving room even for rounding the turn at 6.3. And staying at
or below clock 6.3 keeps us inside E-coordinate radius .134,
strictly before any aperture zero. This matters throughout
the disk and along the common leg. Of course the annular part of
the fold goes out to larger clocks.

`Cuts.Disk` carries out the cut construction and marking. Graphs
are global over spatial y in the physical Cartesian chart.
In the overlap it helps to use Y = log (8|y|) even for the
planar geometry, in place of t−τ from Lc1.4. Since
Y = .01 t − .99 τ, the three lines for the common leg
are parametrized by Y, and rounding through both turns can be
written as a smooth min of their times t. Then t minus the
rounded time is a natural test for spacelikeness:
`legTest`, a smooth max of three expressions in τ and t,
all temporal there. This keeps the positive conormal combination
argument.

**Layers.** In `Cuts.Assembly` we realize each layer and check
its geometry. In fact we can work with a *single* metric and
with relatively simple slab shapes in seam coordinates (vertical
shift and orientation change as appropriate from physical
coordinates). For the disk layer we have the entire slab, for
the fold layer the part on the retained side. The geometry of
the cuts puts the layers within vacuum coverage, a check
facilitated by the vertical behavior results of `Cuts.Disk`.
We need information through mergers too (cf. Za5.2), not
just in slab interiors. Indeed our interface with the host
geometry keeps track of the closed layers and vacuum germs.

For the aperture (retained-side condition) we use a gap
function. In the closed case it expresses which side of the
null sheet we're on. In the crease case we can retain
everything out to a radius stop. Then there's further work
relevant to finding the horizon later: we provide the geometric
information of `Beacon.Sound`. For example the part of the layer
with *strictly* negative seam time is contained in the E slab with
times in [0,T] and radii between the rim and the stop; within
that slab we're in the layer iff we're not under its floor.
Behind this is the fact that by our cut choice we can stay at
nonnegative clock on the fold up to merger (even though not
out along the merged seam).

**Data.** We need all this with compatible markings, disk
launch agreement, station fold agreement and a common static
end (cf. Ak2). This includes computing in several charts;
see the use of `Sheet` and `Sheet.imprint` to organize it.
See `Cuts.Assembly` for details and for proof of `Cuts.API`
(modulo familiar geometry APIs: surface, curvature and
second fundamental form). Further steps like quiet
past inheritance and future deck assembly aren't themselves
part of `Cuts`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter World Host Portal
open scoped Topology ContDiff

/-- At each end, a chamber layer through to the cap at that end.
`pastB` describes the launch disk, `futureB` the fold.
Each has an embedding at constant cap-chart spatial coordinate
(i.e., a graph). We also mark it, with different coordinates
`z`. Here `pastX` and `futureX` go from the marking
to the cap spatial coordinate.

As for doors, Cauchy data use outward orientation. -/
class Form where
  pastB : V 3 → ℝ
  futureB : V 3 → ℝ
  pastX : V 3 ≃ₜ V 3
  futureX : V 3 ≃ₜ V 3
  pastData : Data
  futureData : Data

variable [Ship] [Portal]

def past [Form] : Layer where
  D := P.D
  b := Form.pastB
  χ := fun _ => 1
  g := P.minusMetric (Cyl.met Ship.v.g)

def down (p : V 4) : V 4 := Cyl.toE (P.plusChart p)

def future [Form] : Layer where
  D := P.D
  b := Form.futureB
  χ p := if sp p = 0 then -1 else -Ship.v.H.gap (down p)
  g := P.plusMetric (Cyl.met Ship.v.g)

abbrev cutOrder [Target] := Target.r + 25000

@[instance_reducible] def restMass : RestMass := ⟨d.m⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Cuts.restMass

def bay : Beacon.Bay where
  ge := Cyl.ge Ship.v.g
  T := P.T
  H := r
  e := down
  i := P.plusInv ∘ Cyl.ofE

/-- Outcomes of the cuts, on both branches. -/
class FormOK [Target] [Setup] [Form] [LaunchBase] [BaseStation] : Prop where
  pastX : Marking Form.pastX
  futureX : Marking Form.futureX
  past_id (z) : d.R ≤ rad z → ∀ᶠ w in 𝓝 z, Form.pastX w = w
  future_id (z) : d.R ≤ rad z → ∀ᶠ w in 𝓝 z, Form.futureX w = w
  past_end : Form.pastData.StaticEnd d.m d.R
  future_end : Form.futureData.StaticEnd d.m d.R
  launch_end : LaunchBase.ref.StaticEnd d.m d.R
  launch : Form.pastData.pullback Form.pastX = LaunchBase.ref.flipK
  fold : Form.futureData.pullback Form.futureX = foldRef
  past_fine : past.Fine cutOrder d.R d.minus Form.pastData
  future_fine : future.Fine cutOrder d.R d.plus Form.futureData
  past_meets : past.Meets cm Km
  future_meets : future.Meets cp Kp
  sign (z) : Sign (future.χ (future.base (Form.futureX z)))
    (lip (fun θ => Ship.v.H.r (0, θ)) z)
  transverse (z) : future.χ (future.base (Form.futureX z)) = 0 →
    0 < fderiv ℝ (future.χ ∘ future.base ∘ Form.futureX) z z
  horizon [RoundCase] : future.Horizon cutOrder α
  sound [CreaseCase] : bay.Sound cutOrder future Form.futureX α a

theorem restTail [Target] [Setup] [Form] [LaunchBase] [BaseStation] [PortalOK] [FormOK] :
    @RestTail _ restMass := by
  let := restMass
  exact ⟨PortalOK.common.mass, d.R, FormOK.launch_end⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Cuts.restTail

class API : Prop where
  cuts [Target] [Setup] [BaseStation] [ECore] [Ship] [Portal]
      [Seated] [ShipOK] [PortalOK] :
    ∃ (_ : Form) (_ : LaunchBase), FormOK ∧ Launch.Matches

section
variable [API] [Target] [Setup] [BaseStation] [ECore] [Seated] [ShipOK] [PortalOK]

@[instance_reducible]
def chosenForm : Form := API.cuts.choose
@[instance_reducible]
def launchBase : LaunchBase := API.cuts.choose_spec.choose

theorem chosenFormOK :
    letI := chosenForm
    letI := launchBase
    FormOK :=
  API.cuts.choose_spec.choose_spec.1

theorem launchMatches :
    letI := launchBase
    Launch.Matches :=
  API.cuts.choose_spec.choose_spec.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Attach.Cuts.chosenForm SmoothBranching.Attach.Cuts.launchBase
  SmoothBranching.Attach.Cuts.chosenFormOK SmoothBranching.Attach.Cuts.launchMatches

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Leaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Bat

/-!
# Starting position for axial acquisition

ADS dann. When the anneal starts, we have brought a record in zone G up to
high accuracy in the year join. A *reserve* of E waves is already present;
an age can suspend some TT optics, but the seeds still encode them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Engine Place Campaign

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]

abbrev volume (i : G.Issue) := Book.openSet i.y i.h

/-- Room for the arm's wiring and G ineffectives. -/
def casework (b : Book) : Set K4 :=
  {X | Fuzzy (-(2 * b.dial.Hdiam)) (b.ann.level X) ∧
    Fuzzy (b.ann.level X) (9 * b.dial.W) ∧ b.dial.Admit b.ann 800 X}

/-- Starting record. `k` is a *fuel*: the corresponding page is `plate o k`. -/
structure Arm {i : G.Issue} (bat : Bat i) (z : Slip)
    (o : Office (volume i)) (s : Air → MP (Knobs (volume i))) (k : Page (volume i)) : Prop where
  paid : (o.house (Age.idle.showing o.toJar) (.active 1.2)).Paid
    (o.rig.furnace .full) .full k
  moving : OnBeat (volume i) k
  real : Whole (volume i) k
  price : Price (i.y.f * i.y.page.v 233.74) (k - (bat.g, s))
  support : Within (casework (volume i)) (k - (bat.g, s))
  tune (a) : (o.rig.dock.buzz .wall).play (k.2 a - s a) = k.2 a - s a
  vac (a) {z'} : z'.2 ∈ zone (volume i) →
    Price (9.67 * z.year.P 2) ((out o .full (plate o k)).F a z')
  aim (a) {p} : p ∈ i.ann.pocketBand → i.ann.pocketChart p ∈ zone (volume i) →
    ∀ j, Price (9.67 * z.year.P 2) (axis o .full (plate o k) a p j - bat.j a p j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

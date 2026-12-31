module

public import OAI.Geometry.PlaneColoring.Cover.FourfoldDust
public import OAI.Geometry.PlaneColoring.Cover.InterfaceLeaves
public import OAI.Geometry.PlaneColoring.Cover.LiveGraphConnectivity

/-!
# Local geometry of the cover

A subset S of the palette at x is live if the palette of every unit-distance
neighbor of x contains a color outside S. For a good cover, the size of the
palette constrains which subsets can be live.

* `LocalPalettes` and `Cover.BlockerProperties` define the palettes at a point
  and establish their basic properties.
* `BeamFilter` describes how points approach along sectors.
  `Cover.StraddleRule` uses unit-distance exclusions to characterize live pairs.
* Suppose a unit-distance neighbor of x has palette contained in {a, b}.
  `Cover.PalettePairSeparation` gives a neighborhood of x and an open set of
  directions in which no line meets regions a and b at distinct points there.
* `Cover.OpenPatchRecoloring` and `Cover.StrokeRule` give a constraint on
  any open arc of a unit circle with constant palette of size at least two.
  For each point on the arc, each color in its palette also belongs to the
  palette of some unit-distance neighbor.
* `Cover.CleanArc` shows that every palette of size at most three is live.
  `Cover.FourfoldDust` shows that every palette of size at least five has a blocker.
* `Cover.LiveInterfaceGraph` proves that live pairs connect the palette.
* `Cover.InterfaceSeparations` and `Cover.InterfaceLeaves` analyze cuts and
  vertex degrees in the interface graph. `Cover.LiveGraphConnectivity` shows
  that this connectivity persists after deleting any one color.

`Reflection` gives the reflection and permutation lemmas.
-/

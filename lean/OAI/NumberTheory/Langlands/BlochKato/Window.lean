module

public import OAI.NumberTheory.Langlands.BlochKato.Cart
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.RoomAction

/-!
# The sector inputs for site and eye arguments

In the ordinary spaces (axis-length sites or gauge sites), the
external cone specializes isometrically. So does any sector
spanned by two scores on disjoint supports, not necessarily
external. We record these facts about ordinary windows, in the
form of exact distances between generating solar points. Also
included is the same statement for aperture views. For the
exceptional rooms, we only require the first assertion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN

namespace Section.Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]

/-- Symmetry properties used in ordinary and exceptional scope arguments. -/
structure Tracks (R : Scope L W) (G : Type) [SMul G W] [SMul G R.Room]
    [SMul G (Score2 L)] : Prop where
  pt (g : G) (u) : R.pt (g • u) = g • R.pt u
  sun (g : G) (x) : R.sun (g • x) = g • R.sun x
  J (g : G) (x p) : R.J (g • x) (g • p) = R.J x p
  dist_view (g : G) (w x y) :
    dist (R.view w (g • x)) (R.view w (g • y)) = dist (R.view w x) (R.view w y)

end Section.Scope

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Cart

variable {W : Type} [Lattice W] [MulAction Sym W] [MulAction Circuit W]

/-- Properties shared between the exceptional and ordinary scopes. -/
structure Beam (C : Cart F) (R : Scope F.Generic W) : Prop where
  valid : R.Valid
  ren : R.Tracks Sym
  gate : R.Tracks Circuit
  sun_ext : Isometry (R.sun ∘ C.hom.mapScore2)
  view_ext (w) : Isometry (R.view w ∘ C.hom.mapScore2)

/-- Properties of ordinary scopes. -/
structure Window (C : Cart F) (R : Scope F.Generic W) : Prop extends C.Beam R where
  sun_apart {x y} (h : Apart x y) : dist (R.sun x) (R.sun y) = dist x y
  view_apart (w) {x y} (h : Apart x y) : dist (R.view w x) (R.view w y) = dist x y

/-- Ordinary windows on either axis. -/
class WindowAPI : Prop where
  window {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      {B : Surface G} {F : Fam B.D} [Scene F] [Gates F] {C : Cart F} (h : C.Valid)
      {i d} (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) :
    C.Window (F.axisScope d F.free i)

theorem Valid.window [WindowAPI] {C : Cart F} (h : C.Valid)
    {i d} (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) : C.Window (F.axisScope d F.free i) :=
  WindowAPI.window h hd hm

end Cart

end OAI.NumberTheory.Langlands.BlochKato

import OAI.Geometry.ExoticSphere.Disk.BarrelBoundary
import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.FramedCurve.Orientation
import OAI.Geometry.Skein.FramedCurve.ProductHeight

/-!
We formulate the crossing and twist contributions to writhe and describe a local strand exchange.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

open Manifold.TangentOrientation Skein.FramedCurve Skein.SeparatingCut.Phases

variable {M : OpenManifold 3} {o : Orientation.Field M}

/-- Positive tangent via an oriented axis. -/
def Rises (o : Orientation.Field M) (w : Frame M) (x : M.X) (v : ModelSpace M) : Prop :=
  PositiveNormalForm Manifold.Orientation.realOrientation 0 (o.field x)
    (ContinuousLinearMap.toSpanSingleton ℝ v) (w x)

def TransverseBoundary (w : BarrelFrame) : Prop :=
  ∀ x : Solid, x ∈ rim → x ∈ TangleCategory.support w →
    ‖normalCoords x‖ < 1 ∧
    ∀ᶠ y in 𝓝 x, y ∈ TangleCategory.support w ↔ (y.1.2 = x.1.2 ∧ y.2 = x.2)

def Below (w : BarrelFrame) (x y : Solid) : Prop :=
  x ∈ barrel ∧ x ∈ TangleCategory.support w ∧ y ∈ barrel ∧ y ∈ TangleCategory.support w ∧
    x.1 = y.1 ∧ x.2 < y.2

/-- x below y, unique wire point above x. -/
def CrossingSign (w : BarrelFrame) (g : Solid → ℤ) (x : Solid) (n : ℤ) : Prop :=
  ∃ y, Below w x y ∧ (∀ z, Below w x z → z = y) ∧
    x ∈ bore ∧ y ∈ bore ∧ ∃ v, Rises spaceOrientation w x v ∧
      let d := wedge (w y v) (w y Diagram.vertical)
      d ≠ 0 ∧ n = if 0 < d then g x * g y else -(g x * g y)

def CrossingWritheCount (w : BarrelFrame) (g : Solid → ℤ) (n : ℤ) : Prop :=
  TransverseBoundary w ∧ PositiveVertical w ∧
    ∃ (s : Finset Solid) (d : Solid → ℤ),
      (∀ x y, Below w x y → x ∈ s) ∧
      (∀ x ∈ s, CrossingSign w g x (d x)) ∧
      n = ∑ x ∈ s, d x

abbrev spine (x : ℝ) : Solid := ((x, 0), 0)

def TwistWritheCount (w : BarrelFrame) (g : Solid → ℤ) (n : ℤ) : Prop :=
  TransverseBoundary w ∧
  (∀ x ∈ barrel, x ∈ TangleCategory.support w ↔ x = spine (axisCoord x)) ∧
  ∃ (k : ℤ) (b : ℝ → ℝ), ContinuousOn b (Icc (-1) 1) ∧
    b (-1) = 0 ∧ b 1 = -(k : ℝ) ∧
    (∀ x ∈ Icc (-1) 1, Rises spaceOrientation w (spine x) (spine 1) ∧
      unitDirection (w (spine x) Diagram.vertical) = spin (b x)) ∧
    n = k * (g (spine 0))^2

abbrev combinedFrame (m : ColoredLink M) := m.blue + m.red

open Classical in
def weight (m : ColoredLink M) (x : M.X) : ℤ :=
  if x ∈ TangleCategory.support m.red then 2 else 1

def WritheCount (c : Chart o) (m : ColoredLink M) (n : ℤ) : Prop :=
  let w := c.read (combinedFrame m)
  CrossingWritheCount w (weight m ∘ c.f) n ∨ TwistWritheCount w (weight m ∘ c.f) n

abbrev Outside (s : Set M.X) (m n : ColoredLink M) : Prop :=
  m.blue =ᶠ[𝓝ˢ sᶜ] n.blue ∧ m.red =ᶠ[𝓝ˢ sᶜ] n.red

abbrev coilBore : Set SolidTorusChart.X := {x | ‖x.2‖ < 1}

abbrev coilPlane (r : ℝ) : Skein.Euclidean 2 := zip2 (0, r)

structure StrandExchange (o : Orientation.Field M) (f : SolidTorusChart.X → M.X)
    (r t : ℝ) (m n s : ColoredLink M) : Prop where
  pos (x) : x ∈ coilBore → Manifold.Orientation.PreservesOrientationAt solidTorusWindingNumber o f x
  inj : InjOn f coilBore
  short_r : |r| < 1
  short_t : |t| < 1
  ne : r ≠ t
  red_eq_zero : Disjoint s.s (f '' coilBore)
  negative : ParallelFraming f (coilPlane r) false m.blue
  positive : ParallelFraming f (coilPlane t) true m.red
  aligned : ParallelFraming f (coilPlane r) true n.blue
  off : n.red = 0

structure WritheLaws where
  writhe (X : Manifold.Collars.OrientedManifold 3) : ColoredLink X.toOpenManifold → ℤ
  writhe_empty (X : Manifold.Collars.OrientedManifold 3) : writhe X (ColoredLink.empty _) = 0
  writhe_move (X : Manifold.Collars.OrientedManifold 3) {m n} : ColoredLink.Isotopic m n → writhe X m = writhe X n
  writhe_place {X Y : Manifold.Collars.OrientedManifold 3} (f : Manifold.Collars.OrientedEmbedding X Y) {m : ColoredLink X.toOpenManifold} :
    m.charge = 0 → writhe Y (m.place f) = writhe X m
  writhe_pack {J : Type} [Fintype J] {X : J → Manifold.Collars.OrientedManifold 3} {Y : Manifold.Collars.OrientedManifold 3}
    (f : ∀ j, Manifold.Collars.OrientedEmbedding (X j) Y) (d)
    (m : ∀ j, ColoredLink (X j).toOpenManifold) :
    (∀ j, (m j).charge = 0) →
    writhe Y (ColoredLink.pack f d m) = ∑ j, writhe (X j) (m j)
  /-- Vertical lift criterion including level links. -/
  writhe_graph (P : Manifold.Collars.OrientedManifold 2) (m : ColoredLink (P.cylinder.inside.toOpenManifold)) :
    m.charge = 0 → InjOn Prod.fst m.s →
    (∀ x ∈ m.s, (m.blue + m.red) x (0, (1 : ℝ)) 0 ≠ 0) →
    writhe P.cylinder.inside m = 0
  writhe_writheCount {X : Manifold.Collars.OrientedManifold 3} {m n : ColoredLink X.toOpenManifold}
    (c : Chart X.orientation) {a b} :
    Outside c.slot m n →
    WritheCount c m a → WritheCount c n b → m.charge = 0 →
    writhe X m - a = writhe X n - b
  writhe_strandExchange {X : Manifold.Collars.OrientedManifold 3} {f r t} {m n s : ColoredLink X.toOpenManifold} {d e} :
    StrandExchange X.orientation f r t m n s →
    (m.union s d).charge = 0 →
    writhe X (m.union s d) = writhe X (n.union s e)

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

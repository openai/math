module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutSetup
public import OAI.MathematicalPhysics.NewtonianGravity.One.Train.SpeedDefs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Profile

/-!
# Speed and ray profiles (Paper I §§ZB, M)

Interface from scalar layout data to matching. The profile has two stages:

* collinear: use the first row only. Speed comparison uses the periodic
  comparison table on the same row.
* full, given a frame: use the actual layout, varying the pose on this
  frame. Express rays also in the tilted axes of each half to realize
  small errors (the rows would be exactly proportional if one dropped the
  tails in the layout decomposition; this gives the axis choice).

Thus we prepare all the requests which local matching sends to the isolated
systems.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Match
open Three (Dim Knobs hierarchy)

namespace Speed

variable {r : ℕ} (D : Dim) (t : Train D.Body D.Ext) (B : Blueprint D.p r)

/-- Read the requests at one terminal in the layout. -/
def wish (m : Mass D.Body) (i : Option D.Ext) (x : Y D.Ext D.d × V D.d) : Wish :=
  (t.speed m i x.1 0 x.2, (t.units m i x.1 0).action, t.circ m i x.1 0 x.2)

/-- A collinear profile with a suggested bound. -/
def collinear (m : Mass D.Body) (b : ℝ) : Col r D.p where
  site := B.site
  wish τ e s := wish D t m (B.site (e.enc s))
    (Blueprint.assemble _ (B.R (t.sep m) τ e s) 0 0)
  speed d a j s := (wish D t m (B.site (Edge.enc ⟨d, j⟩ s))
    (Blueprint.assemble _ (B.periodic d a j s) 0 0)).speed
  slope := B.slope (t.sep m)
  frame := B.frame
  B := b
  rate := B.rate

def tilt (d : ℕ) (h f g : ℝ) : V d :=
  axis d 0 + (h * f) • axis d 1 + (h ^ 2 * g) • axis d 2

/-- Profile on a frame. -/
def full (y v : Row D.p) : Profile r D := fun w => {
  h := B.h w.c
  wish x e s :=
    let m := t.sep x.1
    let L := B.play D.d m w y v x.2
    wish D t x.1 (B.site (e.enc s)) (L.y (e.enc s), L.vel m (w.step e) e s)
  ray x e s :=
    let m := t.sep x.1
    let L := B.play D.d m w y v x.2
    Train.ray (B.site (e.enc s)) (s.time 1) (L.vel m (w.step e) e s)
  half x b :=
    let f := B.main b (y + x.2 • v)
    let g := B.main b (B.z y v x.2)
    shortestRot (unitDir (tilt D.d (B.h w.c) f g)) (axis D.d 0)
}

end Speed

namespace Problem
variable (P : Problem) (k : Knobs)

def col : Col P.r P.D.p :=
  let test := Speed.collinear P.D P.t (P.blueprint k) P.m
  test (select (fun b => (test b).Valid (P.theme k)))

def profile : Row P.D.p → Row P.D.p → Profile P.r P.D :=
  Speed.full P.D P.t (P.blueprint k)

structure ProfilesAt : Prop where
  col : (P.col k).Valid (P.theme k)
  profile : ∀ {y v}, (P.blueprint k).frame y v →
    (P.profile k y v).Valid (P.theme k) (P.col k) y v P.m k.A

/-- Input for matching. -/
def Profiles : Prop := ∀ᶠ k in hierarchy, P.ProfilesAt k

end Problem

end OAI.MathematicalPhysics.NewtonianGravity.One

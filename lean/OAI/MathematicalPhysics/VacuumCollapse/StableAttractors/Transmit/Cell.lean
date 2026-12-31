module

public import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Stencil
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitSweep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.District
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The ideal cell and its parameters

We build the wire from cells. In the ideal problem each cell can
be tuned independently, because the target information is passed
through fixed marks at the ends (not just events, but with poses and
frames). In the actual problem we still tune with these cell marks,
but jointly, to get very high accuracy over the whole wire.

Parameter spaces are finite-dimensional, built from products and functions.
Lengths (leg counts) n are indices; we work at fixed n (even through
a limit) and fixed jet order J.

Guide to the data:

* `Cast`: one leg without kicks; it takes some work even to find
  good parameters at this level, for the frame problem.
* `Block`: such data for n legs with common cuts and specified end
  poses. Already has readings (pose gaps and angles).
* `Cell`: adds kicks, and a target matrix A for the aperture.
  The full readout (`Cell.read`) includes testing the response jet.
* Regrouping matters. `Block` is `Mold × Setting`: fixed data
  (including *all* times) and variable data (motions and angles
  for generating legs). This partition extends in `Cell`:

      Cell = Brief × Controls
      Brief = Mold × target matrix
      Controls = Setting × Kicks

  `Task` is a part of the brief: just the end data and target matrix.
  The controls will actually give control: we'll need derivative onto
  readouts. Hence `Cell.Good` for nondegeneracy, `Cell.Ideal` for also
  hitting the target and having strict times.

`Screen` and `Casting` develop this framework; `Play` turns to the physical
design problem of actually achieving the target.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Cache SpaceMemo
open Filter Topology

/-! ## Lorentz frame algebra -/

def rot (t : ℝ) : Mat 2 :=
  ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]

def boost (r : ℝ) : Mat 4 :=
  ![![r, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, r⁻¹]]

def coneZoom (r : X 2) : Mat 4 :=
  (boost (Real.exp (r 0))).mm (spin (rot (r 1)))

/-- Equality of null frames up to tilt: first vector agrees and screen
agrees as a class modulo that vector. -/
def Tilted (A B : Mat 4) : Prop := ∃ a, B = A.mm (tilt a)

/-- Effect of tilting first, choosing that pole, using it for a turn,
then undoing the tilt in the new frame. -/
def bend (a b : X 2) : Mat 4 :=
  ((tilt a).mm (Leg.rotation b)).mm (tilt (-a))

namespace Bruhat

/-! Bruhat view: read off bend parameters from a suitable Lorentz matrix,
reconstructing it up to tilt (two parameters of turn, two of tilt
choice, two of tilt ambiguity). Uses the Schur complement of row
3, column 0 entry in a 3×3 submatrix; the seed selects a branch for
the direction of reflection. -/

variable (H : Mat 4)

def d : ℝ := H 3 0

def u : X 2 := ![H 1 0, H 2 0]

def mid : Mat 2 := ![![H 1 1, H 1 2], ![H 2 1, H 2 2]]

def foot : X 2 := ![H 3 1, H 3 2]

/-- In the big cell (proper Lorentz), a reflection. -/
def schur : Mat 2 :=
  fun i j => mid H i j - u H i * foot H j / d H

variable (seed : X 2)

def axis : X 2 := seed - (schur H).mv seed

structure Big : Prop where
  neg : d H < 0
  ne : axis H seed ≠ 0

def b : X 2 :=
  (Real.sqrt (-2 * d H) / len (axis H seed)) • axis H seed

def a : X 2 := (d H)⁻¹ • (u H - b H seed)

end Bruhat

/-! ## Marked sections

A bookmark chooses frame as function of pose, including seed coordinates
for when we want an exact boost/spin action. It works via a smooth projection
in a neighborhood of null frames.
-/

abbrev InputFrame := Mat 4 × X 4 × Mat 4

/-- Local correctness condition on a choice of projection map. -/
def RetractNear (P : InputFrame → Mat 4) (p : InputFrame) : Prop :=
  ∀ᶠ q in 𝓝 p, CAt ⊤ P q ∧
    (q.1.Symm → q.1.bil q.2.1 q.2.1 = 0 →
      NullFrame q.1 (P q) ∧ (P q).tp 0 = q.2.1)

def project : InputFrame → Mat 4 :=
  Classical.epsilon fun P => ∀ g F, NullFrame g F →
    P (g, F.tp 0, F) = F ∧ RetractNear P (g, F.tp 0, F)

/-- Time and bookmark (approximate frame, seed for zooms). -/
abbrev Cut := ℝ × Mat 4 × X 2

def Cut.time (c : Cut) : ℝ := c.1

/-- Cut equipped with a pose, hence also a frame by way of the bookmark. -/
abbrev Endpt := Cut × Pose

namespace Cache
memo_space Cut
memo_space Endpt
end Cache

namespace Endpt

variable (e : Endpt)

def cut : Cut := e.1
def z : Pose := e.2
def time : ℝ := e.cut.time
def seed : X 2 := e.cut.2.2

def event : X 4 := Ray.event e.time e.z

variable (G : Met)

/-- Physical momentum tangent in cylinder units here. -/
def k : X 4 := Ray.velocity G 0 e.time e.z

def raw : InputFrame :=
  (G e.event, (Real.exp (e.seed 0))⁻¹ • e.k G, e.cut.2.1)

/-- Physical/cylinder convention: this is a frame in *local units*,
i.e., for the cylinder. -/
def frame : Mat 4 := (project (e.raw G)).mm (coneZoom e.seed)

structure Good : Prop where
  ne : e.z.2 ≠ 0
  near : RetractNear project (e.raw G)
  det : 0 < (e.frame G).det

/-- Label data for apertures at the marked end (linear change; vertical
correction). -/
def label : Mat 3 × Mat 3 :=
  (Ray.jbase (e.frame G), Ray.Γdot G 0 e.time e.z)

/-- To start an aperture trajectory: label input → pose displacement. -/
def enter : Op := fromJac G e.time e.z (e.frame G)

/-- At the other end: pose displacement → label output. -/
def exit : Op := toJac G e.time e.z (e.frame G)

end Endpt

/-- Column weight under conformal scaling. -/
def weight (r : ℝ) : Mat 4 :=
  ![![r^2, 0, 0, 0],
    ![0, r, 0, 0],
    ![0, 0, r, 0],
    ![0, 0, 0, 1]]

/-- Physical parallel frame along a flight, kept in cylinder units. -/
def carry (G : Met) (s t : ℝ) (z : Pose) (F : Mat 4) : Mat 4 :=
  ((Ray.transport (physical G 0) 0 s t z).mm F).mm (weight (Real.exp (s-t)))

/-! ## Casting a leg

Fix two cuts and a bend slot (time, branch seed). The moving parameters
are input pose, outgoing momentum at the bend, angle, and kicks.
-/

abbrev Spot := ℝ × X 2
abbrev Move := Pose × X 3

/-- Geometric map of the leg (before frames are generated). -/
def path (G : Met) (s t u : ℝ) (z : Pose) (q : X 3) : Pose :=
  Ray.flow G 0 t u ((Ray.flow G 0 s t z).1, q)

/-- Casting data without kicks. -/
abbrev Cast := (Cut × Cut × Spot) × Move × ℝ

namespace Cache
memo_space Move
memo_space Cast
end Cache

namespace Cast

variable (c : Cast)

def left : Cut := c.1.1
def right : Cut := c.1.2.1
def spot : Spot := c.1.2.2
def z : Pose := c.2.1.1
def q : X 3 := c.2.1.2
def angle : ℝ := c.2.2
def begin : Endpt := (c.left, c.z)

variable (G : Met)

def finish : Endpt :=
  (c.right, path G c.left.time c.spot.1 c.right.time c.z c.q)

/- The idea is to carry the frames up to the bend with physical
parallel transport. On the outgoing side we include a spin by
the angle control. At the bend solve for a pole to make the
frames match modulo tilt. Thus the angle will measure the screen
rotation through the leg between the marked frames. -/

def incoming : Mat 4 :=
  carry G c.left.time c.spot.1 c.z (c.begin.frame G)

def outgoing : Mat 4 :=
  carry G c.right.time c.spot.1 (c.finish G).z
    (((c.finish G).frame G).mm (spin (rot c.angle)))

def relative : Mat 4 := (c.incoming G).inv.mm (c.outgoing G)

def tiltVec : X 2 := Bruhat.a (c.relative G) c.spot.2
def turn : X 2 := Bruhat.b (c.relative G) c.spot.2

def pad {J : ℕ} (k : Kick J) : ℕ → ℂ
  | 0 => 0
  | i+1 => if h : i < J then k ⟨i, h⟩ else 0

/-- The resulting ideal leg, with kicks put in. -/
def leg {J : ℕ} (k : Kick J) : Leg where
  start := c.left.time
  stop := c.right.time
  t := c.spot.1
  z := c.z
  F := (c.incoming G).mm (tilt (c.tiltVec G))
  turn := c.turn G
  kick := pad k

structure Good : Prop where
  first : c.begin.Good G
  ne : c.q ≠ 0
  last : (c.finish G).Good G
  big : Bruhat.Big (c.relative G) c.spot.2

end Cast

/-! ## Blocks -/

def Admitted (D : District) (t : ℝ) (z : Pose) : Prop :=
  Ray.event t z ∈ D.region ∧ z.2 ∈ D.corridor (Ray.event t z)

structure SafePassage (D : District) (G : Met) (span : ℝ) (l : Leg) : Prop where
  short : l.stop - l.start < span
  stage {u θ : ℝ} : l.Stage u θ → Admitted D u (l.pose G u θ)
  ruling : l.ruling G ∈ D.rulings (l.event G)

/-- Fixed data of a block: cuts, bend slots and endpoint poses. -/
abbrev Mold (n : ℕ) :=
  ((Fin (n+1) → Cut) × (Fin n → Spot)) × (Pose × Pose)

abbrev Motions (n : ℕ) := Fin n → Move
abbrev Angles (n : ℕ) := Fin n → ℝ
abbrev Setting (n : ℕ) := Motions n × Angles n

/-- A geometric block (no kicks yet). -/
abbrev Block (n : ℕ) := Mold n × Setting n

abbrev Gaps (n : ℕ) := Fin (n+1) → Pose

namespace Cache
variable (n : ℕ)
memo_space (Mold n)
memo_space (Motions n)
memo_space (Setting n)
memo_space (Block n)
memo_space (Gaps n)
end Cache

variable {n : ℕ}

namespace Mold

variable (m : Mold n)

def cut : Fin (n+1) → Cut := m.1.1
def spot : Fin n → Spot := m.1.2

def left : Endpt := (m.cut 0, m.2.1)
def right : Endpt := (m.cut (Fin.last _), m.2.2)

def start (i : Fin n) : ℝ := (m.cut i.castSucc).time
def bendTime (i : Fin n) : ℝ := (m.spot i).1
def stop (i : Fin n) : ℝ := (m.cut i.succ).time

def Ordered : Prop :=
  ∀ i, m.start i ≤ m.bendTime i ∧ m.bendTime i ≤ m.stop i

def Strict : Prop :=
  ∀ i, m.start i < m.bendTime i ∧ m.bendTime i < m.stop i

def out (G : Met) (p : Motions n) (i : Fin n) : Pose :=
  path G (m.start i) (m.bendTime i) (m.stop i) (p i).1 (p i).2

end Mold

/-- Pose gaps at all cuts including end cuts. -/
def gaps (a b : Pose) (beg fin : Fin n → Pose) : Gaps n :=
  Fin.snoc beg b - Fin.cons a fin

def Mold.gaps (m : Mold n) (G : Met) (p : Motions n) : Gaps n :=
  Transmit.gaps m.left.z m.right.z (fun i => (p i).1) (m.out G p)

namespace Block

variable (b : Block n)

def mold : Mold n := b.1
def left : Endpt := b.mold.left
def right : Endpt := b.mold.right

def setting : Setting n := b.2
def motions : Motions n := b.setting.1
def angles : Angles n := b.setting.2

def cast (i : Fin n) : Cast :=
  ((b.mold.cut i.castSucc, b.mold.cut i.succ, b.mold.spot i),
    b.motions i, b.angles i)

def gaps (G : Met) : Gaps n := b.mold.gaps G b.motions

/-- Good geometry. Open conditions around ordered blocks in the settings of interest. -/
structure Good (D : District) (G : Met) (span : ℝ) : Prop where
  left : b.left.Good G
  right : b.right.Good G
  sound (i) : (b.cast i).Good G
  safe (i) : SafePassage D G span ((b.cast i).leg G (0 : Kick 0))

/-- Block conditions for the ideal construction. -/
structure Exact (D : District) (G : Met) (span : ℝ) : Prop
    extends Good b D G span where
  ordered : b.mold.Ordered
  join : b.gaps G = 0
  straight : b.angles = 0

end Block

/-! ## Aperture response -/

abbrev Kicks (J n : ℕ) := Fin n → Kick J
abbrev Controls (J n : ℕ) := Setting n × Kicks J n

namespace Cache
variable (J n : ℕ)
memo_space (Kicks J n)
memo_space (Controls J n)
end Cache

variable {J : ℕ}

/-- Follow successive maps from an initial value. -/
def route {E : Type*} (f : Fin n → E → E) (x : E) : Fin (n+1) → E :=
  Fin.induction x f

/-- Normalize exit aperture poses, undoing the target matrix. -/
def align (A : Mat 3) : Op :=
  (A.inv.clm.comp (.fst ..)).prod (A.tp.clm.comp (.snd ..))

def horizontal : X 3 →L[ℝ] Pose := .inl ℝ _ _

namespace Block

variable (b : Block n) (G : Met) (k : Kicks J n)

def leg (i : Fin n) : Leg := (b.cast i).leg G (k i)

def pass (x : Pose) : Fin (n+1) → Pose :=
  route (fun i => (b.leg G k i).apOut G J) x

def through (i : Fin n) (u θ : ℝ) (x : Pose) : Pose :=
  (b.leg G k i).ap G J u θ (b.pass G k x i.castSucc)

def transfer (x : Pose) : Pose := b.pass G k x (Fin.last _)

/-- Response in the end label coordinates. -/
def response (A : Mat 3) (x : Pose) : Pose :=
  align A (b.right.exit G (b.transfer G k (b.left.enter G x)))

/-- No vertical through the block (testing a given variation vector). -/
def Safe (x : Pose) : Prop :=
  ∀ i u θ, (b.leg G k i).Stage u θ →
    (fderiv ℝ (b.through G k i u θ) 0 x).1 ≠ 0

/-- Nondegenerate position Jacobian at the center of the sheet, throughout the block. -/
def Clear : Prop :=
  ∀ y : X 3, y ≠ 0 → b.Safe G k (b.left.enter G (horizontal y))

end Block

/-! ## Jet readings -/

/-- Sorted words of length 1 to J. -/
def Word (J : ℕ) :=
  {w : List (Fin 3) // w.Pairwise (· ≤ ·) ∧ 1 ≤ w.length ∧ w.length ≤ J}

def Word.seq (w : Word J) : List (Fin 3) := w.val

def LastWord (J : ℕ) :=
  {p : Word J × Fin 3 // ∀ i ∈ p.1.seq, i ≤ p.2}

instance : Fintype (Word J) :=
  ((List.finite_length_le _ J).subset
    (t := {w : List (Fin 3) | w.Pairwise (· ≤ ·) ∧ 1 ≤ w.length ∧ w.length ≤ J})
    (fun _ h => h.2.2)).fintype

instance : Fintype (LastWord J) :=
  inferInstanceAs (Fintype {p : Word J × Fin 3 // ∀ i ∈ p.1.seq, i ≤ p.2})

abbrev Tests (J : ℕ) := (Word J → X 2) × (LastWord J → ℝ)

def positionError (f : X 3 → Pose) (y : X 3) : X 2 :=
  scr ((f y).1 - y)

def verticalError (f : X 3 → Pose) (i : Fin 3) (y : X 3) : ℝ :=
  (f y).2 ⬝ᵥ pd i (fun x => (f x).1) y

/-- The sheet response tests. Only a symmetric selection of vertical
response components: enough later on by the contact equation, but
few enough to aim for a submersion. -/
def test (J : ℕ) (f : X 3 → Pose) : Tests J :=
  (fun w => pds w.seq (positionError f) 0,
   fun w => pds w.val.1.seq (verticalError f w.val.2) 0)

abbrev Readout (J n : ℕ) := (Gaps n × Angles n) × Tests J

/-! ## Cells -/

abbrev Task := (Endpt × Endpt) × Mat 3
abbrev Brief (n : ℕ) := Mold n × Mat 3

/-- The cell parameters. See module doc for how they're grouped. -/
abbrev Cell (J n : ℕ) := Brief n × Controls J n

namespace Cache
variable (J n : ℕ)
memo_space (Tests J)
memo_space (Readout J n)
memo_space Task
memo_space (Brief n)
memo_space (Cell J n)
end Cache

namespace Cell

variable (c : Cell J n)

def mold : Mold n := c.1.1
def A : Mat 3 := c.1.2
def left : Endpt := c.mold.left
def right : Endpt := c.mold.right
def task : Task := ((c.left, c.right), c.A)
def ctrl : Controls J n := c.2
def block : Block n := (c.mold, c.ctrl.1)
def kicks : Kicks J n := c.ctrl.2

def set (p : Controls J n) : Cell J n := (c.1, p)

def setKicks (k : Kicks J n) : Cell J n := c.set (c.ctrl.1, k)

variable (G : Met)

def leg : Fin n → Leg := c.block.leg G c.kicks

/-- The aperture map in label coordinates, on horizontal input
and with target action divided out from the output. -/
def sheet (y : X 3) : Pose :=
  c.block.response G c.kicks c.A (horizontal y)

/-- Ideal tuning readings. -/
def read : Readout J n :=
  ((c.block.gaps G, fun i => Real.sin (c.block.angles i)),
   test J (c.sheet G))

def readings (p : Controls J n) : Readout J n := (c.set p).read G

def slope : Controls J n →L[ℝ] Readout J n :=
  fderiv ℝ (c.readings G) c.ctrl

def kickRead (k : Kicks J n) : Tests J := ((c.setKicks k).read G).2

def kickSlope : Kicks J n →L[ℝ] Tests J :=
  fderiv ℝ (c.kickRead G) c.kicks

/-- Regularity conditions for cells, not requiring strict times. Open
around ordered cells (in our setting, cf. `Casting`). -/
structure Good (D : District) (span : ℝ) : Prop where
  length_pos : 0 < n
  block : c.block.Good D G span
  det : 0 < c.A.det
  angles (i) : |c.block.angles i| < 1
  clear : c.block.Clear G c.kicks
  rank : Function.Surjective (c.slope G)
  kick_rank : Function.Surjective (c.kickSlope G)

structure Ideal (D : District) (span : ℝ) : Prop extends c.Good G D span where
  strict : c.mold.Strict
  hit : c.read G = 0

end Cell

/-! ## Limiting cell design hypotheses -/

/-- The fixed metric and district for cell design (period not needed here). -/
structure Ground (G : Met) (D : District) (span : ℝ) : Prop where
  regular : ∃ C, Ray.Regular G C
  smooth (x) : CAt 3 G x
  district : D.Ok G
  vacuum (τ : ℝ) {x : X 4} : x ∈ D.region → ric (physical G τ) x = 0
  pos : 0 < span

/-- Embedding of a linear screen transformation. -/
def onScreen (M : Mat 2) : Mat 3 :=
  ![![M 0 0, M 0 1, 0], ![M 1 0, M 1 1, 0], ![0, 0, 1]]

def stripe (s t : ℝ) : Mat 3 :=
  ![![s, 0, 0], ![0, t, 0], ![0, 0, 1]]

def zoom (r : ℝ) : Mat 3 := stripe r r

/-- Condition on aperture targets. The phase preservation (`row`)
isn't needed merely to invert `Cell.read` around a good cell;
it'll be crucial for transmission. -/
structure Anchored (A : Mat 3) : Prop where
  pos : 0 < A.det
  row : A 2 = Mat.one 3 2

namespace Endpt

variable (e : Endpt)

def sketch : Mat 4 := e.cut.2.1

/-- Endpoint already marked by an exact frame. -/
structure Raw (G : Met) : Prop where
  fresh : e.seed = 0
  nullFrame : NullFrame (G e.event) e.sketch
  future : 0 < e.sketch 0 0
  det : 0 < e.sketch.det
  lower : e.z.2 = X.tail ((G e.event).mv (e.sketch.tp 0))

/-- A raw endpoint on the line. -/
structure Ripe (G : Met) (D : District) : Prop extends e.Raw G where
  line : e.event = D.event e.time
  admitted : Admitted D e.time e.z

/-- Rotate the sketch (used for the final exit). -/
def spun (R : Mat 2) : Endpt :=
  ((e.time, e.sketch.mm (spin R), e.seed), e.z)

/-- Translate to another period. -/
def shift (d : ℝ) : Endpt :=
  ((e.time + d, e.sketch, e.seed), e.z)

/-- Add a boost and spin to the bookmark. -/
def addSeed (r : X 2) : Endpt :=
  ((e.time, e.sketch, e.seed + r), e.z.1, Real.exp (r 0) • e.z.2)

end Endpt

/-- Scale ratio for the limiting construction. -/
def ratio (e f : Endpt) : ℝ :=
  Real.sqrt (e.sketch 0 0 / f.sketch 0 0)

/-- The tasks for which we will have ideal cells directly in
the limiting geometry. -/
structure SimpleTask (G : Met) (D : District) (t : Task) : Prop where
  left : t.1.1.Ripe G D
  right : t.1.2.Ripe G D
  time : t.1.1.time < t.1.2.time
  shrink : ratio t.1.1 t.1.2 < Real.exp (t.1.2.time - t.1.1.time)
  scalar : t.2 = zoom (ratio t.1.1 t.1.2)

/-! ## Marked cuts and casting at zero angle -/

/-- Anchor of a cut; used when gaps vanish. -/
def Block.anchor (b : Block n) (j : Fin (n+1)) : Endpt :=
  (b.mold.cut j, (Fin.snoc (fun i => (b.motions i).1) b.right.z :
    Fin (n+1) → Pose) j)

def Endpt.motion (G : Met) (a b : Endpt) (t : ℝ) : Move :=
  (a.z, (Ray.flow G 0 b.time t b.z).2)

/-- Cast a leg from endpoints (to be used when their rays meet
at bend time). -/
def rejoin (G : Met) (a b : Endpt) (s : Spot) : Cast :=
  ((a.cut, b.cut, s), Endpt.motion G a b s.1, 0)

/-- Cast a block from endpoints (at *all* cuts). Again intended
for sequential meetings of endpoint rays. -/
def runBlock (G : Met) (a : Fin (n+1) → Endpt) (s : Fin n → Spot) : Block n :=
  ((((fun i => (a i).cut), s), (a 0).z, (a (Fin.last _)).z),
    (fun i => Endpt.motion G (a i.castSucc) (a i.succ) (s i).1), 0)

def Cast.direction (c : Cast) (G : Met) : X 3 :=
  momDir ((c.leg G (0 : Kick 0)).ruling G)

def Cut.shift (c : Cut) (d : ℝ) : Cut :=
  (c.time + d, c.2)

@[simp] theorem Endpt.cut_shift (e : Endpt) (d : ℝ) :
    (e.shift d).cut = e.cut.shift d := rfl

/-! ## Gaps -/

theorem gaps_zero {a b : Pose} {beg fin : Fin n → Pose}
    (w : Fin (n+1) → Pose) (wa : w 0 = a) (wb : w (Fin.last n) = b)
    (begins : ∀ j, w j.castSucc = beg j) (ends : ∀ j, w j.succ = fin j) :
    gaps a b beg fin = 0 := by
  apply sub_eq_zero.mpr
  trans w
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using wb.symm
    · simpa using (begins j).symm
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using wa
    · simpa using ends j

namespace Block

def Joined (b : Block n) (G : Met) : Prop :=
  b.gaps G = 0

variable (b : Block n) {G : Met}

theorem anchor_last : b.anchor (Fin.last _) = b.right :=
  Prod.ext rfl (by simp only [Block.anchor, Fin.snoc_last]; rfl)

theorem anchor_start (j : Fin n) :
    b.anchor j.castSucc = (b.cast j).begin :=
  Prod.ext rfl (by simp only [Block.anchor, Fin.snoc_castSucc]; rfl)

namespace Joined

variable {b} (h : b.Joined G)
include h

theorem coord (j : Fin (n+1)) :
    (b.anchor j).z =
      (Fin.cons b.left.z (fun i => ((b.cast i).finish G).z) : Fin (n+1) → Pose) j :=
  congrFun (sub_eq_zero.mp h) j

theorem first : b.anchor 0 = b.left :=
  Prod.ext rfl ((h.coord 0).trans (Fin.cons_zero ..))

theorem stop (j : Fin n) :
    b.anchor j.succ = (b.cast j).finish G :=
  Prod.ext rfl ((h.coord j.succ).trans (Fin.cons_succ ..))

end Joined

end Block

theorem Cell.Ideal.joined {G : Met} {D : District} {span : ℝ} {c : Cell J n}
    (h : c.Ideal G D span) : c.block.Joined G :=
  congrArg (fun r : Readout J n => r.1.1) h.hit

namespace Endpt

variable (e : Endpt) (s t : ℝ) (r : X 2)

@[simp] theorem shift_zero : e.shift 0 = e :=
  Prod.ext (Prod.ext (add_zero _) rfl) rfl

@[simp] theorem shift_shift : (e.shift s).shift t = e.shift (s+t) :=
  Prod.ext (Prod.ext (add_assoc ..) rfl) rfl

@[simp] theorem shift_z : (e.shift s).z = e.z := rfl
@[simp] theorem shift_sketch : (e.shift s).sketch = e.sketch := rfl
@[simp] theorem shift_seed : (e.shift s).seed = e.seed := rfl
@[simp] theorem shift_time : (e.shift s).time = e.time + s := rfl

theorem shift_addSeed : (e.addSeed r).shift s = (e.shift s).addSeed r := rfl

@[simp] theorem addSeed_zero : e.addSeed 0 = e := by
  simp only [addSeed, add_zero, Pi.zero_apply, Real.exp_zero, one_smul]
  rfl

@[simp] theorem ratio_shift_left (f : Endpt) : ratio (e.shift s) f = ratio e f := rfl
@[simp] theorem ratio_shift_right (f : Endpt) : ratio e (f.shift s) = ratio e f := rfl

end Endpt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Train.SpeedDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Orthogonal
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic

/-!
# Terminal labels and tickets

Paper I, §J.4: "Equivalently one can give the relative velocity ... and
the full cotangent data".

A terminal of T accepts 2d labels, here called a `Look`:

* the outer escape speed in normalized units;
* geographic shape, i.e., ellipse direction and conjugate normalized
  momentum, relative to the escape ray and geographic frame;
  same centered stereographic coordinates as in our formalization
  of Paper II;
* longitude increment.

These are labels in an isolated three-body problem. When used in a
many-body trajectory they are applied via a terminal chart;
the predictions from those labels need only agree with data at
the middle up to small error.

`Train.image` gives the basic formula predicting the relative split
velocity and the ellipse in encounter axes and units, from a look.
It takes as arguments the triple units and the spinor (comprising spin
magnitude, pole and longitude reference). Both arguments should already be
converted to encounter units, and we absorb any longitude offset into the
spinor. The straight prediction in §J.4 uses these at processor
data with the ballistic formula for triple units. See also Terminal,
where agreement with isolated predictions is first established on
a shadow cut.

We use local tickets as independent variables instead of looks, via a
regular change of coordinates using the straight-prediction convention.
We can thus solve the matching equations with tickets directly. When used
with an encounter chart, tickets are normally taken in a local representative
(rotation and velocity similarity removed).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Geographic
open scoped RealInnerProductSpace

variable {d : ℕ}

/-!
## Matching coordinates: angular momentum and one scalar

In the straight-flight model one ellipse serves both ends.
On a binary apocenter cut, in addition to energy we use the apocenter direction
$n$ and cotangent $p$. This file defines matching coordinates for $(n,p)$,
on the patch $n_1>0$, $p\ne 0$, as used for the straight flight equations
(Paper I, section J):

* the angular momentum $G=n\wedge p$ and one more scalar $s=-p_1/n_1$;
* if the angular momentum of the **triple** $J$ and the relative split velocity $v$
  are given ($v_1\ne0$), just a $d$-vector $\ell$: this packs $s$ and the
  $d-1$ angular momenta involving the first axis.

Indeed, there is a constraint: $J-G$ is a wedge with $v$ (at either end,
in its own frame).
This works in both dimensions. In dimension three it is the scalar constraint on
the component along the ray in section R.
-/

/-- Labels for a flight, as seen from one terminal:
relative split velocity (traveler minus station) and ellipse labels. -/
abbrev Ticket (d : ℕ) := V d × V d

namespace Ell

/-- The apocenter patch. -/
structure Patch (x : Ray d) : Prop where
  ray : IsRay x
  pos : 0 < ⟪axis d 0, x.1⟫
  ne : x.2 ≠ 0

/-- Coordinates $G,s$. -/
def encode (x : Ray d) : Biv d × ℝ :=
  (wedge x.1 x.2, - ⟪axis d 0, x.2⟫ / ⟪axis d 0, x.1⟫)

/-- Inverse (in dimensions two and three). Patch given simply by `spin G (axis d 0) ≠ 0`. -/
def decode (x : Biv d × ℝ) : Ray d :=
  let n := unitDir (spin x.1 (x.2 • axis d 0 - spin x.1 (axis d 0)))
  (n, spin x.1 n)

/-- Allowed angular momentum at the split. Only the direction of $v$ matters. -/
def Fits (J : Biv d) (v : V d) (G : Biv d) : Prop :=
  ∃ p, J - G = wedge v p

/-- Read coordinates $\ell$ in the given frame. -/
def read (x : Ray d) : V d :=
  (encode x).2 • axis d 0 + spin (encode x).1 (axis d 0)

/-- Projection perpendicular to the first axis. -/
def transverse (ℓ : V d) : V d :=
  ℓ - ⟪axis d 0, ℓ⟫ • axis d 0

/-- Reconstruct $G$ using $J$ and $v$. -/
def mom (J : Biv d) (v ℓ : V d) : Biv d :=
  J - ⟪axis d 0, v⟫⁻¹ • wedge v (spin J (axis d 0) - transverse ℓ)

/-- Put apocenter elements from $J$ and a ticket $(v,\ell)$.
Use where $v_1 \ne 0$ and `transverse ℓ ≠ 0`. -/
def put (J : Biv d) (v ℓ : V d) : Ray d :=
  decode (mom J v ℓ, ⟪axis d 0, ℓ⟫)

end Ell

/-! ## Terminal chart -/

/-- Speed, shape and longitude. We use longitude **deviation**, about a nominal
offset chosen by the installation. -/
abbrev Look (d : ℕ) := (ℝ × Center d) × ℝ

abbrev Look.speed (b : Look d) := b.1.1
abbrev Look.shape (b : Look d) := b.1.2
abbrev Look.yaw (b : Look d) := b.2

namespace Train

variable {ι κ : Type} (T : Train ι κ) (m : Mass ι) (i : Option κ)
    (s : Side) (sgn : ℝ) (U : Triple.Scale) (w : Spinor d)

/-- Binary binding energy from speed label. -/
def bindingOf (u : ℝ) : ℝ :=
  U.vel ^ 2 * (1 + u ^ 2) / 2

/-- Corresponding circular angular momentum. -/
def circOf (u : ℝ) : ℝ :=
  Kepler.action (T.k m) (-bindingOf U u)

/-- Prediction from a look. The relative split velocity here is
"traveler minus station", with physical-forward sign.
We post-compose the spinor frame with multiplication by `sgn`, to
allow a reflected installation (negating all spatial coordinates). -/
def image (b : Look d) : V d × Ray d :=
  let c := T.circOf m U b.speed
  let y := sgn • rotate w.frame (reduced b.yaw (w.I / c) b.shape)
  ((s.time (T.rel m i) * U.vel * b.speed) • y.1.1, y.2.1, c • y.2.2)

/-- Read ticket from terminal labels. -/
def offer (b : Look d) : Ticket d :=
  let x := T.image m i s sgn U w b
  (x.1, Ell.read x.2)

/-- Speed read. Matches `Train.speed` when using `Train.units`. -/
def vSpeed (v : V d) : ℝ :=
  Real.sqrt (Y.red (T.sep m) i) / U.vel * ‖v‖

/-- Turn a ticket into terminal labels. To get longitude and shape:
make the ellipse from the ticket (using spin and pole), compute ray
and ellipse coordinates in installation axes, and read longitude
and relative shape by the geographic chart. Longitude is local about
zero, i.e., any offset must first be absorbed into the spinor. -/
def request (t : Ticket d) : Look d :=
  let u := T.vSpeed m i U t.1
  let c := T.circOf m U u
  let x := Ell.put w.J t.1 t.2
  let R := vadj (sgn • w.frame)
  let e := R (ray i (s.time 1) t.1)
  ((u, readZ e (R x.1, c⁻¹ • R x.2)), longitude 0 e)

end Train

end OAI.MathematicalPhysics.NewtonianGravity.One

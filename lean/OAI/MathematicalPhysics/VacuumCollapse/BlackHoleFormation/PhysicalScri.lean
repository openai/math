module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Sky

/-!
# Future null infinity in the solution statement

A conformal attachment is encoded by collar data (`Bridge`). Its interior need only cover a
past set, but attaching its boundary to the full spacetime must give a Hausdorff space.
`Attachment` adds a round Bondi marking.

The actual metric in our data type needn't use divergence-free scale. For discussing Bondi
time we indicate the positive change of scale making it round; thus change defining function
by the same factor. Only its boundary value matters. For the meaning of positive affine
reparametrization in the comparison theorem we interpret divergence-free normalization as
transport of the induced metric (`Collar.Transport`, as in SmoothBranching). This convention
agrees in our regularity (cf. Paper II).

See also the conditions for representing spatial infinity and comparing to other attachments,
including the qualification on causal closedness in the complete case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus
open scoped Matrix Matrix.Norms.Elementwise

/-- Collared portion. `P` is the physical interior and `D` is the completion with face.
One can represent an attachment encompassing the whole physical spacetime (take
the image to equal R); we also allow image covering just a past set. -/
structure Bridge (M N : Mfd 4) extends Collar N where
  map : N → M

variable {M N : Mfd 4}

namespace Bridge
variable (a : Bridge M N)

/-- Attached null boundary. -/
def scri : Set N := a.D \ a.P

/-- Visibility in M via completion of P (P is a past set). -/
def visible : Set M := a.map '' {x ∈ a.P | a.h.Visible a.P a.D x}

def black (R : Set M) : Set M := R \ a.visible

def horizon (R : Set M) : Set M := frontier a.visible ∩ R

/-- Gluing Hausdorff: approaching Scri escapes M. -/
def Separated (R : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ R → ∀ ⦃y⦄, y ∈ a.scri →
    ∃ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[a.P] y, a.map z ∉ U

/-- Representation condition from VI §JG8. -/
def Represents (R : Set M) : Prop :=
  ∀ K ⊆ R, IsCompact K →
    ∃ y ∈ a.scri, ∀ x ∈ a.P, a.map x ∈ K → ¬a.h.Causal a.D x y

/-- Here the data satisfy the future-boundary conditions (apart from scale normalization).
The unphysical metric has a C¹ extension; as in SmoothBranching we work on a manifold
without boundary so one can record extensions in this ambient neighborhood. `Good` includes
C² regularity of the defining function, simple zero, half-space chart, etc. -/
structure Good (g : Lor M) (R : Set M) : Prop extends collar : a.toCollar.Good where
  reg : ∃ U, a.D ⊆ U ∧ a.h.Regular 1 U
  iso : a.g.IsoEmb g 2 a.P R a.map
  past : g.PastSet R (a.map '' a.P)

/-- Class of competitors. -/
structure End (g : Lor M) (R : Set M) : Prop extends bridge : a.Good g R where
  separated : a.Separated R
  connected : IsConnected a.scri
  represents : a.Represents R

/-- Relative causal closedness in the collar. -/
def Closed : Prop :=
  IsClosed {p : a.D × a.D | a.h.Causal a.D p.1 p.2}

variable {X : Mfd 4}

/-- Domain of b compared in a: joint interior and whole face of b. -/
def joint (b : Bridge M X) : Set X :=
  {x ∈ b.D | x ∈ b.P → b.map x ∈ a.map '' a.P}

/-- Identification of the attachment b into the attachment a, onto a relatively
open subset S; compatible with the gluing to M. It identifies corners too in the sense
that it describes a map up to and including every point on b's face.
`f` is the map *to* b. -/
structure Match (b : Bridge M X) (S : Set N) (f : N → X) (j : X → N) (r : N → ℝ) : Prop where
  subset : S ⊆ a.D
  open_left : ∀ x ∈ S, S ∈ 𝓝[a.D] x
  open_right : ∀ y ∈ a.joint b, a.joint b ∈ 𝓝[b.D] y
  maps : MapsTo f S (a.joint b)
  maps_inv : MapsTo j (a.joint b) S
  inv : InvOn j f S (a.joint b)
  cd : CdOn N X 1 f S
  cd_inv : CdOn X N 1 j (a.joint b)
  mem : ∀ x ∈ S, f x ∈ b.P ↔ x ∈ a.P
  agree : ∀ x ∈ S, x ∈ a.P → b.map (f x) = a.map x
  cont : ContinuousOn r S
  pos : ∀ x ∈ S, 0 < r x
  ratio : ∀ x ∈ S, b.Ω (f x) = r x * a.Ω x
  conformal : ∀ x ∈ S,
    let J := jacWithin N X f S x
    Jᵀ * b.h.mat (f x) * J = r x ^ 2 • a.h.mat x
  normal : ∀ x ∈ S ∩ a.scri,
    jacWithin N X f S x *ᵥ a.normal x = r x • b.normal (f x)

end Bridge

/-- Parametrization by angle and Bondi time with values in N. `scale` is change
from unphysical units to round units **on the face only**. -/
structure Bondi (N : Mfd 4) where
  e : ℝ × sph 2 → N
  last : sph 2 → WithTop ℝ
  scale : N → ℝ

namespace Bondi
variable (s : Bondi N)

/-- Minus-infinite Bondi time to last (possibly infinite) Bondi time, both excluded. -/
def dom : Set (ℝ × sph 2) := {p | ↑p.1 < s.last p.2}

/-- Completeness of generators. -/
def Complete : Prop := ∀ θ, s.last θ = ⊤

/-- Round Bondi gauge. Upon multiplying the defining function by `scale` (extended)
the boundary metric is exactly round, pulled back from the sphere of generators; and
the parameter derivative is exactly the new normal.
-/
structure Frame (c : Collar N) : Prop where
  isOpen : IsOpen s.dom
  image : s.e '' s.dom = c.D \ c.P
  emb : IsEmbedding (s.dom.domRestrict s.e)
  cd : CdOn (line ×ᵐ sph 2) N 1 s.e s.dom
  scale_pos : ∀ p ∈ s.dom, 0 < s.scale (s.e p)
  scale_cd : CdOn N line 2 s.scale (c.D \ c.P)
  round : ∀ p ∈ s.dom, ∀ v w : V 3,
    let J := jac (line ×ᵐ sph 2) N s.e p
    s.scale (s.e p) ^ 2 * bil (c.h.mat (s.e p)) (J *ᵥ v) (J *ᵥ w) =
      bil (sph.round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2
  normalization : ∀ p ∈ s.dom,
    s.scale (s.e p) • (jac (line ×ᵐ sph 2) N s.e p).col 0 = c.normal (s.e p)

end Bondi

/-- Our attachment data for the spacetime in M. -/
structure Attachment (M N : Mfd 4) extends Bridge M N, Bondi N

namespace Attachment
variable (a : Attachment M N)

/-- A causal signal to the labeled point of Scri. May travel in the boundary. -/
def sends (x : M) (q : ℝ × sph 2) : Prop :=
  q ∈ a.dom ∧ ∃ y ∈ a.P, a.map y = x ∧ a.h.Causal a.D y (a.e q)

/-- A timelike signal to the labeled point of Scri. -/
def sendsChron (x : M) (q : ℝ × sph 2) : Prop :=
  q ∈ a.dom ∧ ∃ y ∈ a.P, a.map y = x ∧ a.h.Chron a.D y (a.e q)

/-- First arrival time on a generator. -/
def first (x : M) (θ : sph 2) (u : ℝ) : Prop :=
  IsLeast {t | a.sends x (t, θ)} u

/-- Light from x: in the collar, starting in the physical interior (past set),
a future-complete null geodesic going to the specified boundary point. -/
def light (x : M) (q : ℝ × sph 2) : Prop :=
  q ∈ a.dom ∧ ∃ p : Tangent N, a.map p.base = x ∧ Light a.g p ∧
    Ici 0 ⊆ a.g.life a.P p ∧ Tendsto (a.g.pos a.P p) atTop (𝓝 (a.e q))

/-- The required properties other than maximality. The extra clause on closure of the
visible set helps expressing causal closedness for the *full* attachment including M.
Together with closedness in the interior and collar, this suffices. -/
structure Good (g : Lor M) (R : Set M) : Prop extends a.toBridge.End g R where
  frame : a.toBondi.Frame a.toCollar
  closed : a.toBridge.Closed
  closure_visible : closure a.visible ∩ R ⊆ a.map '' a.P

/-- Affine part of comparison with another divergence-free gauge. Along generators,
the normal and normalization rules identify Bondi parameter with generator parameter
there up to a positive factor r/scale. This factor is locally constant along the
generator. -/
def Affine (S : Set N) (r : N → ℝ) : Prop :=
  ∀ p ∈ a.dom, a.e p ∈ S → ∀ᶠ t in 𝓝 p.1,
    r (a.e (t,p.2)) / a.scale (a.e (t,p.2)) = r (a.e p) / a.scale (a.e p)

/-- Maximality among ends. For competitors without causal closedness, we only require
comparison in the `short` (b < C) case. -/
structure Valid (g : Lor M) (R : Set M) (short : Prop) : Prop extends a.Good g R where
  comparison {X : Mfd 4} (b : Bridge M X) : b.End g R → (short ∨ b.Closed) →
    ∃ S f j r, a.toBridge.Match b S f j r ∧ (b.Transport → a.Affine S r)

end Attachment

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

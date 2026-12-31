module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wake

/-!
# PP orbit data

Part of the construction of the gliders. At this level we use coordinates
in which we have a pp limit. (Thus later calculations with this data can be
in the same coordinates even without assuming the exact pp form.)

In these coordinates:
* `u,v` are the boosted fiber coordinates; v is along the (positive) axis
  field.
* `z` denotes the last two coordinates, the meridian.
* For each pitch p the main IVP gives a closed loop in z, and also a certain
  Gaussian map from coordinates near the loop:
  `(τ,n,s) ↦ τ + pos(p,n,s)`, where τ is in the fiber. In particular
  `pos(p,0,s)` is the loop (including a periodic fiber shift). The curve
  adding the linear drift to this is to be a null geodesic. n is in the
  normal direction, with n positive to the quiet side.
* We use Hamilton equations, keeping also the momenta. Vectors are columns.
* With ε = ±1 the orientation, energy is E = −εp, as for `Spine`.

`Roll` holds the data for a single metric. We use this for reals, and in a
zoom. Besides the orbits it includes plane data that we particularly use for
selecting the stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open scoped Matrix

abbrev Sheet (R : Type) := (Fin 2 → R) → Matrix (Fin 4) (Fin 4) R

namespace Roll

/-- Labels for scalar readings. -/
inductive Flag
  | pos (i : Fin 4)
  | N (i : Fin 4)
  | con (i : Fin 4)
  | vel (i : Fin 4)
  | mom (i : Fin 4)
  | ℓ
  | mean (i : Fin 2)
  | A | B | C | ρ | ξ | Φ | Ω
  deriving Fintype, DecidableEq

end Roll

structure Roll (R : Type) where
  /-- Arguments p,n,s. Readings needing fewer arguments are sampled
  with zero in the unused slots. -/
  val : Roll.Flag → (Fin 3 → R) → R

namespace Roll

section
variable {R : Type} (r : Roll R)

def pos (p n s : R) (i : Fin 4) : R := r.val (.pos i) (vec3 p n s)
def z (p n s : R) : Fin 2 → R := bot2 (r.pos p n s)

/-- Normal trajectory: tangent and momentum. -/
def N (p n s : R) (i : Fin 4) : R := r.val (.N i) (vec3 p n s)
def con (p n s : R) (i : Fin 4) : R := r.val (.con i) (vec3 p n s)

variable [Field R]

/-- Glider: tangent and momentum. -/
def vel (p s : R) (i : Fin 4) : R := r.val (.vel i) (vec3 p 0 s)
def mom (p s : R) (i : Fin 4) : R := r.val (.mom i) (vec3 p 0 s)

/-- Period factor and drift. -/
def ℓ (p : R) : R := r.val .ℓ (vec3 p 0 0)
def mean (p : R) (i : Fin 2) : R := r.val (.mean i) (vec3 p 0 0)

def A (p s : R) : R := r.val .A (vec3 p 0 s)
def B (p s : R) : R := r.val .B (vec3 p 0 s)
def C (p s : R) : R := r.val .C (vec3 p 0 s)
def ρ (p s : R) : R := r.val .ρ (vec3 p 0 s)
def ξ (p s : R) : R := r.val .ξ (vec3 p 0 s)
def Φ (p : R) : R := r.val .Φ (vec3 p 0 0)
def Ω (p : R) : R := r.val .Ω (vec3 p 0 0)

/-- Screen direction chosen in the fiber; ε the orientation. -/
def Y (ε p : R) : Fin 4 → R :=
  (-ε / r.ℓ p) • vec4 1 (-ε * p) 0 0
def U (p : R) : Fin 4 → R :=
  (r.ℓ p)⁻¹ • vec4 0 1 0 0

end

/-! ## Equations for an orbit family -/

section
variable [Zoom] (r : Roll K) (ε : K) (g : Sheet K)

def plane (p : K) : J.Plane := ⟨r.A p, r.B p, r.C p, r.ρ p, r.ξ p⟩

/-- Oscillator coefficient as prescribed by vacuum. We use the formula
*even on pitches that won't have vacuum*, for making ρ. In that case
we won't require agreement between this and the coefficient computed
with C. -/
def oscillator (p s : K) : K :=
  difZ (fun t => difZ (r.A p) t 1) s 1 / r.A p s + r.B p s ^ 2 / (2 * r.A p s ^ 2)

def force (z : KV 2) (v : KV 4) (i : Fin 4) : K :=
  pair (difZ g z (bot2 (Pi.single i 1))) v v / 2

structure Orbit (p : K) : Prop where
  vel (s) : r.vel p s = (g (r.z p 0 s))⁻¹ *ᵥ r.mom p s
  drift (s) : difZ (r.pos p 0) s 1 = r.vel p s - stack2 (r.mean p) 0
  geo (s) : difZ (r.mom p) s 1 = force g (r.z p 0 s) (r.vel p s)
  null : r.mom p 0 ⬝ᵥ r.vel p 0 = 0
  momenta (s) : top2 (r.mom p s) = r.ℓ p • vec2 (ε * p) 1

structure Normal (p n : K) : Prop where
  vel (s) : r.N p n s = (g (r.z p n s))⁻¹ *ᵥ r.con p n s
  path (s) : difZ (r.pos p · s) n 1 = r.N p n s
  geo (s) : difZ (r.con p · s) n 1 = force g (r.z p n s) (r.N p n s)
  foot (s) : top2 (r.con p 0 s) = 0 ∧ r.con p 0 s ⬝ᵥ r.vel p s = 0
  norm (s) : r.con p 0 s ⬝ᵥ r.N p 0 s = 1

structure Profile (p : K) : Prop where
  a (s) : pair (g (r.z p 0 s)) (r.Y ε p) (r.Y ε p) = r.A p s ^ 2
  b (s) : r.B p s =
    pair (difZ g (r.z p 0 s) (bot2 (r.N p 0 s))) (r.vel p s) (r.Y ε p) -
    pair (difZ g (r.z p 0 s) (bot2 (r.vel p s))) (r.N p 0 s) (r.Y ε p)
  xi (s) : r.con p 0 s ⬝ᵥ difZ (r.pos · 0 s) p 1 = -r.ξ p s
  -- Prescribe C using ξ.
  center (s) : difZ (fun t => difZ (r.ξ p) t 1) s 1 + (r.plane p).k s * r.ξ p s =
    (r.plane p).f s
  width (s) : difZ (fun t => difZ (r.ρ p) t 1) s 1 + r.oscillator p s * r.ρ p s =
    1 / r.ρ p s ^ 3
  phi : (r.plane p).Φ = r.Φ p
  omega : (r.plane p).Ω = r.Ω p

end

section
variable {R : Type} [Field R] (r : Roll R)

def reflect (v : Fin 4 → R) : Fin 4 → R := vec4 (-v 0) (-v 1) (v 2) (-v 3)

structure Reversible (p n : R) : Prop where
  pos (s) : r.pos p n (-s) = reflect (r.pos p n s)
  vel (s) : r.vel p (-s) = -reflect (r.vel p s)
  A : Function.Even (r.A p)
  B : Function.Even (r.B p)
  C : Function.Even (r.C p)
  ξ : Function.Even (r.ξ p)
  ρ : Function.Even (r.ρ p)

def Loops (p n d : R) : Prop :=
  ∀ f s, r.val f (vec3 p n (s+d)) = r.val f (vec3 p n s)

end

/-! ## Raw reading -/

variable [Zoom]

def shadow (r : Hy (Roll ℝ)) : Roll K where
  val f := shadowExt (r.val f)

end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

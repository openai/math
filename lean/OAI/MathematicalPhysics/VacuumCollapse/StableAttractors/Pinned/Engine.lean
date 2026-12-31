module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride

/-!
# WKB algebra-to-ground interface

In [V] I2 and M3–4. The launch algebra is in a book on an internal
tube (retaining still regions, radius and conormal orders). The
circle is the one in the *background*, occluded / absent around the
launch and also in regions of interest at the eventual test sites.

Here we specify what algebraic profiles suffice. See `Engine.Part`.
`Ground` shows `Part` with `Floor` gives `Ride.Sends`. Namely, with `s`
the launch time variable and `x` the observation event, the ansatz is
an integral up to `s = x₀` of

```
    b exp(i p / b) z
```

evaluated along the background circle `θ = K Φ(x)`. We can take this
to be zero off the tube (we have safety of live amplitudes). In the
transpose case integrate from +∞ instead of −∞.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Germ Wave ER

/-- Profile operator and phase data on a ride. -/
structure Engine extends Book where
  dark : ℋ (Set Base)
  ψ : ℋ (Base → ℝ)
  r : Burst
  /-- Background phase. -/
  Φ : ℋ (X 4 → ℝ)
  /-- Lift of the background phase gradient. -/
  φ : Fin 4 → toBook.R
  /-- Nominal phase lift. -/
  old : toBook.R
  /-- Direct equation coefficients (sign convention: all on LHS). -/
  a : Fin 4 → Fin 4 → toBook.R
  drift : Fin 4 → IdS → IdS → toBook.R
  mass : IdS → IdS → toBook.R
  /-- Orientation: true for transpose. -/
  transpose : Bool

namespace Engine
variable (B : Engine)

def ride : Ride := ⟨B.toBand, B.dark, B.ψ⟩
abbrev Vec := IdS → B.R
def b : B.R := c (Complex.ofReal B.r.b)

/-- Spatial or temporal fast derivative. -/
def D (i : Fin 4) (z : B.R) := dx i z + B.k * B.φ i * wheel z

def first (i : Fin 4) (n m : IdS) : B.R :=
  if B.transpose then
    (if n = m then 2 * ∑ j, B.D j (B.a i j) else 0) - B.drift i m n
  else B.drift i n m

def potential (n m : IdS) : B.R :=
  if B.transpose then
    (if n = m then ∑ i, ∑ j, B.D i (B.D j (B.a i j)) else 0) -
    (∑ i, B.D i (B.drift i m n)) + B.mass m n
  else B.mass n m

/-- Lifted wave operator, direct or transpose (`B.transpose`). -/
def wave (z : B.Vec) : B.Vec := fun n =>
  (∑ i, ∑ j, B.a i j * B.D i (B.D j (z n))) +
  (∑ i, ∑ m, B.first i n m * B.D i (z m)) +
  (∑ m, B.potential n m * z m)

def wind (p : B.R) (i : Fin 4) : B.R :=
  2 * ∑ j, B.a i j * B.D j p

def shift (p : B.R) (n m : IdS) : B.R :=
  (if n = m then ∑ i, ∑ j, B.a i j * B.D i (B.D j p) else 0) +
  (∑ i, B.first i n m * B.D i p)

def driftOp (p : B.R) (z : B.Vec) : B.Vec := fun n =>
  (∑ i, B.wind p i * B.D i (z n)) +
  (∑ m, B.shift p n m * z m)

/-- Eikonal LHS. -/
def eik (p : B.R) := ∑ i, ∑ j, B.a i j * B.D i p * B.D j p

/-- WKB operator on amplitude: `wave` conjugated by the exponential
and multiplied by `b`, omitting the eikonal term. -/
def W (p : B.R) (z : B.Vec) : B.Vec :=
  fun n => ι * B.driftOp p z n + B.b * B.wave z n

/-- Boundary term from differentiating the oriented primitive up to
launch time equal to current time. -/
def edge (p : B.R) (z : B.Vec) : B.Vec := fun n =>
  ι * (ds p + B.wind p 0) * z n + B.b *
  (ds (z n) + 2 * (∑ i, B.a i 0 * B.D i (z n)) + (∑ m, B.first 0 n m * z m))

def fast [Cur] (y : Base) : Point := (y, B.K.val * B.Φ y.2)

def eval [Cur] (z : B.R) : Base → ℂ :=
  fun y => z.rep (B.fast y)

/-- Setup for passing from profiles to evaluated waves. -/
structure Floor (L : ℋ (LinearEq IdS)) (k : ℕ∞) (area : Set (X 4)) : Prop where
  level : B.Flat ∨ ∃ n : ℕ, k ≤ n ∧ (n : ℝ)+3 ≤ B.level
  geom : ∃ a₀, B.ride.Geometry B.K a₀ B.r B.level area
  burst : B.r.Fast B.K
  phi : ∀ y : ℋ Base, Ev (y ∈ B.core) → UCAt ⊤ B.Φ y.2
  dphi (i) : (B.φ i).Holds fun y => Complex.ofReal (pd i B.Φ y.1.2)
  cost (i) : Bill B.G (B.φ i) 0 (-B.wt i) (-B.wt i)
  old : B.old.Holds fun y => B.ψ y.1
  a (i j) : Ev (∀ y ∈ B.core, B.eval (B.a i j) y = (L y.2).p.ell i j)
  drift (i n m) :
    Ev (∀ y ∈ B.core, B.eval (B.drift i n m) y = -((L y.2).low (some i) n m : ℂ))
  mass (n m) :
    Ev (∀ y ∈ B.core, B.eval (B.mass n m) y = -((L y.2).low none n m : ℂ))
  symm (i j) : B.a i j = B.a j i
  /-- We keep acceleration normalization even for profiles; the application
  needs that normalization on evaluation. -/
  one : B.a 0 0 = 1

/-- Trace independent of circle. -/
def Trace (z : B.R) (f : ℋ (X 4 → ℂ)) : Prop :=
  Ev (∀ x ∈ B.diag, ∀ t, z.rep (start x, t) = f x)

/-- Corrected phase `p` and amplitude `z`, satisfying the eikonal,
amplitude and boundary equations up to negligible errors. -/
structure Part (p : B.R) (z : B.Vec) : Prop where
  real : cc p = p
  plane : B.Trace p fun x => Complex.ofReal (B.r.p ⬝ᵥ x)
  support (n) : Off B.dark (z n)
  phase : Bill B.G p 0 (B.level+1) 0
  close : ∃ d > 0, Bill B.G (p - B.old) d (B.level+1) 0
  amplitude (n) : Bill B.G (z n) 0 B.level 0
  eik (q : ℝ) : Bill B.G (B.eik p) q B.level 0
  W (n) (q : ℝ) : Bill B.G (B.W p z n) q (B.level-1) 0
  edge (n) (q : ℝ) :
    ∃ f : ℋ (X 4 → ℂ), B.Trace (B.edge p z n) (fun x => B.r.a x n + f x) ∧
      B.Data B.G (B.ε q) f

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

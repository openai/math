module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Chimes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.LowDegree
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand

/-!
# Localizing a trace test; collision rigidity interface

ADS, "The trace measurements", "Variation of the symbol at an
event", "Recovering the test from the measurements".

We use polynomial Jacobi fields on a plane as a proxy for tests
on the pilot. This module:

* The `Lawn` interface between actual test and proxy.
* `Pose`, a decomposition of that proxy in local coordinates at a
  particular site: Lie and constant scale variations plus a
  residual (normalized to unit amplitude).
* Ray primitives, for the normalized residual. They give the phase
  advances of the hard waves on the plane.
* `Contact`: collision measurements from a ray primitive determine
  the residual modulo Lie and scale to power accuracy. Here we use
  a Latin combination across probes. In particular we can afford
  unknown contributions to measurements which are sums of terms
  depending on just one leg.

Widths are in the power convention. Our fixed width `leafRate`
comes from the low angular range in the manuscript; it costs
a very small power `n^ε`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] {E : Type}

/-! ## Comparing actual test to proxy -/

/-- Admissible fast harmonic index of a test; the slow shift, if
any, has been removed. Thus `k=0` for a nonfast test. -/
def OkTag (s : Stage) (k : K) : Prop :=
  IntK k ∧ Price (-s.fy (20*s.b')) k

def tag (s : Stage) (k : K) : Label :=
  s.frame.lab (k*s.fast, 0)

/-- The toric-zero label,
keeping only the angular twist. -/
def mute (ℓ : K) : Label := ((0, 0), ℓ)

abbrev leafRate (s : Stage) : ℝ := s.fy s.s₀

/-- Bound on the unit range in x. -/
def Balm [Prices E] (p : ℝ) (f : K4 → E) : Prop :=
  ∀ X, Price 0 (X 2) → Price p (f X)

/-- Large radial range for the proxy. -/
def rink (s : Stage) : Set K :=
  {x | Price (-s.bandR) x}

/-- Polynomial field with angular twist. -/
structure Twig (s : Stage) (ℓ : K) (d : ℕ) {R : Type}
    [AddCommMonoid E] [Module K E] [Arcs E] [Reps E R] [SMul KC E]
    (f : K4 → E) : Prop where
  uniform : UniformZ (leafRate s) f
  flo : Flo (mute ℓ) f
  low (t : K) : LowDegree d (fun x => f (section4 x t))

/-- Pilot-scale test regularity. -/
structure Scion (s : Stage) (k : K) (H : MF) : Prop where
  reg : Reg H
  sym : SymF H
  flo : Flo (tag s k) H
  hol (t : K) : Hol (onSlice H) (rink s ×ˢ disc (leafRate s) t)

/-- Test with a plane proxy, in the original chart. -/
structure Lawn (s : Stage) (k : K) (H T : MF) : Prop extends Scion s k H where
  twig : Twig s (tag s k).ell 8 T
  gaussian : NormalF T
  jacobi : s.rest.L T = 0
  balm : Balm (s.ny (-0.00001)) T
  match_on : ∀ x ∈ rink s, ∀ t, Price (s.fy 0.3) (H (section4 x t) - T (section4 x t))

/-! ## Local decomposition -/

/-- The normalized residual. -/
structure Bud (s : Stage) (ℓ : K) (L : MF) : Prop where
  twig : Twig s ℓ 32 L
  gaussian : NormalF L
  jacobi : s.rest.L L = 0
  balm : Balm 0 L

abbrev Wind := K4 → Fin 4 → KC

/-- Reversal pullback of a vector field. -/
def windRev (Z : Wind) : Wind :=
  fun X i => revWeight i • Z (rev X) i

/-- Combination of Lie and scale variations. -/
def outline (s : Stage) (Z : Wind) (χ : KC) : MF :=
  EE.Spot.lieCov Z s.rest.gc + χ • s.rest.gc

/-- Amplitude range. -/
structure Size (s : Stage) (A : K) : Prop where
  price : Price 0 A
  low : Low (s.ny (s.v 230.14)) A

/-- Decomposition. `F` will be the pullback of `T` in the local chart. -/
structure Pose (s : Stage) (ℓ : K) (F : MF) (Z : Wind) (χ : KC)
    (A : K) (L : MF) : Prop where
  twig : Twig s ℓ 32 Z
  balm : Balm (s.ny (-s.v 230.39)) Z
  scale : Price 0 χ
  fast : ℓ ≠ 0 → χ = 0
  size : Size s A
  bud : Bud s ℓ L
  eqn : F = outline s Z χ + A • L

/-! ## Ray primitives -/

/-- Ray phase space after suppressing toric coordinates. Order:
radial position in Floquet units, angle; pitch, branch velocity. -/
abbrev PathPoint := (K × K) × K × K

namespace PathPoint

abbrev X (z : PathPoint) := z.1.1
abbrev t (z : PathPoint) := z.1.2
abbrev y (z : PathPoint) := z.2.1
abbrev V (z : PathPoint) := z.2.2

/-- Unit range, at any angle. -/
def Fits (z : PathPoint) : Prop :=
  Price 0 z.X ∧ Price 0 z.y ∧ Price 0 z.V

end PathPoint

/-- Velocity of geodesic flow. -/
def sail (p : Plane) (z : PathPoint) : PathPoint :=
  (((z.V + p.D z.t * z.y) / p.ρ z.t^2, 1),
    0, -(z.X - p.d z.t * z.y) / p.ρ z.t^2)

/-- Ray derivative in Floquet variables. -/
def ride (p : Plane) (R : Response) (z : PathPoint) : KC :=
  difZ R z (sail p z)

/-- Corresponding null tangent, normalized as always by angle. -/
def mast (p : Plane) (z : PathPoint) : K4 :=
  let t := z.t
  let x := p.ρ t * z.X
  let u := difZ p.ρ t 1 * z.X + (z.V + p.D t * z.y) / p.ρ t
  ![(z.y - p.B t * x) / p.A t^2,
    -(u^2 + z.y^2 / p.A t^2 - p.k t * x^2) / 2,
    u, 1]

/-- Contraction of the covariant tensor `L` with the null tangent,
at the section. -/
def castOn (p : Plane) (L : MF) (z : PathPoint) : KC :=
  ∑ i, ∑ j, (mast p z i * mast p z j) • L (section4 (p.ρ z.t * z.X) z.t) i j

/-- A polynomial along each position, pitch and velocity line. -/
structure Perch (d : ℕ) (R : Response) : Prop where
  x (t y V : K) : LowDegree d (fun X => R ((X, t), y, V))
  pitch (X t V : K) : LowDegree d (fun y => R ((X, t), y, V))
  velocity (X t y : K) : LowDegree d (fun V => R ((X, t), y, V))

/-- Ray primitive with a small error, even on the mean.

`R` is normalized per unit charge as in (primitive) of ADS
jfabric. Thus a leaf phase advances at leading order by **signed
charge** times `R`, explaining the weights in `strike`.
-/
structure Ray (s : Stage) (ℓ : K) (L : MF) (R : Response) : Prop where
  gentle : Gentle s R
  uniform : UniformZ (leafRate s) R
  poly : ∃ d, Perch d R
  twist (X t y V k : K) : IntK k →
    R ((X, t + 2*K.pi*k), y, V) = ph (mute ℓ) 0 0 k * R ((X, t), y, V)
  price (z : PathPoint) : z.Fits → Price (s.ny (-0.00001)) (R z)
  eqn (z : PathPoint) : z.Fits →
    Price (s.ny 0.02) (ride s.toPlane R z - castOn s.toPlane L z / 2)

/-! ## Contact interface -/

variable [Stencil]

/-- Panels covering the circuit. For each real angle we get a
template `w` with a target event `e`, and some balanced `w₀`
shadowing `w`. We can vary principal legs within this monad,
preserving balance, and then vary principal actions in a Latin
square: one value per cell. The panel property `P` holds for the
resulting tuple of shapes. -/
def Panels (s : Stage)
    (P : ∀ N, Shape ℝ N → Event ℝ N → (Line → Shape K N) → Prop) : Prop :=
  ∀ t : ℝ, ∃ (N : ℕ) (w : Shape ℝ N) (e : Event ℝ N) (w₀ : Shape K N),
    Target s.model w e ∧ e.s = t ∧ w₀.Balanced ∧ Shadows w₀ w ∧
    ∀ (v : Shape K N) (I : Cell → K),
      v.Balanced → Shadows v w →
      (∀ i, v (.inr i) = w₀ (.inr i)) →
      (∀ c : Cell, Shadows (I c) (w (.inl c.1)).I) →
      P N w e (fun l => v.setI (I ∘ l.cell))

/-- The Latin combination of the collision sums is small (at
events shadowing the target). -/
def QuietPanels (s : Stage) (R : Response) : Prop :=
  Panels s fun N _ e u =>
    ∀ a : Line → Event K N,
      (∀ l, s.dome.Hit (u l) (a l)) →
      (∀ l, Shadows (a l) e) →
      Price (s.ny 0.02) (alternating (fun l => strike R (u l) (a l)))

/-- Detection modulo Lie variations and constant scaling. -/
class Contact : Prop where
  rigid [Zoom] {s : Stage} {k : K} {L : MF} {R : Response} :
    s.Valid → OkTag s k → Bud s (tag s k).ell L → Ray s (tag s k).ell L R →
    QuietPanels s R →
    ∃ (d : ℕ) (Z : Wind) (χ : KC),
      Twig s (tag s k).ell d Z ∧
      (k ≠ 0 → χ = 0) ∧
      Balm (s.ny 0.001) (L - outline s Z χ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

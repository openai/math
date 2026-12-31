module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KEdge

/-!
# Conormal kernels and chirp payments

For the averaging argument of ADS bchirp, we have to handle operations
on pairs of points on a ruling. Their interaction through a convex
phase gives a kind of forest estimate. Here's a version in the form
of an exact closure property at fixed zoom.

## Picture

Use the **slope** as coordinate on the ruling. If `g` is the change
from slope to the coordinate in which the convex phase was written,
and `L` the Legendre transform, we have
`L' = g`. We're interested in the two-point phase

```
 H(w,v) = P(w,v) + L(v)
 P(w,v) = (w-v) g(w) - L(w)
```

The slope `w` is the "real" position, `v` corresponds to a dummy
position (encoded into mask time), and we allow also launch variables
(unchanged along both kinds of moves).

Start with a class `Ret` of ordinary (one-point) profiles, closed under
elementary kernels, possibly with propagation restrictions. Generate
a class `Paired` of two-point profiles, in which we can:

* Use `Ret` profiles at the real point, as well as shapes at `v`.
* "Pay" with `P`, or look up program data at `v` with a Legendre
  factor. A charge `μ` tracks the **missing** Legendre phase: each
  payment adds its signed number; a Legendre factor subtracts its signed
  number.
* Move either point, only allowing dummy moves when `μ = 0`.

This matches what can happen when slots interact, including through
integration kernels. See ADS.

Under suitable hypotheses, integrating out the dummy point (at
`μ = 0`) gives an element of `Ret`. So we have factored back down to
elementary kernels of one-point calculus! E.g. this is what one wants
for the phase-space of through expressions to have just the right
widths for a subsequent transmission or another elimination.

For propagation, guards license movements and determine which points
of the ruling are reachable. If we give access to the positions of
program data we can use programs with arbitrary multiplicity. But
there is a very useful finer fact: **with a single program occurrence**
we still have the closure property without opening up new positions.
This is useful e.g. for low-degree rescue calculations and their
support properties.

## Results

Here is the interface:

* `Request` specifies the problem.
* `Request.Paired` is the generated grammar.
* `Request.Works` and `Request.Tame` have the closure and regularity.
* `Request.Result` adds a property for a corner case with no payments.
* `Request.Setup` has hypotheses.
* `PairTheory` delivers this algebra theorem.

We use the hulls of `K.Hull`. There are no prices required for
decomposing profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-- Real positions include a launch variable in `X`. -/
abbrev OnePt (X : Type) := X × K

/-- Two points with common launch. -/
abbrev TwoPt (X : Type) := OnePt X × K

/-- Profile on `Y` with index `β` for families. -/
abbrev FieldOn (β Y : Type) := β → Y → KC

/-- The elementary kernel problem. -/
structure Request (σ β X : Type) where
  /-- Degree set. -/
  D : Set (MI σ)
  /-- Width budget for new edges and for shape inputs in the dummy variable. -/
  U : ℝ
  /-- Phase multiplier, including any circle factor (`KC.phase` uses radians). -/
  B : K
  /-- Change out of slope coordinates. -/
  g : β → OnePt X → K
  /-- Legendre potential. -/
  L : β → OnePt X → K
  /-- Permitted launch directions, to include zero. -/
  dirs : Set X
  /-- Permitted end guards for real movements, indexed by direction. -/
  Guard : Side → FieldOn β (OnePt X) → Prop
  /-- Whether payments and programs are enabled. -/
  pay : Prop
  /-- One-point profiles. -/
  Ret : MI σ → FieldOn β (OnePt X) → Prop
  /-- Program inputs, to be used at the dummy point. -/
  Program : MI σ → FieldOn β (OnePt X) → Prop

variable {σ β X R : Type}

namespace Request

/-- Extend along the dummy variable. -/
def atW (f : FieldOn β (OnePt X)) : FieldOn β (TwoPt X) :=
  fun i p => f i p.1

/-- Use at the dummy point. -/
def atV (f : FieldOn β (OnePt X)) : FieldOn β (TwoPt X) :=
  fun i p => f i (p.1.1, p.2)

/-- Slice at dummy coordinate `v`. -/
def sliceV (v : K) (f : FieldOn β (TwoPt X)) : FieldOn β (OnePt X) :=
  fun i z => f i (z, v)

/-- Integrate out dummy coordinate. -/
def averageV (f : FieldOn β (TwoPt X)) : FieldOn β (OnePt X) :=
  fun i z => ∫ᶻ v, f i (z, v)

/-- Elementary kernel move for one-point profiles. -/
def oneEdge (g : β → OnePt X → K) (χ : K × K → KC) (d : K)
    (f : FieldOn β (OnePt X)) : FieldOn β (OnePt X) :=
  fun i z => edge (fun w => g i (z.1, w)) χ d z.2 (fun w => f i (z.1, w))

/-- Real move. -/
def edgeW (g : β → OnePt X → K) (χ : K × K → KC) (d : K)
    (f : FieldOn β (TwoPt X)) : FieldOn β (TwoPt X) :=
  fun i p => oneEdge g χ d (sliceV p.2 f) i p.1

/-- Dummy move. -/
def edgeV (g : β → OnePt X → K) (χ : K × K → KC) (d : K)
    (f : FieldOn β (TwoPt X)) : FieldOn β (TwoPt X) :=
  fun i p => edge (fun v => g i (p.1.1, v)) χ d p.2 (fun v => f i (p.1, v))

variable (q : Request σ β X)

def P (i : β) (p : TwoPt X) : K :=
  (p.1.2 - p.2) * q.g i p.1 - q.L i p.1

def H (i : β) (p : TwoPt X) : K :=
  q.P i p + q.L i (p.1.1, p.2)

/-- Payment of multiplicity `μ`. -/
def payment (μ : ℤ) : FieldOn β (TwoPt X) :=
  fun i p => KC.phase (μ * q.B * q.P i p)

/-- Legendre factor of multiplicity `-μ`. -/
def factor (μ : ℤ) : FieldOn β (OnePt X) :=
  fun i z => KC.phase (- (μ : K) * q.B * q.L i z)

variable [AddCommGroup X] [Module K X] [Prices X] [Reps X R]

/-- Recipes for paired profiles. -/
structure Closed (G : MI σ → ℤ → FieldOn β (TwoPt X) → Prop) : Prop where
  stable {a μ} : a ∈ q.D → Hull.Stable (G a μ)
  atW {a f} : a ∈ q.D → q.Ret a f → G a 0 (atW f)
  shape {χ : K → KC} : UniformZ q.U χ → G 0 0 (fun _ p => χ p.2)
  payment (μ) : q.pay → G 0 μ (q.payment μ)
  program {a μ f} : a ∈ q.D → q.pay → μ ≠ 0 → q.Program a f →
    G a μ (atV (q.factor μ * f))
  mul {a b μ ν f f'} : a + b ∈ q.D → G a μ f → G b ν f' →
    G (a + b) (μ + ν) (f * f')
  dif {a μ f} {h : TwoPt X} : a ∈ q.D → G a μ f → h.1.1 ∈ q.dirs →
    G a μ (fun i z => difZ (f i) z h)
  w {a μ f s χ d p} : a ∈ q.D → G a μ f →
    Ann q.U s χ → 0 < d → q.Guard s p → G a μ (edgeW q.g χ d (Request.atW p * f))
  v {a f χ d} : a ∈ q.D → G a 0 f →
    Disk q.U χ → 0 < d → G a 0 (edgeV 0 χ d f)

/-- Paired profiles with given degree and charge. -/
def Paired (a : MI σ) (μ : ℤ) (f : FieldOn β (TwoPt X)) : Prop :=
  ∀ G, q.Closed G → G a μ f

theorem paired_closed_of_good (h : ∀ ⦃a μ f⦄, a ∈ q.D → q.Paired a μ f → Hull.Good f) :
    q.Closed q.Paired where
  stable ha := by
    refine
      { good := h ha
        zero := fun _ g => (g.stable ha).zero
        add := fun x y _ g => (g.stable ha).add (x _ g) (y _ g)
        smul := fun z x _ g => (g.stable ha).smul z (x _ g)
        limNet := fun l x _ g => (g.stable ha).limNet l fun n => x n _ g
        integral := fun j x _ g => (g.stable ha).integral j fun n hn => x n hn _ g }
  atW ha x _ g := g.atW ha x
  shape hχ _ g := g.shape hχ
  payment μ hp _ g := g.payment μ hp
  program ha hp hμ f _ g := g.program ha hp hμ f
  mul ha x y _ g := g.mul ha (x _ g) (y _ g)
  dif ha x hh _ g := g.dif ha (x _ g) hh
  w ha x hχ hd hp _ g := g.w ha (x _ g) hχ hd hp
  v ha x hχ hd _ g := g.v ha (x _ g) hχ hd

theorem paired_closed_of_closed {G} (g : q.Closed G) : q.Closed q.Paired :=
  q.paired_closed_of_good fun _ _ _ ha x => (g.stable ha).good (x _ g)

theorem mono {Ret Program : MI σ → FieldOn β (OnePt X) → Prop}
    (hr : ∀ ⦃a f⦄, a ∈ q.D → q.Ret a f → Ret a f)
    (hp : ∀ ⦃a f⦄, a ∈ q.D → q.Program a f → Program a f)
    {a μ f} (hf : q.Paired a μ f) :
    { q with Ret, Program }.Paired a μ f := by
  intro G g
  exact hf G
    { stable := g.stable
      atW := fun ha x => g.atW ha (hr ha x)
      shape := g.shape
      payment := g.payment
      program := fun ha p hm x => g.program ha p hm (hp ha x)
      mul := g.mul
      dif := g.dif
      w := g.w
      v := g.v }

variable [Arcs X]

/-- Basic conclusions. The width `W` is for movement in the dummy
coordinate when both slope coordinates are in a bounded region. -/
structure Works (W : ℝ) : Prop where
  closed : q.Closed q.Paired
  average {a f} : a ∈ q.D → q.Paired a 0 f →
    (∀ i p, f i p ≠ 0 → Price 0 p.2) → q.Ret a (averageV f)
  common (i : β) (p : ℝ) : ∃ w, ∀ ⦃a μ f⦄, a ∈ q.D → q.Paired a μ f →
    ∀ z, Price p z → Hol (f i) (disc w z)
  widthV {a μ f} : a ∈ q.D → q.Paired a μ f → ∀ i z v,
    Price 0 z.2 → Price 0 v → Hol (fun y => f i (z, y)) (disc W v)

/-- A joint width when both slope coordinates are in a bounded region. -/
structure Tame (W : ℝ) : Prop where
  hol {a μ f} : a ∈ q.D → q.Paired a μ f → ∀ i z,
    Price 0 z.1.2 → Price 0 z.2 → Hol (f i) (disc W z)

structure Result (W : ℝ) : Prop extends q.Works W, q.Tame W where
  frozen {a μ f} : ¬q.pay → a ∈ q.D → q.Paired a μ f → ∀ v, q.Ret a (sliceV v f)

end Request

/-! ## Sufficient conditions and algebra theorem -/

namespace Request

variable (q : Request σ β X)

/-- Accessible with both signs. -/
def Accessible (f : FieldOn β (OnePt X)) : Prop :=
  ∀ s, ∃ p, q.Guard s p ∧ ∀ i z, f i z ≠ 0 → p i z = 1

/-- As a function of slope. -/
def ray (i : β) (x : X) (w : K) := q.g i (x, w)

/-- Speed of second signature component. -/
def g' (i : β) (z : OnePt X) : K := difZ (q.ray i z.1) z.2 1

variable [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Reps X R]

/--
* `h` is the outgoing edge width, for the kernels used on `Ret`.
* `c` measures distortion via the cost for inverse secants.
* `r` is a crude regularity for `Ret`.
* `b` identifies the stationary scale: phase size has price `-2b`.

The slope inputs to `Ret` in the last fields include phase or shape
tests (e.g., cutoffs) for `w` and for `g'`.
-/
structure Setup (h c r b : ℝ) : Prop extends DSL.Alg q.D q.Ret where
  dirs : 0 ∈ q.dirs
  u_nonneg : 0 ≤ q.U
  c_nonneg : 0 ≤ c
  ub : q.U + c ≤ h
  r_nonneg : 0 ≤ r
  sep : r + 4 * (h + c) < b
  price : ExactPrice (-2 * b) q.B
  width {a f} : a ∈ q.D → q.Ret a f → ∀ i, UniformZ r (f i)
  dif {a f} {u : OnePt X} : a ∈ q.D → q.Ret a f → u.1 ∈ q.dirs →
    q.Ret a (fun i z => difZ (f i) z u)
  guard {s p} : q.Guard s p → q.Ret 0 p
  /-- A guard can be enlarged to cover a guarded point on
  its near side (with equality allowed). -/
  switch {s t p p'} : q.Guard s p → q.Guard t p' →
    ∃ m, q.Guard s m ∧ ∀ i x w y, p i (x, w) ≠ 0 → p' i (x, y) ≠ 0 →
      s.sign * (y - w) ≤ 0 → m i (x, y) = 1
  edge {a f s χ d p} : a ∈ q.D → q.Ret a f →
    Ann h s χ → 0 < d → q.Guard s p → q.Ret a (oneEdge q.g χ d (p * f))
  program {a f} : q.pay → a ∈ q.D → q.Program a f → q.Ret a f
  /-- No room in the degree set for two programs which are not accessible.
  Thus one can use general positions when there is at most one program. -/
  access {a a' f f'} : q.pay → a + a' ∈ q.D → q.Program a f → q.Program a' f' →
    f ≠ 0 → f' ≠ 0 → q.Accessible f ∨ q.Accessible f'
  ray_mono (i x) : StrictMono (q.ray i x)
  secant (i x w y) : Price 0 ((q.ray i x w - q.ray i x y) / (w - y))
  invSecant (i x w y) : Price (-c) ((w - y) / (q.ray i x w - q.ray i x y))
  legendre (i x w) : HasDifZ (fun v => q.L i (x, v)) w 1 (q.ray i x w)
  g_price (i z) : Price 0 z.2 → Price (-r) (q.g i z)
  L_price (i z) : Price 0 z.2 → Price (-r) (q.L i z)
  ret_g : q.Ret 0 (fun i z => q.g i z)
  ret_L : q.Ret 0 (fun i z => q.L i z)
  shape {χ : K → KC} : UniformZ q.U χ → q.Ret 0 (fun _ z => χ z.2)
  speed {χ : K → KC} : UniformZ (h + c) χ → q.Ret 0 (fun i z => χ (q.g' i z))

end Request

class PairTheory : Prop where
  pair :
    ∀ [Zoom] {σ β X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
      [Cart X] [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
      {q : Request σ β X} {h c r b},
    q.Setup h c r b → q.Result (2 * b + 2 * r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair

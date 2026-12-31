module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeKernels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFAffine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch

/-!
# Logarithmic edges of the paired kernel

Reflecting proof. See ADS; also the angular/k-mode estimates
used for stability in hstable. We isolate the angular kernel at the level of
a pair of patches here. In particular, this is **before** exploiting
additional smallness upon averaging inverse distances, and before taking
variations of the interaction on a ruling.

* A `Dyad` is a post with two slots on the patch, a `Chord` is the angular
  relation problem for a pair of dyads.
* `WarpCore`: the finite-part representation of the small mixer on chords.
* `EdgeTheory`: log-edge estimates: leading interaction, helicity difference,
  high k estimates and a cusp term.

The two contracts can also serve as calculation road maps: see
`Edge.CoreLaw` for the blowup at a given pitch; `Edge.Law` for final
kernel properties at that pitch. We take out the angular partition mass
on both dyads. Thus `flat` and `through` already include the factor
`(2π/ℓ)²`. Use `Angle`/`Circle` conventions for Fourier analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

/-! ## Patch data -/

namespace Edge

variable [Zoom]

/-- Parameters:

* r = valuation of ℓ.
* m = cost controlling post frequencies and transverse bandwidth.
* n = possibly larger cost (patch extent, bandwidth of full tile,
  sup norms, upper bound on mixer range).
* s = mixer cutoff scale. Thus `s/ℓ` is large even at cost m.
-/
structure EdgePitch (r m n : ℝ) (ℓ s : K) : Prop extends Pitch r m ℓ where
  apart : 10^10*m < n
  room : 10^30*n < r
  s_pos : 0 < s
  s_upper : Price (r-n) s
  s_lower : ∃ μ > 10^8*m, Low (r-μ) s

@[ext] structure Dyad where
  p : Post
  i : Fin 2
  j : Fin 2
  u : Tile
  v : Tile

namespace Dyad

/-- Full bandwidth control at cost n. -/
structure Good (d : Dyad) (m n : ℝ) : Prop where
  mild : d.p.Mild m
  band_u : Band n d.u
  band_v : Band n d.v
  price_u : Price (-n) d.u
  price_v : Price (-n) d.v

/-- Transverse bandwidth also controlled at cost m. -/
structure Cross (d : Dyad) (m : ℝ) : Prop where
  cross_u (t : K) : Band m (fun y => d.u (t,y))
  cross_v (t : K) : Band m (fun y => d.v (t,y))

structure Motion (d : K → Dyad) (c : ℝ) : Prop where
  move : Post.Move (fun t => (d t).p) c
  index_i : ∀ t ∈ delta, (d t).i = (d 0).i
  index_j : ∀ t ∈ delta, (d t).j = (d 0).j
  arc_u : Arc (fun t => (d t).u)
  arc_v : Arc (fun t => (d t).v)

variable (d : Dyad)

/-- Symmetry under transverse inversion: parity the same on ket and bra,
possibly depending on patch longitude t. -/
def Centered : Prop :=
  ∀ (t : K) (y z : Y),
    d.u (t, -y) * conj (d.v (t, -z)) = d.u (t,y) * conj (d.v (t,z))

/-- Tile mass (even for unequal helicities, this is defined on the
scalar amplitudes). -/
def mass : KC := kip2 d.v d.u

def bowl : Bowl := ⟨d.p.L.τ, d.p.L.β, fun _ => d.p.f⟩

/-- Standard normalizations at a post, constant in t. -/
def std (u : Tile) : Pattern KC :=
  d.bowl.std (fun t y => u (t,y))

def stdMass : KC :=
  ∫ᶻ t, kip2 (d.std d.v t) (d.std d.u t)

def width : K := d.bowl.width d.p.α

def ket (ℓ : K) : Rad := d.p.vector ℓ d.i d.u
def bra (ℓ : K) : Rad := d.p.vector ℓ d.j d.v

end Dyad

@[ext] structure Chord where
  x : Dyad
  y : Dyad

namespace Chord

structure Good (c : Chord) (m n : ℝ) : Prop where
  x : c.x.Good m n
  y : c.y.Good m n
  frame : c.x.p.L.frm = c.y.p.L.frm

structure Motion (c : K → Chord) (p : ℝ) : Prop where
  x : Dyad.Motion (fun t => (c t).x) p
  y : Dyad.Motion (fun t => (c t).y) p

variable (c : Chord)

def Cross (m : ℝ) : Prop := c.x.Cross m ∧ c.y.Cross m

def Matched : Prop := c.x.i = c.x.j ∧ c.y.i = c.y.j

def switch (i j : Fin 2) : Chord :=
  ⟨{ c.x with i := i, j := i }, { c.y with i := j, j := j }⟩

/-! ### Geometry -/

def θ : K := c.x.p.α - c.y.p.α

/-- Change only the first longitude. -/
def set (t : K) : Chord :=
  ⟨{ c.x with p := { c.x.p with α := t + c.y.p.α } }, c.y⟩

def sep : K := c.x.bowl.sep c.y.bowl c.θ
def span : K := c.x.bowl.span c.y.bowl
def root : K := c.x.bowl.root c.y.bowl
def Opp : Prop := c.x.bowl.Opp c.y.bowl

/-- Twice angular derivative of separation. -/
def slope : K :=
  (c.x.bowl.β + c.y.bowl.β)*K.cos (c.θ/2) +
    (c.x.bowl.τ - c.y.bowl.τ)*K.sin (c.θ/2)

def ff : K := c.x.p.f * c.y.p.f

def wt : K := c.ff * (1 - K.cos c.θ)

/-! ### Box normalizations -/

def box (F : Rad → Rad → Rad → Rad → KC) (ℓ : K) : KC :=
  (2*K.pi/ℓ)^2 • F (c.x.ket ℓ) (c.y.ket ℓ) (c.x.bra ℓ) (c.y.bra ℓ)

/-- Flat minus large mixer. -/
def flat (ℓ s : K) : KC := c.box (small_box 0 s) ℓ
def through (ℓ : K) : KC := c.box throughBox ℓ
def diag (ℓ : K) : KC := c.box diagBox ℓ

def mixPart (ℓ s : K) : KC :=
  c.flat ℓ s - c.diag ℓ

def detMass (ℓ : K) : KC := c.box (duoBox (fun p => detSq p / 2)) ℓ

/-! ### Center lead

The center lead uses the regularized circular kernels (`CLogTheory`) and
just one disruption angle. These are frozen at the patch centers. -/

def centerTrap : KC :=
  ∫ᶻ t, ∫ᶻ t',
    kip2 (c.x.std c.x.v t)
      (logTrap c.x.width c.y.width (c.x.bowl.sign * c.θ/2)
        (c.y.std c.y.u t') (c.y.std c.y.v t') (c.x.std c.x.u t))

open Classical in
def flatLead (ℓ : K) : KC :=
  flatReg (ℓ^10) ℓ c.x.bowl c.y.bowl c.θ • (c.x.stdMass * c.y.stdMass) -
    if c.Opp then (1 - K.cos c.θ) • c.centerTrap else 0

def throughLead (ℓ : K) : KC :=
  thruReg (ℓ^10) c.θ • (c.x.stdMass * c.y.stdMass)

open Classical in
/-- Permitted loss at grazing angles. -/
def flatWeight (ℓ : K) : K :=
  1 + (ℓ + |K.sin (c.θ/2)|)⁻¹ + if c.Opp then 0 else (ℓ + |c.sep|)⁻¹

def throughWeightLoss (ℓ : K) : K :=
  1 + (ℓ + |K.sin (c.θ/2)|)⁻¹ + (ℓ + |K.cos (c.θ/2)|)⁻¹

end Chord

/-! ## Mixer characteristic function -/

/-- Finite part with angular average taken first. The measure notation
here, like all angular averages, is that of `ZoomCalc`. -/
def finitePart (B : K) (f : Y → KC) : KC :=
  ∫ᶻ r in 0..B, r⁻¹ •
    ((∫ᶻ t, f (arr2 (r*K.cos t) (r*K.sin t)) ∂circleZ) - f 0)

/-- Exponential moment of a disruption coordinate. Uses slice Wigners.
The variable T paired with h is patch longitude. -/
def Dyad.moment (d : Dyad) (a b h : K) (w : Y) : KC :=
  ∫ᶻ T,
    KC.phase (h*T) *
      ∫ᶻ z, KC.phase (pairZ w (a • z.1 + b • z.2)) *
        kwig (fun y => d.u (T,y)) (fun y => d.v (T,y)) z

namespace Chord

variable (c : Chord)

/-- Disruption coefficients for `y`. -/
def posX : K := c.x.p.L.β * K.cos (c.θ/2) - c.slope/2
def posY : K := c.y.p.L.β * K.cos (c.θ/2) - c.slope/2

/-- Disruption coefficients for dual `ξ`. -/
def freqX : K := -(K.sin (c.θ/2) / c.x.p.f)
def freqY : K := K.sin (c.θ/2) / c.y.p.f

def disruptCF (v : Y) : KC :=
  c.wt • (c.x.moment c.posX c.freqX (v 0 * c.slope/2)
      (arr2 (c.x.p.L.σ * v 0) (v 1)) *
    c.y.moment c.posY c.freqY (-(v 0 * c.slope/2))
      (arr2 (-c.y.p.L.σ * v 0) (v 1)))

end Chord

/-- Fourier representation for fixed pitch.

There is a mild-band function `M` such that on multiplying by the
central phase we can integrate it in the mixer plane to recover the interaction.
The coordinate on the plane has argument the mixer azimuth and radius
`2*√(f*f')*tan(mixerAngle/2)/ℓ`. Thus part of this law is the folding
and finite-part identity for the `mixPart` convention.
-/
structure CoreLaw (r m n : ℝ) (ℓ s : K) (M : Chord → Y → KC) : Prop where
  finite_part {c : Chord} (hc : c.Good m n) :
    c.mixPart ℓ s = finitePart (2*K.sqrt c.ff/ℓ)
      (fun v => KC.phase (c.sep/ℓ * v 0) * M c v)
  mass {c : Chord} (hc : c.Good m n) :
    M c 0 = c.detMass ℓ
  band {c : Chord} (hc : c.Good m n) :
    Band (10^16*n) (M c)
  price {c : Chord} (hc : c.Good m n) :
    Price (-(10^16*n)) (M c)
  arc {c : K → Chord} (hm : Chord.Motion c (10^16*n))
      (hc : ∀ t ∈ delta, (c t).Good m n) :
    Arc (fun t => M (c t))
  lifts {c : Chord} (hc : c.Good m n) :
    Lifts (fun z : K × Y => M (c.set z.1) z.2)
  /-- Spin mismatch gain. -/
  mismatch {c : Chord} (hc : c.Good m n) (hn : ¬ c.Matched) :
    Price (8*r-10^16*n) (M c)
  /-- Change helicities. -/
  change {c : Chord} (hc : c.Good m n) (he : c.Matched) (i j : Fin 2) :
    Price (r-10^16*n) (M (c.switch i j) - M c)
  /-- At a persistent crossing, with centered dyads, the helicity change
  of the inversion-symmetric part is second order. -/
  centered {c : Chord} (hc : c.Good m n) (he : c.Matched)
      (ho : c.Opp) (hx : c.x.Centered) (hy : c.y.Centered) (i j : Fin 2) (v : Y) :
    Price (2*r-10^16*n) (M (c.switch i j) v - M c v +
      (M (c.switch i j) (-v) - M c (-v)))
  /-- Extra suppression at parallel longitude. -/
  parallel {c : Chord} (hc : c.Good m n)
      (h : Price (r-n) (K.sin (c.θ/2))) :
    Price (2*r-10^16*n) (M c)
  /-- Mixed-mass gain on small increments. -/
  two_small {c : Chord} (hc : c.Good m n) (he : c.Matched)
      (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
      {v : Y} (hv : Price (r/2) v) :
    Price (r-10^16*n) (M c v)
  /-- Disruption formula at a root, with cutoff allowed
  outside a specified band (where we do not need its precise value). -/
  root {c : Chord} (hc : c.Good m n) (he : c.Matched)
      (h : c.sep = 0) (v : Y) :
    ∃ e : K, (Price (-(10^7*m)) v → e = 1) ∧
      Price (r-10^16*n) (M c v - e • c.disruptCF v)

end Edge

open Edge

/-- Existence of the mixer representation. -/
class WarpCore : Prop where
  core [Zoom] {r m n : ℝ} {ℓ s : K} (h : EdgePitch r m n ℓ s) :
    ∃ M : Chord → Y → KC, CoreLaw r m n ℓ s M

namespace Edge

variable [Zoom]

/-! ## The kernel -/

/-- Angular mode; only the first longitude varies. -/
def flatMode (ℓ s : K) (c : Chord) (k : K) : KC :=
  modeZ (fun t => (c.set t).flat ℓ s) k

/-- Frequency-tested disruption density. -/
def Dyad.traceDensity (d : Dyad) (a b h : K) (z : Y) : KC :=
  ∫ᶻ T, KC.phase (h*T) *
    qDens a b (fun y => d.u (T,y)) (fun y => d.v (T,y)) z

namespace Chord

/-- Horizontal combination of disruptions. -/
def hor (c : Chord) (z w : Y) : K :=
  c.x.p.L.σ * z 0 - c.y.p.L.σ * w 0

/-- Evaluation against two disruption densities at chord c (to be
used at the root). -/
def probe (c : Chord) (h : K) (g : K → K → KC) : KC :=
  c.wt •
    ∫ᶻ z, ∫ᶻ w, g (c.hor z w) (z 1 + w 1) *
      c.x.traceDensity c.posX c.freqX h z *
      c.y.traceDensity c.posY c.freqY (-h) w

/-- Edge term for a high harmonic at a simple crossing. -/
def edge (c : Chord) (ℓ k : K) : KC :=
  (2*|k|)⁻¹ • (KC.phase (-(k*c.root)) *
    (c.set c.root).probe (ℓ*k) (fun x y =>
      K.exp (-(|k| * (2*ℓ/c.span) * |y|)) • KC.phase (k*(2*ℓ/c.span)*x)))

/-- Cusp term at low harmonics. -/
def cusp (c : Chord) (ℓ k : K) : KC :=
  (-(ℓ/c.span)) • (KC.phase (-(k*c.root)) *
    (c.set c.root).probe 0 (fun _ y => KC.ofK |y|))

end Chord

/-- Conclusions at an `EdgePitch`. No pose assumptions (e.g. fixed membranes)
beyond `Chord.Good`, except where explicitly indicated. -/
structure Law (r m n : ℝ) (ℓ s : K) : Prop where
  flat_price {c : Chord} (hc : c.Good m n) :
    Price (-(10^29*n)) (c.flat ℓ s)
  diag_price {c : Chord} (hc : c.Good m n) :
    Price (-(10^29*n)) (c.diag ℓ)
  through_price {c : Chord} (hc : c.Good m n) :
    Price (-(10^29*n)) (c.through ℓ)

  /-- Approximation at patch centers. -/
  flat_error {c : Chord} (hc : c.Good m n) (he : c.Matched) (hb : c.Opp → c.Cross m) :
    Price (r - 10^29*n) ((c.flatWeight ℓ)⁻¹ • (c.flat ℓ s - c.flatLead ℓ))
  through_error {c : Chord} (hc : c.Good m n) (he : c.Matched) :
    Price (r - 10^29*n)
      ((c.throughWeightLoss ℓ)⁻¹ • (c.through ℓ - c.throughLead ℓ))

  /-- Helicity sensitivity at center-symmetric dyads. -/
  flat_centered {c : Chord} (hc : c.Good m n) (he : c.Matched)
      (hx : c.x.Centered) (hy : c.y.Centered) (i j : Fin 2) :
    Price (2*r - 10^29*n)
      ((c.flatWeight ℓ)⁻¹ • ((c.switch i j).flat ℓ s - c.flat ℓ s))
  through_switch {c : Chord} (hc : c.Good m n) (he : c.Matched) (i j : Fin 2) :
    (c.switch i j).through ℓ = c.through ℓ

  flat_mismatch {c : Chord} (hc : c.Good m n) (hn : ¬ c.Matched) :
    Price (8*r - 10^29*n) (c.flat ℓ s)
  through_mismatch {c : Chord} (hc : c.Good m n) (hn : ¬ c.Matched) :
    c.through ℓ = 0

  /- Arcs: one can preserve separation (up to mild relative
  change or absolute change much smaller than ℓ) for the mix part,
  and preserve the relative angle for the other terms. -/
  mixPart_arc {c : K → Chord} (hm : Chord.Motion c (10^29*n))
      (hc : ∀ u ∈ delta, (c u).Good m n)
      (ha : ∀ u ∈ delta, High (10^29*n)
        (((c u).sep - (c 0).sep)/(ℓ + |(c 0).sep|))) :
    Arc (fun u => (c u).mixPart ℓ s)
  diag_arc {c : K → Chord} (hm : Chord.Motion c (10^29*n))
      (hc : ∀ u ∈ delta, (c u).Good m n)
      (ha : ∀ u ∈ delta, (c u).θ = (c 0).θ) :
    Arc (fun u => (c u).diag ℓ)
  through_arc {c : K → Chord} (hm : Chord.Motion c (10^29*n))
      (hc : ∀ u ∈ delta, (c u).Good m n)
      (ha : ∀ u ∈ delta, (c u).θ = (c 0).θ) :
    Arc (fun u => (c u).through ℓ)

  /- At high harmonics the sole possibly significant contribution is
  from a simple crossing between different times. -/
  high_same {c : Chord} (hc : c.Good m n) (he : c.Matched)
      (hs : c.x.p.L = c.y.p.L ∨ c.Opp)
      {k : K} (hk : IntK k) {ζ : ℝ}
      (hζ : ExactPrice (-ζ) k) (h1 : 10^30*n < ζ) (h2 : ζ ≤ r) :
    Price (3*ζ - 10^29*n) (flatMode ℓ s c k)
  high_cross {c : Chord} (hc : c.Good m n) (he : c.Matched)
      (hb : c.Cross m) (hs : Low m (c.x.p.L.τ - c.y.p.L.τ))
      {k : K} (hk : IntK k) {ζ : ℝ}
      (hζ : ExactPrice (-ζ) k) (h1 : 10^30*n < ζ) (h2 : ζ ≤ r) :
    Price (2*ζ - 10^29*n) (flatMode ℓ s c k - c.edge ℓ k)

  /-- Cusp at a simple crossing in a low harmonic.
  Used for vertical interaction. -/
  low_cross {c : Chord} (hc : c.Good m n) (he : c.Matched)
      (hb : c.Cross m) (hs : Low m (c.x.p.L.τ - c.y.p.L.τ))
      (hx : Price (r-n) c.x.mass) (hy : Price (r-n) c.y.mass)
      {k : K} (hk : IntK k) (hk' : Price (-n) k) :
    Price (3*r/2 - 10^29*n) (flatMode ℓ s c k - c.cusp ℓ k)

end Edge

class EdgeTheory : Prop where
  law [Zoom] {r m n : ℝ} {ℓ s : K} (h : EdgePitch r m n ℓ s) : Law r m n ℓ s

namespace Edge.EdgePitch
export EdgeTheory (law)
end Edge.EdgePitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

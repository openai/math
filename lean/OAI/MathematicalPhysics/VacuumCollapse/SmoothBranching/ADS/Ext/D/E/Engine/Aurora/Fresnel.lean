module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fireworks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream

/-!
# Through the actual windows

Optics for the EH engine. Local to the windows (the global responses
will go via masks). Includes calibration of G tones through these windows
and quantitative width requirements which imply the driver condition
for solver contraction.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b}

open Axis G.Head Anchor
open scoped Matrix Classical ComplexConjugate

/-! ## Socket formula -/

variable {m : Menu}

/-- G extra beyond copy fee; used in the secular window. -/
def echoG (l : Ticket m) : G.Head.Score m K :=
  l.2 - Slate.copy (receipt l.1)

section
variable (j)

/-- G tone speed in pen coordinates (with west scale α). -/
def rayFreq (α : K) (s : G.Head.Score b.page K) : K :=
  α * j.g.listen s 0

/-- Socket scalar. For extra G tones in range this is (up to a small relative error)
the reciprocal imaginary speed. In the case with no pegs and a mask playing, we use
that reciprocal exactly: it varies as inverse mask, times a fixed factor depending
just on the leading hue, west scale, and roll. -/
def juice (α : K) (s : G.Head.Score b.page K) : KC :=
  if s.pegs = ∅ then
    if s.play ∧ IntK (s.mask s.anchor) then (KC.I * rayFreq j α s)⁻¹ else 1
  else (1 + KC.I * rayFreq j α s)⁻¹

end

abbrev petalFee (b : Book) := b.f / b.page.v 242

/-! ## Pixel and carrier geometry -/

/-- Transformation law of pixels under axial shift, optionally also
negating the E code. ε is a sign: -1 if negating in the virtual case. -/
structure PixelSpin (φ : Rotate.Map) (ε : KC) (p r : Pixel KC) : Prop where
  jac : r.jac = φ.iso.mc * (p.jac.map φ.scalar)
  ijac : r.ijac = (p.ijac.map φ.scalar) * φ.iso.mcᵀ
  scale : r.scale = φ.scalar p.scale
  iscale : r.iscale = φ.scalar p.iscale
  m : r.m = p.m.map φ.scalar
  u : r.u = p.u.map φ.scalar
  p' : r.p = ε • (φ.scalar ∘ p.p)
  v : r.v = ε • (φ.scalar ∘ p.v)
  iq : r.iq = φ.scalar p.iq
  h (i) : r.h i = (p.h i).map φ.scalar
  amp : r.amp = φ.scalar p.amp
  iamp : r.iamp = φ.scalar p.iamp
  b : r.b = φ.scalar p.b
  factor : r.factor = φ.scalar p.factor
  n1 : r.n1 = ε * φ.scalar p.n1
  n2 : r.n2 = φ.scalar p.n2

variable (j)

/-- Geometry and estimates in each Penrose cell. Includes
pixel fields also for codes on which the physical pixel needn't
be meaningful (potentially singular data). -/
structure Fresnel where
  α : j.a.Cell → K
  box : ReelBox j
  pixel : j.a.Cell → Code b.page K → KV 4 → Pixel KC
  /-- Rate available after stripping also a G tone, in secular windows. -/
  spread : j.a.Cell → Ticket b.page → ℝ

def strand (c : j.a.Cell) (e : Code b.page K) (q : KV 4) :=
  (2 * K.pi)⁻¹ • pitch j c e.1 q

namespace Fresnel

variable {j} (f : Fresnel j)

def plane (c : j.a.Cell) (l : Ticket b.page) (q : KV 4) : KC :=
  KC.phase (rayFreq j (f.α c) (echoG l) * q 3)

/-- Width after stripping the plane wave of an extra G tone
(beyond the leg fee), or vanishing if the extra is out of range.
For secular only. -/
structure Annealed (c : j.a.Cell) (l : Ticket b.page) (y : KV 4 → KC) : Prop where
  mute : ¬j.g.Range b.f (echoG l) →
    ∀ ⦃q⦄, q ∈ seats j c l.1 → y (j.a.screen c q) = 0
  glaze : j.g.Range b.f (echoG l) →
    ∀ ⦃q⦄, q ∈ seats j c l.1 →
      Hol (fun z =>
        (f.plane c l z)⁻¹ * ((f.box.window c l).e z)⁻¹ * y (j.a.screen c z))
      (disc (f.spread c l) q)

/-- Secular calibration with sockets. -/
structure Tempered (c : j.a.Cell) (l : Ticket b.page) : Prop where
  spread : j.g.Range b.f (echoG l) → 0.06 * b.d ≤ f.spread c l
  plane : j.g.Range b.f (echoG l) →
    ∀ ⦃q⦄, q ∈ seats j c l.1 → ∀ v,
      (∀ z ∈ disc (f.spread c l) q, j.g.Shining (echoG l) (flight v (j.a.screen c z))) →
        Hol (fun z =>
          (f.plane c l z)⁻¹ * j.g.stream (echoG l) (flight v (j.a.screen c z)))
          (disc (f.spread c l) q)
  soft {y} : f.Annealed c l y → (f.box.window c l).Soft y
  tracks ⦃y : MF⦄ :
    Lifts y → (∀ i j, f.Annealed c l (fun X => y X i j)) →
      let w := f.box.window c l
      ∀ ⦃D⦄, D ⊆ w.S → (∀ z ∈ D, disc 0 z ⊆ D) → w.Closed D →
        ∀ ⦃p⦄, w.Weight D p y → w.Tracks D p y

/-- Regularity through shifts (pixels) and tilted weather estimates
for probes (carrier). -/
structure Turn (s : Show j) (d : SeatPoint) (c : j.a.Cell)
    (e : Code b.page K) : Prop where
  probe : s.Open d.2.2 → ∀ (r : Shear b.page),
    let E := fun t => Code.shift 0 .knot (r.bump t) e
    (∀ ⦃q⦄, q ∈ Glass.patch →
      Pixelwise (fun t => f.pixel c (E t) q) (fun g => Hol g (disc (-b.i 3) (0 : K)))) ∧
    (∀ ⦃q⦄, j.Point c d q → ∃ u,
      Weather.Tilted j.a d.2.2 (strand j c e q)
        (strand j c (E 1) q - strand j c e q) u (b.i 3))
  fuse (r : Fuse b.page) : r.Ready s → ∀ ⦃q⦄, q ∈ Glass.patch →
    Pixelwise (fun t => f.pixel c (Code.shift r.date .head (r.bump t) e) q)
      (fun g => Hol g (disc (-b.i 3) (0 : K)))

structure Appears (c : j.a.Cell) (e : Code b.page K) : Prop where
  ready (l : Ticket b.page) : l.1 = e → (plate j c).Ready (f.box.scene c l)
  speed (l : Ticket b.page) : l.1 = e →
    |(f.box.window c l).speed - reach b| ≤ b.i 22
  pixel (l : Ticket b.page) : l.1 = e → Set.EqOn (f.pixel c e)
    (f.box.window c l).pixel Glass.patch
  hol : Pixelwise (f.pixel c e) (fun g => ∀ q ∈ Glass.patch, Hol g (disc 0 q))
  price : Pixelwise (f.pixel c e) (Raw.PriceOn Glass.patch (-10^3*b.d))
  spin ⦃q⦄ : q ∈ Glass.patch → ∀ t z (φ : Rotate.Map),
    (plate j c).jac (T.Glide.slide t z q) = φ.iso.m * (plate j c).jac q →
    φ.iso.m.det = 1 →
    PixelSpin φ (if e.Single then 1 else bif φ.star then -1 else 1)
      (f.pixel c e q) (f.pixel c (bif φ.star then -e else e) (T.Glide.slide t z q))
  focus : ∃ u ∈ Set.Icc (0.98 * reach b) (1.02 * reach b),
    ∀ ⦃s : Show j⦄, s.Sound → ∀ ⦃d job y q⦄, s.Entry d c job e y → j.Point c d q →
      Weather.Focused j.a d.2.2 (strand j c e q) u
  tempered : e.Single → ∀ ⦃l : Ticket b.page⦄, CartInt l → l.1 = e → f.Tempered c l

structure Ready : Prop where
  west : Lifts f.α
  soft (c h) : f.α c * j.g.listenMask h 0 ≠ 0
  schedule : f.box.schedule.Valid
  taper : b.Taper f.box.lid
  juice (c l q) : f.box.juice c l q = Aurora.juice j (f.α c) (echoG l)
  fee : f.box.petal = petalFee b
  lifts : Pixelwise (fun p : j.a.Cell × Code b.page K × KV 4 =>
    f.pixel p.1 p.2.1 p.2.2) (fun g => LiftsOn g {p | CartInt p.2.1 ∧ p.2.2 ∈ Glass.patch})
  deck ⦃c e q q'⦄ : CartInt e → q ∈ Glass.patch → q' ∈ Glass.patch →
    j.a.screen c q = j.a.screen c q' → f.pixel c e q = f.pixel c e q'
  plate (c) : (plate j c).Ink
  appears ⦃c job e⦄ : Anchor j c job e → f.Appears c e
  turn ⦃s : Show j⦄ : s.Sound → ∀ ⦃d c job e y⦄, s.Entry d c job e y → e ≠ 0 →
    f.Turn s d c e

end Fresnel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

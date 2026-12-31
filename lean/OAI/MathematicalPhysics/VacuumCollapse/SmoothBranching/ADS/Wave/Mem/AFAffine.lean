module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Launch from a patch

See ADS hmem on optics at the membrane scale. An affine symplectic map
transports patch coordinates to twistor (= oscillator phase space)
coordinates. This is useful both for Wigner probes on the packet and
for the Fourier kernel in the small-mixer calculation of the interaction.
The finite-scale packet still has more precise (including support)
properties important for justifying the leading calculations.

* `Post.blowup`: microscopic packet in centered, unitary scaling.
* `Post.emit`: the leading model; `Post.launch` the corresponding
  canonical transformation.
* `WarpTheory`: approximation, support, regularity; reconstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc

variable [Zoom]

/-! ## Twistor graph -/

/-- Vertical angular generator on spinors in the given frame (doubled). -/
def uprightJ (r : KS3) (z : Sp) : Sp :=
  let x := spin r⁻¹ z
  spin r (arr4 (-x 1) (x 0) (-x 3) (x 2))

/-- Graph whose real-equator restriction describes the ruling. -/
def Line.graph (L : Line) (x : Sp) : Sp :=
  (L.τ/2) • x + (L.β/2) • uprightJ L.frm x

namespace Post

variable (p : Post)

def V : Sp := spin p.L.frm (lonSp p.α 0)

def W : Sp := uprightJ p.L.frm p.V

def iV : Sp := KSpin.phase (K.pi/2) p.V

def iW : Sp := KSpin.phase (K.pi/2) p.W

/-- Central position with ℓ⁻¹ factored out. -/
def Z : Sp := (2*K.sqrt p.f) • p.V

def ζ : Sp := p.L.graph p.Z

def center : Zond := (p.Z, p.ζ)

/-- Demodulated wave centered near the origin. -/
def blowup (ℓ : K) (j : Fin 2) (v : Taper) (u : Tile) (x : Sp) : KC :=
  (2*K.pi/ℓ^2) • (KC.phase (-(p.L.τ*p.f/ℓ^2 + pairZ p.ζ x / ℓ)) *
    p.shot ℓ j 0 v u (ℓ⁻¹ • p.Z + x))

/-! ## Leading emission

Rotate position into the `V,W,iV,iW` frame. Use linearized polar coordinates,
the linearization at the post of
* E = f/ℓ² + e/ℓ,
* longitude α + ℓ d,
* fiber angle ℓ s,
* vertical coordinate ℓ b.
-/

def axis (v w iv iw : K) : Sp :=
  v • p.V + w • p.W + iv • p.iV + iw • p.iW

def point (e d s b : K) : Sp :=
  let c := K.sqrt p.f
  p.axis (e/c) (c*d) (2*c*s) (c*b)

def energy (x : Sp) : K := pairZ x p.V * K.sqrt p.f

def azimuth (x : Sp) : K := pairZ x p.W / K.sqrt p.f

def roll (x : Sp) : K := pairZ x p.iV / (2*K.sqrt p.f)

def slope (x : Sp) : K := pairZ x p.iW / K.sqrt p.f

/-- Extract the energy component by a partial Fourier transform.
The shear comes from holding *physical* longitude fixed. -/
def spect (u : Tile) (d e b : K) : KC :=
  fourierZ (fun a => u (d+p.L.σ*a,arr2 a b)) (|p.L.β| * e)

def emit (v : Taper) (u : Tile) (x : Sp) : KC :=
  let e := p.energy x
  let d := p.azimuth x
  let s := p.roll x
  let b := p.slope x
  let phase := KC.phase (p.L.τ * erg x - p.L.β*e*d/2 + p.g*s*b)
  K.sqrt (|p.L.β| / (2*p.f)) • (phase * v s * p.spect u d e b)

/-- First helicity-odd correction is `I*ℓ*winding j` times this. -/
def oddEmit (v : Taper) (u : Tile) (x : Sp) : KC :=
  p.roll x • p.emit v u x

end Post

/-- Patch positions: roll `s`, sheared longitude `t`, transverse `y=(a,b)`,
or dually `ν,k,ξ`. -/
abbrev PatchPos := K × PatchDom

abbrev PatchPS := PatchPos × PatchPos

/-- Canonical identifications, patch to centered oscillator variables. -/
def Post.launch (p : Post) (h : PatchPS) : Zond :=
  let s := h.1.1
  let t := h.1.2.1
  let y := h.1.2.2
  let ν := h.2.1
  let k := h.2.2.1
  let ξ := h.2.2.2
  let σ := p.L.σ
  let R := |p.L.β|
  let c := K.sqrt p.f
  let x := p.point ((ξ 0 + σ*k)/R) (t-σ*y 0) s (y 1)
  let o := p.axis (-(R*y 0*c)) (-(σ*ξ 0)/c) ((ν+2*p.g*y 1)/(2*c)) (ξ 1 / c)
  (x, p.L.graph x + o)

/-! ## Warp API -/

/-- Headroom for affine patch estimates. -/
structure WarpPitch (r m : ℝ) (ℓ : K) : Prop extends Pitch r m ℓ where
  room : 10^6*m < r

/-- The post moves little along the arc. -/
structure Post.Move (p : K → Post) (c : ℝ) : Prop where
  arc : Arc p
  frm : ∀ t ∈ delta, High c ((p t).L.frm.val - (p 0).L.frm.val)
  time : ∀ t ∈ delta, High c ((p t).L.τ - (p 0).L.τ)
  radius : ∀ t ∈ delta, High c ((p t).L.β - (p 0).L.β)
  angle : ∀ t ∈ delta, High c ((p t).α - (p 0).α)
  freq : ∀ t ∈ delta, High c ((p t).f - (p 0).f)

/-- Linear geometry. -/
structure Post.LA (m : ℝ) (p : Post) : Prop where
  pairZ_axis (a b c d e f g h : K) :
    pairZ (p.axis a b c d) (p.axis e f g h) = a*e+b*f+c*g+d*h
  point_project (x : Sp) :
    p.point (p.energy x) (p.azimuth x) (p.roll x) (p.slope x) = x
  project_point (e d s b : K) :
    let x := p.point e d s b
    p.energy x = e ∧ p.azimuth x = d ∧ p.roll x = s ∧ p.slope x = b
  linear : IsLinearMap K p.launch
  psPair_launch (x y : PatchPS) : psPair (p.launch x) (p.launch y) = psPair x y
  bijective : Function.Bijective p.launch
  price_center : Price (-2*m) p.center
  price {c : ℝ} {x : PatchPS} : Price c x → Price (c-10*m) (p.launch x)
  price_of {c : ℝ} {x : PatchPS} : Price c (p.launch x) → Price (c-10*m) x
  integral {f : Zond → KC} : IntegrableZ f volumeZ →
    (∫ᶻ x, f (p.launch x)) = ∫ᶻ z, f z
  kwig_emit {v₁ v₂ : Taper} {u₁ u₂ : Tile} :
    SoftZ v₁ → SoftZ v₂ → SoftZ u₁ → SoftZ u₂ → ∀ x : PatchPS,
    kwig (p.emit v₁ u₁) (p.emit v₂ u₂) (p.launch x) =
      kwig v₁ v₂ (x.1.1, x.2.1) * kwig u₁ u₂ (x.1.2, x.2.2)

/-- Properties of a ray. -/
structure Post.RayLaw (r m : ℝ) (ℓ : K) (p : Post) (j : Fin 2) (u : Tile) : Prop where
  band : Band (r+10000*m) (p.ray ℓ j u)
  price {a : ℝ} : Price a u → Price (a+2*r-10000*m) (p.ray ℓ j u)
  phase (θ : K) (z : Sp) :
    p.ray ℓ j u (KSpin.phase θ z) = KC.phase (winding j * θ) * p.ray ℓ j u z
  shift (δ : K) (z : Sp) :
    ({ p with α := p.α + δ } : Post).ray ℓ j u
      (spin (p.L.frm * KS3.az δ * p.L.frm⁻¹) z) = p.ray ℓ j u z
  helicity (j' : Fin 2) (z : Sp) :
    p.ray ℓ j u z = KC.phase ((winding j - winding j') * eyeAngle p.L.frm p.α z) * p.ray ℓ j' u z

/-- The phase-fiber-localized wave. -/
structure Post.ShotLaw (r m : ℝ) (ℓ : K) (p : Post) (j : Fin 2) (v : Taper) (u : Tile) :
    Prop where
  band (θ : K) : Band (r+10000*m) (p.shot ℓ j θ v u)
  phase (δ θ : K) (z : Sp) :
    p.shot ℓ j (θ+δ) v u (KSpin.phase δ z) =
      KC.phase (winding j * δ) * p.shot ℓ j θ v u z
  shift (δ θ : K) (z : Sp) :
    ({ p with α := p.α + δ } : Post).shot ℓ j θ v u
      (spin (p.L.frm * KS3.az δ * p.L.frm⁻¹) z) = p.shot ℓ j θ v u z
  avg (z : Sp) :
    (∫ᶻ θ, p.shot ℓ j θ v u z ∂circleZ) =
      (ℓ/(2*K.pi)) • (integralZ volumeZ v * p.ray ℓ j u z)
  kwin_ne {θ : K} {z : Zond} :
    kwin kVac (p.shot ℓ j θ v u) z ≠ 0 →
    Price (-10000*m) (z - ℓ⁻¹ • (KSpin.phase θ p.Z, KSpin.phase θ p.ζ))
  band_blowup : Band (10000*m) (p.blowup ℓ j v u)
  band_emit : Band (10000*m) (p.emit v u)
  price_emit {a b : ℝ} :
    Price a v → Price b u → Price (a+b-10000*m) (p.emit v u)
  approx {a b : ℝ} :
    Price a v → Price b u →
    Price (a+b+r-10000*m) (p.blowup ℓ j v u - p.emit v u)
  odd {a b : ℝ} :
    Price a v → Price b u → ∀ j' : Fin 2, Price (a+b+2*r-10000*m)
      (p.blowup ℓ j v u - p.blowup ℓ j' v u -
        (ℓ * (winding j - winding j')) • KC.I • p.oddEmit v u)

/-- A slot at the global scale. -/
structure Leaf.SlotLaw (m : ℝ) (ℓ : K) (x : Leaf) (c : Taper) : Prop where
  band_tile (α : K) : Band (100*m) (x.tile ℓ α c)
  transverse (α t : K) : Band m (fun y => x.tile ℓ α c (t,y))
  price_tile {a b : ℝ} :
    Price a c → Price b x.U → ∀ α, Price (a+b) (x.tile ℓ α c)
  lifts_tile : Lifts (fun h : K × PatchDom => x.tile ℓ h.1 c h.2)
  lifts_slot : Lifts (fun h : K × Sp => x.slot ℓ h.1 c h.2)
  avg (z : Sp) :
    (∫ᶻ α, x.slot ℓ α c z ∂circleZ) =
      (ℓ/(2*K.pi)) • (integralZ volumeZ c * x.signal ℓ z)
  blur {b : K} :
    Price (-m) b → ∀ α z,
    (∫ᶻ t in (-b)..b, x.slot ℓ (α+ℓ*t) c z) = x.slot ℓ α (broaden b c) z

/-- A slice. -/
structure Leaf.SliceLaw (m : ℝ) (ℓ : K) (x : Leaf) (c v : Taper) : Prop where
  lifts : Lifts (fun h : K × K × Sp => x.slice ℓ h.1 h.2.1 c v h.2.2)
  deck (α θ : K) {k : K} : IntK k →
    x.slice ℓ (α+2*K.pi*k) (θ+K.pi*k) c v = x.slice ℓ α θ c v
  periodic (α : K) : PeriodicAngle (fun θ => x.slice ℓ α θ c v)
  blur {b : K} : Price (-m) b → ∀ α θ z,
    (∫ᶻ t in (-b)..b, ∫ᶻ s in (-b)..b, x.slice ℓ (α+ℓ*t) (θ+ℓ*s) c v z) =
      x.slice ℓ α θ (broaden b c) (broaden b v) z

/-- Affine results at a given pitch. -/
structure WarpLaw (r m : ℝ) (ℓ : K) : Prop where
  ray {p : Post} (hp : p.Mild m) (j : Fin 2) {u : Tile} (hu : Band m u) :
    p.RayLaw r m ℓ j u
  shot {p : Post} (hp : p.Mild m) (j : Fin 2) {v : Taper} (hv : Band m v)
      {u : Tile} (hu : Band m u) : p.ShotLaw r m ℓ j v u
  near_eye {p : Post} (hp : p.Mild m) {z : Sp}
      (hz : Price (-m) (z - ℓ⁻¹ • p.Z)) :
    Price (r-100*m) (wrapAngle (eyeAngle p.L.frm p.α z))
  kwig_blowup {p : Post} (hp : p.Mild m) (j i : Fin 2)
      {v w : Taper} (hv : Band m v) (hw : Band m w)
      {u t : Tile} (hu : Band m u) (ht : Band m t) (x : Zond) :
    kwig (p.blowup ℓ j v u) (p.blowup ℓ i w t) x =
      (2*K.pi/ℓ^2)^2 • kwig (p.shot ℓ j 0 v u) (p.shot ℓ i 0 w t) (ℓ⁻¹ • p.center + x)
  arc_blowup {p : K → Post} (hp : Post.Move p (10000*m))
      (hp' : ∀ t ∈ delta, (p t).Mild m) (j : Fin 2)
      {v : K → Taper} (hv : Arc v) (hv' : ∀ t ∈ delta, Band m (v t))
      {u : K → Tile} (hu : Arc u) (hu' : ∀ t ∈ delta, Band m (u t)) :
    Arc (fun t => (p t).blowup ℓ j (v t) (u t))
  arc_emit {p : K → Post} (hp : Post.Move p (10000*m))
      (hp' : ∀ t ∈ delta, (p t).Mild m)
      {v : K → Taper} (hv : Arc v) (hv' : ∀ t ∈ delta, Band m (v t))
      {u : K → Tile} (hu : Arc u) (hu' : ∀ t ∈ delta, Band m (u t)) :
    Arc (fun t => (p t).emit (v t) (u t))
  lifts_ray {A R : Type} [Reps A R] {s : Set A}
      {p : A → Post} (hp : LiftsOn p s) (hp' : ∀ t ∈ s, (p t).Mild m) (j : Fin 2)
      {u : A → Tile} (hu : LiftsOn (Function.uncurry u) (s ×ˢ Set.univ))
      (hu' : ∀ t ∈ s, Band m (u t)) :
    LiftsOn (fun h => (p h.1).ray ℓ j (u h.1) h.2) (s ×ˢ Set.univ)
  lifts_shot {A R : Type} [Reps A R] {s : Set A}
      {p : A → Post} (hp : LiftsOn p s) (hp' : ∀ t ∈ s, (p t).Mild m) (j : Fin 2)
      {θ : A → K} (hθ : LiftsOn θ s)
      {v : A → Taper} (hv : LiftsOn (Function.uncurry v) (s ×ˢ Set.univ))
      (hv' : ∀ t ∈ s, Band m (v t))
      {u : A → Tile} (hu : LiftsOn (Function.uncurry u) (s ×ˢ Set.univ))
      (hu' : ∀ t ∈ s, Band m (u t)) :
    LiftsOn (fun h => (p h.1).shot ℓ j (θ h.1) (v h.1) (u h.1) h.2) (s ×ˢ Set.univ)
  lifts_emit {A R : Type} [Reps A R] {s : Set A}
      {p : A → Post} (hp : LiftsOn p s) (hp' : ∀ t ∈ s, (p t).Mild m)
      {v : A → Taper} (hv : LiftsOn (Function.uncurry v) (s ×ˢ Set.univ))
      (hv' : ∀ t ∈ s, Band m (v t))
      {u : A → Tile} (hu : LiftsOn (Function.uncurry u) (s ×ˢ Set.univ))
      (hu' : ∀ t ∈ s, Band m (u t)) :
    LiftsOn (fun h => (p h.1).emit (v h.1) (u h.1) h.2) (s ×ˢ Set.univ)
  ray_integral {p : Post} (hp : p.Mild m) (j : Fin 2)
      {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite]
      {u : A → Tile} (hu : LiftsOn (Function.uncurry u) (μ.set ×ˢ Set.univ))
      (hu' : ∀ t ∈ μ.set, Band m (u t)) (z : Sp) :
    p.ray ℓ j (fun x => ∫ᶻ t, u t x ∂μ) z = ∫ᶻ t, p.ray ℓ j (u t) z ∂μ

/-- Assembly contract. -/
class WarpTheory : Prop where
  la : ∀ [Zoom] {m : ℝ}, 0 ≤ m → ∀ {p : Post}, p.Mild m → p.LA m
  law : ∀ [Zoom] {r m : ℝ} {ℓ : K}, WarpPitch r m ℓ → WarpLaw r m ℓ
  slot : ∀ [Zoom] {r m : ℝ} {ℓ : K}, Pitch r m ℓ → 10^9*m < r →
    ∀ {x : Leaf}, x.Mild r m ℓ → ∀ {c : Taper}, Band m c → x.SlotLaw m ℓ c
  slice : ∀ [Zoom] {r m : ℝ} {ℓ : K}, Pitch r m ℓ → 10^9*m < r →
    ∀ {x : Leaf}, x.Mild r m ℓ → ∀ {c v : Taper}, Band m c → Band m v → x.SliceLaw m ℓ c v

namespace WarpPitch
export WarpTheory (law)
end WarpPitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

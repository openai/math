module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoBooth

/-!
# Exterior optical legacy

We carry the photon normalizer from the global construction back
to the compact iteration. Anchor normal form for ADS `roptic`.
Here in chamber polar variables. Use a homogeneous base change
(going *from* toric variables *to* physical), rather than another
mixed generating function. We keep it on an annulus and only
use homogeneity within that annulus.

We describe:

* the law `Lens` and its canonical and jet conditions;
* a raw representative (`Legacy`) and stationary baseline;
* properties of the models (`Port.OpticSafe`) used in early and
  late stages, including a sharp description near the screening
  inclination and a gap between the crossing radii;
* `Legacy.Begin` and `Stable`, the two main exports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra AxK ZoomCalc G
open scoped ContDiff

set_option genSizeOf false
set_option genInjectivity false

/-- Input to both functions includes time (compact chamber time).
Output of `base` is a primitive shift (scalar, `σ`) and a physical
polar phase point. Input is the toric target time-point-momentum.
Frequency law takes time and toric inclination. -/
structure Lens (R : Type) where
  base : TS R → TS R
  freq : R × R → R

section
variable [Zoom]

def weight : K := (K.sqrt 27)⁻¹

namespace Lens

variable (b : Lens K)

def x (z : TS K) : KV 3 := (b.base z).2.1
def mom (z : TS K) : KV 3 := (b.base z).2.2
def sigma (z : TS K) : K := (b.base z).1
def shift (z : TS K) : TS K := b.base z - (0, z.2)
def speed (q : K × K) : K := -difZ b.freq q (0, 1)
def ham (z : TS K) : K := z.I * b.freq (z.1, z.c)

def X (z : TS K) : TS K :=
  let h := gradTS b.ham z
  (1, h.2.2, -h.2.1)

def transport (u : TS K → K) (z : TS K) : K :=
  difZ u z (b.X z)

/-- The metric `g` here is in polar coordinates. -/
def defect (g : Pot) (z : TS K) : K :=
  OpticK.root (g (ktx z.1 (b.x z))) (b.mom z) - b.sigma z - b.ham z

def Contact (z : TS K) : Prop :=
  ∀ v, b.mom z ⬝ᵥ difZ b.x z v = z.2.2 ⬝ᵥ v.2.1 + b.sigma z * v.1

/-- Base-change motions by time and longitude. -/
def send (z : TS K) (t φ : K) : TS K :=
  (z.1 + t, z.2.1 + vec3 φ 0 0, z.2.2)

end Lens

/-- Normal tangent of components `(u,v)` in radial position and momentum. -/
def normal (u v : K) : TS K :=
  (0, vec3 0 u 0, vec3 0 v 0)
end

class Legacy [Request] [Design] [Block] where
  /-- Persistent real data; raw regularity specifically for frequency law. -/
  lens : Hy (Lens ℝ)
  /-- Center phases for the favorable split (slow time and longitude). -/
  patch : Hy (ℝ × ℝ)
  /-- Stationary comparison legacy. -/
  static : Lens K
  /-- Comparison metric (polar). -/
  clear : Pot

variable [Request] [Design] [Block]

section
variable [Zoom]

namespace Port
variable (p : Port)

def tube : Set (TS K) :=
  {z | z.I ∈ Set.Icc 0.001 1000 ∧ 0.08 ≤ z.c ∧ |z.2.1 2| ≤ 1.53 ∧
    |z.2.1 1 - 3| ≤ 0.0001 * p.s ∧ |z.2.2 1| ≤ 0.0001 * p.s * z.I}

def freqDom : Set (K × K) := {q | q.2 ∈ Set.Icc 0.08 (1 + 0.01 * p.gap^2)}

open Classical in
/-- Width price (pay twice towards the cap). -/
def fee (c : K) : ℝ := if c ≤ 0.26 then p.w else 2 * p.w

def arcFoot : Set (TS K) :=
  {z | z ∈ p.tube ∧ z.foot = z ∧ z.c ∈ Set.Icc 0.239 0.241}

def edge : K := 0.24 - p.pow (ADS.s 270)
end Port

namespace Lens
variable [Bell] [AlmanacTables]

structure Worthy (b : Lens K) (p : Port) : Prop where
  freq_lifts : LiftsOn b.freq p.freqDom
  freq_hol : ∀ z ∈ p.freqDom,
    Hol (fun q : (K × K) × K => b.freq (q.1.1 + q.2 / p.slow, q.1.2))
      (disc (p.fee z.2) z ×ˢ disc p.delay 0)
  freq_close : ∀ z ∈ p.freqDom,
    |b.freq z - weight| + |b.speed z| ≤ p.pow (s 259)
  freq_time : ∀ z ∈ p.freqDom, ∀ t, p.Time t → b.freq (z.1 + t, z.2) = b.freq z
  twist : ∀ z ∈ p.freqDom, z.2 ∈ Set.Icc 0.239 0.241 →
    b.speed z ∈ Set.Icc (p.s / 1000) p.s ∧
    -difZ b.speed z (0, 1) ∈ Set.Icc (p.s^2 / 1000) (p.s^2)
  lifts : LiftsOn b.base p.tube
  hol : ∀ z ∈ p.tube,
    Hol (fun q : TS K × K × K => b.base (send q.1 (q.2.2 / p.slow) q.2.1))
      (disc (p.fee z.c) z ×ˢ (disc p.azimuth 0 ×ˢ disc p.delay 0))
  contact : ∀ z ∈ p.tube, b.Contact z
  periods : ∀ z ∈ p.tube, ∀ t i, p.Time t → IntK i →
    b.shift (send z t (2 * K.pi * i)) = b.shift z
  hom : ∀ z ∈ p.tube, ∀ k : K, 0 < k → (z.1, z.2.1, k • z.2.2) ∈ p.tube →
    b.base (z.1, z.2.1, k • z.2.2) = (k * b.sigma z, b.x z, k • b.mom z)
  close : ∀ z ∈ p.tube, Cart.size (b.shift z) ≤ p.pow (s 370)
  close_dif : ∀ z ∈ p.tube, ∀ v, Cart.size v ≤ 1 →
    Cart.size (difZ b.shift z v) ≤ p.pow (s 259)
  /-- Kerr leading radial shift and radial momentum change to better than
  the screen scale. -/
  radial : ∀ z ∈ p.tube,
    |b.x z 1 - z.2.1 1 - p.s * z.c| + |b.mom z 1 - z.2.2 1| ≤ p.s * p.pow (s 290)

/-- Jet equality at the photon sphere and normal Hessian (in the
polar metric `g`). -/
structure Charted (b : Lens K) (p : Port) (g : Pot) (minIncl : K) : Prop where
  jet : ∀ z ∈ p.tube, minIncl ≤ z.c → z.foot = z →
    b.defect g z = 0 ∧ ∀ v, difZ (b.defect g) z v = 0
  normal_hessian : ∀ z ∈ p.tube, minIncl ≤ z.c → z.foot = z →
    ∀ a c a' c' : K, |a| ≤ 1 → |c| ≤ 1 → |a'| ≤ 1 → |c'| ≤ 1 →
      |difZ (fun y => difZ (b.defect g) y (normal a c)) z (normal a' c') -
        weight * (-z.I * a * a' / 3 + 3 * c * c' / z.I)| ≤ p.pow (s 258)

end Lens

variable [Legacy]

namespace Port

variable (p : Port)

def patch : K × K := ofZ _ (p.atWorld Legacy.patch)

def lens : Lens K where
  base := shadowZ _ _ (p.atWorld Legacy.lens.base)
  freq := shadowZ _ _ (p.atWorld Legacy.lens.freq)

def R (z : TS K) : K := (p.lens.x z 1 - 3) / p.s

def Equator (z : TS K) : Prop := p.lens.x z 2 = 0

def Pair (u v : TS K) : Prop :=
  u ∈ p.arcFoot ∧ v ∈ p.arcFoot ∧ p.Equator u ∧ p.Equator v ∧
  u.I = 1 ∧ v.I = 1 ∧ 0 < u.2.2 2 ∧ v.2.2 2 < 0 ∧
  u.c = v.c ∧ u.1 = v.1 ∧ p.lens.x u 0 = p.lens.x v 0

variable [Bell] [AlmanacTables] [Morn] [Shed]

def Favorable (z : TS K) : Prop :=
  1 - 0.00000001 ≤ K.cos (p.lens.x z 0 - p.patch.2) ∧
  1 - p.pow (ADS.s 351) ≤ K.cos (p.slow * z.1 - p.patch.1)

structure OpticSafe : Prop where
  worthy : p.lens.Worthy p
  charted : p.lens.Charted p (chart polar p.shed) p.edge
  base_model : ModelsOn p.lens.base (p.atWorld Legacy.lens.base) p.tube
  freq_model : ModelsOn p.lens.freq (p.atWorld Legacy.lens.freq) p.freqDom
  freq_tame : TameZ (p.atWorld Legacy.lens.freq) p.freqDom
  patch_read : Reads p.patch (p.atWorld Legacy.patch)
  patch_bound : Cart.size p.patch ≤ 10
  freq_variation : ∀ z ∈ p.freqDom,
    |p.lens.freq z - p.lens.freq (0, z.2)| ≤ p.pow (1.9 * ADS.s 800)
  variation : ∀ z ∈ p.tube, ∀ t φ,
    Cart.size (p.lens.shift (Lens.send z t φ) - p.lens.shift z) ≤ p.pow (1.9 * ADS.s 800)
  freq_low : ∀ z ∈ p.freqDom, z.2 ≤ 0.11 → p.lens.freq z = p.lens.freq (0, z.2)
  low : ∀ z ∈ p.tube, z.c ≤ 0.11 → ∀ t φ,
    p.lens.shift (Lens.send z t φ) = p.lens.shift z
  drift : ∀ z ∈ p.arcFoot,
    |difZ p.R z (1, 0, 0)| + |difZ p.R z (0, vec3 1 0 0, 0)| ≤ p.pow (1.9 * ADS.s 800)
  first : ∀ z ∈ p.arcFoot, ∀ v, Cart.size v ≤ 1 → v.2.1 1 = 0 → v.2.2 1 = 0 →
    |difZ (fun q => p.R q - q.c) z v| ≤ p.pow (ADS.s 290)
  second : ∀ z ∈ p.arcFoot,
    |p.lens.transport (p.lens.transport p.R) z| ≤ p.pow (ADS.s 290)
  crossing : ∀ z ∈ p.arcFoot, p.Equator z →
    |p.lens.transport p.R z| ≤ p.pow (1.9 * ADS.s 800)
  split : ∀ u v, p.Pair u v → |p.R u - p.R v| ≤ p.cutgap
  gap_sign : ∀ u v, p.Pair u v → p.Favorable u → p.R u + 0.0001 * p.cutgap < p.R v

end Port
end

variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

namespace Legacy

/-- Real frequency twist near screening. -/
structure RealTwist [UIdx] : Prop where
  smooth : ∀ c ∈ Set.Icc (0.239 : ℝ) 0.241, ∀ t, ContDiffAt ℝ ∞ lens.freq (t, c)
  periodic : ∀ c ∈ Set.Icc (0.239 : ℝ) 0.241, ∀ t, lens.freq (t + period, c) = lens.freq (t, c)
  bounds : ∀ c ∈ Set.Icc (0.239 : ℝ) 0.241, ∀ t,
    let f := fun z => lens.freq (t, z)
    f c ∈ Set.Icc 0.1 0.3 ∧
    -deriv f c ∈ Set.Icc (photonWidth / 1000) photonWidth ∧
    deriv (deriv f) c ∈ Set.Icc (photonWidth ^ 2 / 1000) (photonWidth ^ 2)

/-- Domain for polar stationary continuation metric. -/
def day : Set (KV 4) :=
  {q | |q 3| ≤ 1.54 ∧ (q 2 - 3) / T.sZ ∈ Set.Icc 0.05 1.05}

class Begin : Prop where
  real : Ev RealTwist
  safe : standard.OpticSafe
  worthy : static.Worthy standard
  charted : static.Charted standard clear 0.08
  freq : ∀ z ∈ standard.freqDom,
    static.freq z = static.freq (0, z.2) ∧ Price (0.69 * s 800) (standard.lens.freq z - static.freq z)
  base : ∀ z ∈ standard.tube,
    (∀ t φ, static.shift (Lens.send z t φ) = static.shift z) ∧
    Price (0.69 * s 800) (standard.lens.base z - static.base z)
  lifts : LiftsOn clear day
  hol : ∀ q ∈ day, Hol clear (disc width q)
  symm : ∀ q ∈ day, (clear q).IsSymm
  static_clear : ∀ q ∈ day, ∀ t φ, clear (vec4 t φ (q 2) (q 3)) = clear q
  continuation : ∀ q ∈ day,
    Price (Morn.toll - 10 * width) (clear q - chart polar Morn.early q)

end Legacy

open Stage Desk in
/-- At a main-lane step we may still rely on the same legacy. -/
class Stable [Forecast] [Script] : Prop where
  safe [Zoom] [Desk] [Compact] [Scenario] : Scenario.lane = .main → scenario.Safe
  optic [Zoom] [Desk] [Compact] [Scenario] : Scenario.lane = .main → scenario.OpticSafe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

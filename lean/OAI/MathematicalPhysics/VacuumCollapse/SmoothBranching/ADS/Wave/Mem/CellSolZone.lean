module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolScene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle

/-!
# Flat-action contribution on profile paths

Reflecting proof (ADS hcell).
Contract for turning the finer analysis of matrix elements of
the flat and through kernels into pointwise estimates on their
contributions to the equations.

* `Zone`: geometry of a profile path (depending on parameter `t`)
  as seen by this analysis. Each relevant lane (word label) contributes
  data for the packet path in its two helicities; some lanes are singled
  out as carriers. A `Scene` records the sampling regime.
* `Zone.Play`: hypotheses and calibration of the interaction currents.
  We use physical amplitude coordinates. For carriers there is also
  the beat, from variation of the stamp with respect to angular frequency.
* `VolleyTheory`: the estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack

/-! ## Geometry -/

namespace Zone

variable [Zoom]

/-- Scale parameters. -/
structure Belt where
  ℓ : K
  r : ℝ
  m : ℝ
  H : ℝ
  D : ℝ
  margin : Margin r m ℓ
  ledger :
    0.999 ≤ r ∧ r ≤ 1.001 ∧
    0 ≤ m ∧ 1000 * m ≤ floss m ∧ 1000 * floss m ≤ H ∧
    0 < H ∧ 10000 * H ≤ D ∧ D ≤ r

/-- Allowed estimation loss. -/
abbrev Belt.fee (b : Belt) := 10 * floss b.m

open Classical in
/-- Harmonic lanes (not stars) carry amplitudes that are already small. -/
def Belt.weight (b : Belt) (star : Prop) :=
  if star then 0 else 2 * b.r - b.H

abbrev Belt.Web (b : Belt) := Mem.Web (A := KC) (b.r + b.m) b.m b.m

/-- Data at one label. -/
structure Lane where
  /-- Band parameters. -/
  p : ℝ
  q : ℝ
  s : ℝ
  /-- Lines along the path. -/
  L : K → Line
  /-- Angular frequencies and amplitudes in each helicity. -/
  g : Fin 2 → K → K → K
  U : Fin 2 → K → Pattern KC
  /-- Common frequency (can be used to share stamps). -/
  common : K → K → K
  /-- Physical current, exact and leading. -/
  Z : Fin 2 → K → Pattern KC
  Z₀ : Fin 2 → K → Pattern KC
  /-- Beat scalar, exact and leading. Only needed for stars. -/
  B : Fin 2 → K → K → K
  B₀ : Fin 2 → K → K → K

namespace Lane
variable (x : Lane)

abbrev Web := Mem.Web (A := KC) x.p x.q x.s

/-- One-helicity packet. -/
def leaf (j : Fin 2) (t : K) : Leaf :=
  ⟨x.L t, j, x.g j t, x.U j t⟩

/-- Packet pair with a bra-slot tester. -/
def wing (j : Fin 2) (t : K) (v : Pattern KC) : Wing :=
  ⟨x.L t, x.g j t, j, j, x.U j t, v⟩

/-- Change of envelope to use a common frequency. -/
def fuse (ℓ : K) (j : Fin 2) (t : K) : K → KC :=
  stamp ℓ (x.g j t - x.common t)

def E (j : Fin 2) (t : K) := x.Z j t - x.Z₀ j t

def mError (j : Fin 2) (t ψ : K) : K :=
  (kip2 (x.U j t ψ) (x.E j t ψ)).re

def bError (j : Fin 2) (t : K) := x.B j t - x.B₀ j t

/-- Frequencies and amplitudes independent of longitude,
with no need to change stamps. -/
def Round (t : K) : Prop :=
  ∀ j, x.g j t = x.common t ∧
    ∀ ψ, x.g j t ψ = x.g j t 0 ∧ x.U j t ψ = x.U j t 0

/-- Lines don't move along the path. -/
def Fixed : Prop :=
  ∀ t ∈ delta, x.L t = x.L 0
end Lane

/-- For analytic continuation when the fuse is used: in the twin
regime we need a slightly smaller disc. -/
def focus : Scene → K
  | .whole => 1
  | .twin .. => mon 0.01

/-- Motion of a frequency on a line. -/
structure Gliding (b : Belt) (L : K → Line) (g : K → K → K) : Prop where
  track {t} : t ∈ delta → MildStamp b.r b.m b.ℓ (L t) (g t)
  glides : Glides (floss b.m) (fun t => ⟨L t, 0, g t, 0⟩)

/-- Conditions on a lane, throughout the path. -/
structure Orbit (b : Belt) (S : Scene) (star : Prop) (x : Lane) : Prop where
  widths : b.r ≤ x.p ∧ x.p ≤ b.r + b.m ∧
    0 ≤ x.q ∧ x.q ≤ b.m ∧ -b.m ≤ x.s ∧ x.s ≤ b.m
  g (j) : Gliding b x.L (x.g j)
  arc_U (j) : Arc (x.U j)
  web {t} : t ∈ delta → ∀ j, x.Web (x.U j t)
  price {t} : t ∈ delta → ∀ j, Price (b.weight star) (x.U j t)
  stroll {t} : star → t ∈ delta → ∀ j, Stroll (-b.m) (x.U j t)
  common : Gliding b x.L x.common
  delta_g {t} : t ∈ delta → ∀ j, Price 1.8 (x.g j t - x.common t) ∧
    integralZ circleZ (x.g j t - x.common t) = 0
  fuse {t} : t ∈ delta → ∀ j, Ribbon (b.r + b.m) (x.fuse b.ℓ j t)
  arc_fuse (j) : Arc (fun t => x.fuse b.ℓ j (focus S * t))
  /-- Close (up to sign) to a common amplitude of definite parity. -/
  mirror {t} : star → t ∈ delta →
    ∃ v, b.Web v ∧ Price 0 v ∧
      (∃ s : KC, (s = 1 ∨ s = -1) ∧ ∀ ψ y, v ψ (-y) = s * v ψ y) ∧
      (∀ j, ∃ s : KC, (s = 1 ∨ s = -1) ∧ Price (b.D - 1.5 * b.H) (x.U j t - s • v))

/-- Conclusions for a lane. -/
structure Reach (b : Belt) (S : Scene) (star : Prop) (x : Lane) : Prop where
  lead (j) : S.Mark (b.weight star - b.fee) (x.Z₀ j)
  amp (j) : S.Mark (b.weight star + b.r - b.fee) (x.E j)
  beat : star → ∀ j, S.Mark (b.r - b.fee) (x.bError j)
  quick : star → ∀ j, S.Quick (b.r - b.fee) (x.E j)
  quick_beat : star → ∀ j, S.Quick (b.r - b.fee) (x.bError j)
  spin : star →
    S.Mark (b.r + b.D - 3 * b.H) (fun t => x.mError 1 t - x.mError 0 t)

/-! ## Tests -/

/-- Complex pairing, integrated over longitude. -/
def circleIP (u v : Pattern KC) : KC :=
  ∫ᶻ ψ, kip2 (u ψ) (v ψ) ∂circleZ

/-- Variation from the stamp, applied to an envelope, for mean-zero
frequency variation. -/
def twist (ℓ : K) (h : K → K) (u : Pattern KC) : Pattern KC :=
  fun ψ => (saw h ψ / ℓ ^ 2) • KC.I • u ψ

/-- Net leading matrix element. -/
def bill (ℓ : K) (x : Fold) :=
  x.table .flat ℓ - x.table .through ℓ

/-- Calibration for beat. `value h a` is the leading self-pairing
with target frequency varied along h by a parameter a. -/
structure BeatTest (b : Belt) (x : Lane) (j : Fin 2) (t : K)
    (value : (K → K) → K → K) : Prop where
  exact : Ribbon x.p (x.B j t)
  leading : Ribbon x.p (x.B₀ j t)
  mean : integralZ circleZ (x.bError j t) = 0
  test {h} : Ribbon x.p h → integralZ circleZ h = 0 →
    tap h (x.B j t) = 2 * (circleIP (twist b.ℓ h (x.U j t)) (x.Z j t)).re ∧
    HasDifZ (value h) 0 1 (tap h (x.B₀ j t))

/-- Calibration for amplitude against a current `J` in radiation variables,
and its leading approximation `due` (giving the test value). -/
structure AmpTest (b : Belt) (x : Lane) (j : Fin 2) (t : K) (J : Rad)
    (due : Pattern KC → KC) : Prop where
  exact : x.Web (x.Z j t)
  leading : x.Web (x.Z₀ j t)
  test {v} : x.Web v →
    circleIP v (x.Z j t) = kip2 ((x.L t).packOne b.ℓ j (x.g j t) v) J ∧
    circleIP v (x.Z₀ j t) = due v

end Zone

/-! ## All labels -/

open Zone

section

variable [Request] [Design] [Block] [Loom]

structure Zone where
  b : Belt
  S : Scene
  cast : Set Word
  stars : Finset Word
  lane : Word → Lane
  lam : K → K
  X : K → Sheaf

namespace Zone

variable (z : Zone)

abbrev star (w) := w ∈ z.stars

/-- Sum leading matrix elements against all star lanes, for a target
pair. -/
def due (t : K) (a : Wing) : KC :=
  ∑ w ∈ z.stars, z.lam t ^ satDeg w • ∑ j,
    let x := z.lane w
    bill z.b.ℓ ⟨a, x.wing j t (x.U j t)⟩

/-- Interaction geometry, at or across the path. -/
structure Map : Prop where
  stars {w} : z.star w → w ∈ z.cast
  short {w} : w ∈ z.cast → Short w
  orbit {w} : w ∈ z.cast → Orbit z.b z.S (z.star w) (z.lane w)
  steer :
    (∀ w ∈ z.cast, (z.lane w).Fixed) ∨
    (∀ w ∈ z.cast, ∀ t ∈ delta, (z.lane w).Round t)
  pair {u v} : u ∈ z.cast → v ∈ z.cast →
    ∀ t ∈ delta, ((z.lane u).L t).With ((z.lane v).L t)
  gap {u v} : u ∈ z.cast → v ∈ z.cast → u ≠ v →
    let x := z.lane u
    let y := z.lane v
    ∀ t ∈ delta, ∀ ψ,
      Low z.b.m (x.common t ψ / (x.L t).β - y.common t ψ / (y.L t).β)
  balance {u v w a} : u ∈ z.cast → v ∈ z.cast → w ∈ z.cast → a ∈ z.cast →
    u + v = w + a → u ≠ w →
    let x := z.lane u
    let y := z.lane v
    let i := z.lane w
    let j := z.lane a
    (∀ t ∈ delta, y.L t = x.L t ∧ i.L t = x.L t ∧ j.L t = x.L t ∧
      x.common t + y.common t = i.common t + j.common t) ∨
    (u = a ∧ v = w ∧ ∀ t ∈ delta, x.L t ≠ y.L t)

variable [Through]

/-- Radiation current of the flat minus through contributions. -/
def flow (lam : K) (X : Sheaf) : Sheaf :=
  afG lam X - fun w => mADens (fun n => (Through.val 0 (budρ lam X) n : KC)) (X w)

/-- Relations at a sample. -/
structure Shot (t : K) : Prop where
  cased : (z.X t).Cased
  off {w} : w ∉ z.cast → z.X t w = 0
  wave {w} : w ∈ z.cast → z.X t w = ∑ j, ((z.lane w).leaf j t).packet z.b.ℓ
  amp {w} : w ∈ z.cast → ∀ j,
    let x := z.lane w
    AmpTest z.b x j t (flow (z.lam t) (z.X t) w)
      (fun v => z.due t (x.wing j t v))
  beat {w} : z.star w → ∀ j,
    let x := z.lane w
    BeatTest z.b x j t
      (fun h c => (z.due t ((x.wing j t (x.U j t)).windBy (c • h))).re)

/-- Hypotheses for the estimates. -/
structure Play : Prop extends z.Map where
  lam : BoundArc 0 z.lam
  shot {t} : t ∈ z.S.samples → z.Shot t

end Zone

/-- Contract: pointwise estimates for interaction currents. -/
class VolleyTheory [Through] : Prop where
  reach {z : Zone} : z.Play →
    ∀ {w}, w ∈ z.cast → Reach z.b z.S (z.star w) (z.lane w)

namespace Zone.Play
export VolleyTheory (reach)
end Zone.Play
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

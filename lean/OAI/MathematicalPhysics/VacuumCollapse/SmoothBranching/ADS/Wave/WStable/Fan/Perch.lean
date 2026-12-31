module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Fan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Phase-space perches on a fan

Basis part of the local construction in Fan.lean (hstable).
`FixtureTheory`: common pins and oscillator radius properties, independent
of the Hessian analysis that will build on this. It states the basis
obligations of `FanTheory` and also radius-localization rules via coherent states:

* support of all coefficients below a price radius (strictly within the full
  cutoff) ↔ axial tube ↔ coherent support near the ruling plane;
* coefficients above a price radius have coherent support away from the plane;
* if single atoms see each other at the coherent scale, their oscillator
  radii differ by at most a subpower;
* orthogonality to the fan core excludes a phase-space neighborhood of each
  ground torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

/-- Gaussian coherent transform, componentwise. -/
def view [Zoom] (x : Rad) (Z : Zond) : Hel :=
  fun j => kwin kVac (fun z => x z j) Z

def quarter [Zoom] (z : Sp) : Sp :=
  arr4 (-z 1) (z 0) (-z 3) (z 2)

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- The graph of the ruling. -/
def plane (i : Side) (z : Sp) : Sp :=
  ((line i).τ / 2) • z + (Pose.beta i / 2) • quarter z

/-- Momentum mismatch from the ruling. -/
def defect (i : Side) (Z : Zond) : Sp := Z.2 - plane i Z.1

/-- Position on the central-ray torus, longitude and phase parameters. -/
def locus (i : Side) (k φ α : K) : Sp :=
  (2 * K.sqrt ((row i k).F 0)) • KSpin.phase α (lonSp φ 0)

/-- Coherent support test near a ruling. -/
def Slim (s : ℝ) (i : Side) (x : Rad) : Prop :=
  ∀ Z, view x Z ≠ 0 → Price (-(1-a₀)) Z ∧ Price (-s) (defect i Z)

variable [Rotor]

abbrev LowVec (s : ℝ) : pins.V → Prop := Supported (fun j => Price (-s) (sizeAt j))

abbrev TallVec (s : ℝ) : pins.V → Prop := Supported (fun j => Low (-s) (sizeAt j))

/-- The basis commitments, without through dynamics. -/
class FixtureTheory : Prop where
  /- Geometry -/
  tuned {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 0.95) (i : Side) {k : K} (hk : GoodK k) :
    Tuned (row i k) (1-a₀+s) (1-a₀) (1-a₀) plume (line i) (fun _ => g i k)
  fit_iff {i : Side} {k : K} (hk : GoodK k) {b : Bool} {y : Rad} :
    Fit 0 i k b y ↔ ∃ x, Band 0 x ∧ y = wrap i k b x
  kip2_wrap (i : Side) {k : K} (hk : GoodK k) (b : Bool)
      {x y : Y → KC} (hx : Band 0 x) (hy : Band 0 y) :
    kip2 (wrap i k b x) (wrap i k b y) = plank • kip2 x y
  wrap_split (i : Side) {k : K} (hk : GoodK k) (b : Bool) {x : Y → KC} (hx : Band 0 x) :
    wrap i k b x =
      (K.sqrt 2)⁻¹ • ((line i).packOne plume 0 (fun _ => g i k) (fun _ => x) +
        shade b • (line i).packOne plume 1 (fun _ => g i k) (fun _ y => x (yflip y)))

  /- Sharp -/
  sharp_lifts : Lifts sharp
  sharp_add (v w) : sharp (v+w) = sharp v + sharp w
  sharp_smul (z : KC) (v) : sharp (z • v) = conj z • sharp v
  ip_sharp (v w) : (sharp v).ip (sharp w) = conj (v.ip w)
  sharp_sharp (v) : sharp (sharp v) = v
  sharp_J (v) : sharp (J v) = -J (sharp v)

  /- Emission -/
  emit_add {k : K} (hk : GoodK k) (b : Bool) (v w) :
    emit k b (v+w) = emit k b v + emit k b w
  emit_smul {k : K} (hk : GoodK k) (b : Bool) (z : KC) (v) :
    emit k b (z • v) = z • emit k b v
  emit_J {k : K} (hk : GoodK k) (b : Bool) (v) :
    emit k b (J v) = emit k b v
  emit_lifts (b : Bool) (i : Side) :
    LiftPacket (fun p : K × pins.V => emit p.1 b p.2 i) {p | GoodK p.1}

  /- Isometry and adjoint -/
  kip2_ortho {k k' : K} (hk : GoodK k) (hk' : GoodK k') {b b' : Bool} {i i' : Side}
      (hne : (k,b,i) ≠ (k',b',i')) (v w) :
    kip2 (emit k b v i) (emit k' b' w i') = 0
  ip_recv {k : K} (hk : GoodK k) (b : Bool) (v : pins.V) {f d : Side → Rad}
      (hf : ∀ i, SoftZ (f i)) (hd : ∀ i, SoftZ (d i)) :
    v.ip (recv k b f d) =
      ∑ i, (kip2 (emit k b v i) (f i) + conj (kip2 (echo k b v i) (d i)))
  recv_lifts {A R : Type} [Reps A R] {U : Set A} {k : A → K} (lk : LiftsOn k U)
      (hk : ∀ t ∈ U, GoodK (k t)) (b : Bool) {f d : A → Side → Rad}
      (lf : ∀ i, LiftPacket (fun t => f t i) U) (ld : ∀ i, LiftPacket (fun t => d t i) U)
      {p : ℝ} (hf : ∀ t ∈ U, ∀ i, Band p (f t i)) (hd : ∀ t ∈ U, ∀ i, Band p (d t i)) :
    LiftsOn (fun t => recv (k t) b (f t) (d t)) U
  recv_emit {k : K} (hk : GoodK k) (b : Bool) (v : pins.V) :
    recv k b (emit k b v) (echo k b v) = v

  /- Radii -/
  sign (j) : sgn j = 1 ∨ sgn j = -1
  tail_bool (j) : tail j = 0 ∨ tail j = 1
  tail_low {j} (h : tail j = 1) : Low (-0.94) (sizeAt j)
  core_size {j} (h : tail j = 0) : Price (-0.94) (sizeAt j)
  size_nonneg (j) : 0 ≤ sizeAt j
  size_price (j) : Price (-0.95) (sizeAt j)
  size_lifts : Lifts sizeAt
  sharp_basis (j) : ∃ j', sharp (pins.e j) = pins.e j' ∧
    sizeAt j = sizeAt j' ∧ tail j = tail j'

  /- Radius cuts and tube widths -/
  emit_low {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 0.95) {k : K} (hk : GoodK k)
      (b : Bool) {v : pins.V} (hv : LowVec s v) (i : Side) :
    Fit s i k b (emit k b v i)
  recv_low {s : ℝ} (hs : 0 ≤ s) (hs' : s < 0.95) {k : K} (hk : GoodK k)
      {b : Bool} {f d : Side → Rad}
      (hf : ∀ i, Fit s i k b (f i)) (hd : ∀ i, Fit s i (-k) b (d i)) :
    LowVec s (recv k b f d) ∧ emit k b (recv k b f d) = f ∧ echo k b (recv k b f d) = d

  /- Coherent support -/
  slim {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 0.95)
      {i : Side} {k : K} (hk : GoodK k) {b : Bool} {x : Rad} (hx : Fit s i k b x) :
    Slim s i x ∧ ∀ Z, view x Z ≠ 0 →
      ∃ φ α, Price (-s) (Z.1 - locus i k φ α)
  fit_of_slim {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 0.95)
      {i : Side} {k : K} (hk : GoodK k) {b : Bool} {x : Rad} (hx : ess x)
      (hx₁ : ∀ t : K, KC.phase (t * freq i k) • rspin (KS3.az t) x = x)
      (hx₂ : rf x = shade b • x)
      (hx₃ : Slim s i x) :
    Fit s i k b x
  defect_low {s : ℝ} (hs : 0 < s) {v : pins.V} (hv : TallVec s v)
      {i : Side} {k : K} (hk : GoodK k) {b : Bool}
      {Z : Zond} (hz : view (emit k b v i) Z ≠ 0) :
    Low (-s) (defect i Z)
  close_size {i : Side} {k : K} (hk : GoodK k) {b : Bool}
      {j j' : pins.Pin} {Z W : Zond}
      (hz : view (emit k b (pins.e j) i) Z ≠ 0)
      (hw : view (emit k b (pins.e j') i) W ≠ 0)
      (near : Price 0 (Z-W)) : Price 0 (sizeAt j - sizeAt j')
  exclusion {θ : Side → KC} (hθ : ∀ i, (θ i).abs = 1)
      {x : Rad} (hx : ess x)
      (perp : ∀ k, GoodK k → ∀ b v, Core v → kip2 (join θ k b v) x = 0)
      {Z : Zond} {i : Side} (small : Price (-0.91) (defect i Z))
      {φ α : K} (close : Price (-0.91) (Z.1 - locus i 0 φ α)) :
    view x Z = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

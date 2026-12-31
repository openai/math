module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LABand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics

/-!
# The local Hessian blocks

Reflecting proof, ADS hstable (especially “Local estimates and fast block”).
At the compensated primary `X`, use a fan of sidebands covering the important
perturbations radial in the normal oscillator variables up to a power-law cutoff.
These isolate the most dangerous part of the dynamics from the wide-angle tail.
This is the contract for the construction and its high-normal analysis.

* Rays of the fan indexed by integer sideband `k` and latitude parity (`true`
  = even). One common Pins space for the amplitudes on each.
* `H`: the Hermitian block, already scaled; in the estimates bounded even at high
  normal radii, with Price 0. `band` incorporates the conversion factor needed to
  pass from Hessian scale to the actual time units for the Hamiltonian system.
* Key properties: ellipticity/locality (`TrackBand.Good`), exact action on an
  inner core, small anti-linear tail, exact description of the Narrow sector and
  of the action on this sector in physical coordinates.
* `emit`, `recv`: use the **unscaled** action Hilbert norm on each side. Coordinates
  of a normal packet via `wrap` have different scaling (`plume` conversion).
  Note that internally in `pins` both signs are used; `emit` addresses the positive
  sign only, `echo` the negative sign radiated at opposite sideband.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

section Contract

/-! ## Geometry -/

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- Local semiclassical factor. -/
def plank : K := plume^2

def cut : K := K.floor (mon (-1.93))

def GoodK (k : K) : Prop := IntK k ∧ |k| ≤ cut

def X (i : Side) : Rad := Prime.stem.wave (Pose.clr i)

def speed (i : Side) : K :=
  Prime.stem.nu (Pose.clr i) + Prime.stem.w 2 * Pose.omega i

def line (i : Side) : Line := ⟨1, Prime.pose.T i.1, Pose.beta i⟩

def freq (i : Side) (k : K) : K := Pose.omega i + k

def g (i : Side) (k : K) : K := plank * freq i k

def row (i : Side) (k : K) : RayRow where
  r := 1
  τ := (line i).τ
  F _ := freq i k / Pose.beta i
  G _ := freq i k

def shade (b : Bool) : K := if b then 1 else -1

/-- Latitude flip. -/
def rf (x : Rad) : Rad := rspin (KS3.az K.pi) (rflip x)

structure Fit (s : ℝ) (i : Side) (k : K) (b : Bool) (x : Rad) : Prop where
  tube : Tube (1-a₀+s) (row i k) x
  axial (t : K) : KC.phase (t * freq i k) • rspin (KS3.az t) x = x
  parity : rf x = shade b • x

/-- Normal packet on the sideband. Specifying helicity 0 suffices. -/
def wrap (i : Side) (k : K) (b : Bool) (x : Y → KC) : Rad :=
  let y := (line i).packOne plume 0 (fun _ => g i k) (fun _ => x)
  (K.sqrt 2)⁻¹ • (y + shade b • rf y)

/-! ## Amplitude coordinates -/

class Rotor [Request] [Design] [Book] [Block] [Loom] [Prime] where
  pins : Pins
  /-- Positive slot on each side. -/
  emit : K → Bool → pins.V → Side → Rad
  recv : K → Bool → (Side → Rad) → (Side → Rad) → pins.V
  /-- Swap sign slots with conjugation. -/
  sharp : pins.V → pins.V
  sgn : pins.V
  sizeAt : pins.Pin → K
  tail : pins.V

export Rotor (pins emit recv sharp sgn sizeAt tail)

variable [Rotor]

def J (v : pins.V) : pins.V := pins.diag sgn v

/-- Contribution from the negative slot: opposite sideband, antilinear in v. -/
def echo (k : K) (b : Bool) (v : pins.V) : Side → Rad :=
  emit (-k) b (sharp v)

def Core (v : pins.V) : Prop := ∀ j, tail j = 1 → v j = 0

abbrev Thin : pins.V → Prop := Supported (fun j => Price 0 (sizeAt j))

/-- Attach phases to pass to the absolute (lab) picture. -/
def pack (θ : Side → KC) : Rad := ∑ i, θ i • X i

def join (θ : Side → KC) (k : K) (b : Bool) (v : pins.V) : Rad :=
  ∑ i, θ i • (emit k b v i + echo k b v i)

def joinSpeed (θ : Side → KC) (k : K) (b : Bool) (v : pins.V) : Rad :=
  ∑ i, speed i • θ i • (emit k b v i + echo k b v i)

/-! ## Block operator -/

variable [Through]

def pot (L : K) (n : KS2) : K := Prime.stem.pot n - L * Prime.stem.σ

def kin (L : K) (i : Side) (x : Rad) : Rad :=
  mADens (fun n => pot L n) x - speed i • x

/-- Complex-linear part. -/
def act (L : K) (f : Side → Rad) (i : Side) : Rad :=
  plank • (kin L i (f i) +
    ∑ j, (afOrder L (f i) (X j) (X j) + afOrder L (X i) (f j) (X j)))

/-- Anti-linear part. -/
def anti (L : K) (f : Side → Rad) (i : Side) : Rad :=
  plank • ∑ j, afOrder L (X i) (X j) (f j)

/-- Positive output on side i. -/
def send (L k : K) (b : Bool) (v : pins.V) (i : Side) : Rad :=
  act L (emit k b v) i + anti L (echo k b v) i

def H (L k : K) (b : Bool) (v : pins.V) : pins.V :=
  recv k b (send L k b v) (send L (-k) b (sharp v))

/-- Rank-one term from varying energy-momentum. -/
def rank (k : K) (b : Bool) (v : pins.V) (i : Side) (p : KS2 → KC) : Rad :=
  (∑ j, (kip2 (mADens p (X j)) (emit k b v j) +
      kip2 (echo k b v j) (mADens p (X j)))) • mADens p (X i)

def band (L u k : K) (b : Bool) : TrackBand pins where
  sig := sgn
  s := sizeAt
  tail := Rotor.tail
  g := H L k b
  u := u

/-! ## Contract -/

class FanTheory : Prop where
  /- Primary -/
  fit_X (i : Side) : Fit 0 i 0 true (X i)
  size_X (i : Side) : ExactPrice (1-a₀) (knorm2 (X i))
  equilibrium (L : K) (i : Side) :
    kin L i (X i) + ∑ j, afOrder L (X i) (X j) (X j) = 0
  pack_equilibrium (L : K) {θ : Side → KC} (hθ : ∀ i, (θ i).abs = 1) :
    af L (pack θ) (pack θ) (pack θ) + mADens (fun n => pot L n) (pack θ) =
      ∑ i, speed i • θ i • X i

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
  core_sharp {v} : Core (sharp v) ↔ Core v
  thin_sharp {v} : Thin (sharp v) ↔ Thin v
  core_of_thin {v} : Thin v → Core v

  /- Emission -/
  emit_add {k : K} (hk : GoodK k) (b : Bool) (v w) :
    emit k b (v+w) = emit k b v + emit k b w
  emit_smul {k : K} (hk : GoodK k) (b : Bool) (z : KC) (v) :
    emit k b (z • v) = z • emit k b v
  emit_J {k : K} (hk : GoodK k) (b : Bool) (v) :
    emit k b (J v) = emit k b v
  emit_lifts (b : Bool) (i : Side) :
    LiftPacket (fun p : K × pins.V => emit p.1 b p.2 i) {p | GoodK p.1}
  emit_fit {k : K} (hk : GoodK k) (b : Bool) (v) (i : Side) :
    Fit 0.95 i k b (emit k b v i)
  emit_band {k : K} (hk : GoodK k) (b : Bool) (v) (i : Side) :
    RadBand 20 (emit k b v i)

  rflip_emit {k : K} (hk : GoodK k) (b : Bool) (v) (i : Side) :
    rflip (emit k b v i) =
      shade b • KC.phase (K.pi * k) • emit k b v i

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
  fit_thin {k : K} (hk : GoodK k) (b : Bool) {v : pins.V} (hv : Thin v) (i : Side) :
    Fit 0 i k b (emit k b v i)
  recv_fit {k : K} (hk : GoodK k) {b : Bool} {f d : Side → Rad}
      (hf : ∀ i, Fit 0 i k b (f i)) (hd : ∀ i, Fit 0 i (-k) b (d i)) :
    Thin (recv k b f d) ∧ emit k b (recv k b f d) = f ∧ echo k b (recv k b f d) = d

  /- Ellipticity and exactness on core -/
  good {L u k : K} (hL : Price 0 L) (hu : Price (-2) u) (hk : GoodK k) (b : Bool) :
    (band L u k b).Good
  H_lifts (L : K) (b : Bool) :
    LiftsOn (fun p : K × pins.V => H L p.1 b p.2) {p | GoodK p.1}
  sharp_H (L : K) {k : K} (hk : GoodK k) (b : Bool) (v) :
    sharp (H L k b v) = H L (-k) b (sharp v)
  send_softZ (L : K) {k : K} (hk : GoodK k) (b : Bool) (v i) :
    SoftZ (send L k b v i)
  send_detune (L : K) {k : K} (hk : GoodK k) (b : Bool) (v i) :
    send L k b v i = send 0 k b v i +
      (L*plank) • (rank k b v i 1 - ∑ j : Fin 3, rank k b v i (fun n => n.1 j))
  H_detune (L : K) {k : K} (hk : GoodK k) (hk' : 1 < |k|) (b : Bool) :
    H L k b = H 0 k b
  emit_H (L : K) {k : K} (hk : GoodK k) (b : Bool) {v} (hv : Core v) :
    emit k b (H L k b v) = send L k b v
  thin_H (L : K) {k : K} (hk : GoodK k) (b : Bool) {v} (hv : Thin v) : Thin (H L k b v)
  respects (L u : K) (b : Bool) : (band L u 0 b).Respects sharp

  /- Absolute phases and tail -/
  join_H (L : K) {k : K} (hk : GoodK k) (b : Bool) {θ : Side → KC} (hθ : ∀ i, (θ i).abs = 1)
      {v} (hv : Core v) :
    let x := pack θ
    let y := join θ k b v
    join θ k b (H L k b v) =
      plank • ((2:K) • af L y x x + af L x x y + mADens (fun n => pot L n) y -
        joinSpeed θ k b v)
  outer {L : K} (hL : Price 0 L) {θ : Side → KC} (hθ : ∀ i, (θ i).abs = 1)
      {z w : Rad} (hz : ess z) (hw : ess w) (pz : Price 0 (knorm2 z)) (pw : Price 0 (knorm2 w))
      (perp : ∀ k, GoodK k → ∀ b v, Core v → kip2 (join θ k b v) z = 0) :
    High 0.05 (kip2 z (af L (pack θ) (pack θ) w))
end Contract

/-! ## Helpers -/

variable [Request] [Design] [Block]

theorem plank_price : ExactPrice (2*(1-a₀)) plank := by
  simpa only [plank, Nat.cast_ofNat] using plume_price.pow 2

theorem plank_pos : 0 < plank := pow_pos plume_pos _

theorem cut_int : IntK cut := IntK.floor _

theorem one_le_cut : 1 ≤ cut :=
  IntK.one.le_floor_iff.mpr (by rw [← mon_zero]; exact mon_strictAnti.antitone (by norm_num))

theorem cut_pos : 0 < cut := lt_of_lt_of_le zero_lt_one one_le_cut

theorem cut_price : ExactPrice (-1.93) cut := by
  let x := mon (-1.93)
  have h0 : x.floor ≤ x := x.floor_le
  have h : x - x.floor ≤ 1 := sub_le_iff_le_add'.mpr (K.lt_floor_add_one x).le
  have hs : Price 0 (x - x.floor) := Price.one.of_le (sub_nonneg.mpr h0) h
  have H := (ExactPrice.mon (-1.93)).sub (hs.high (by norm_num))
  change ExactPrice _ (x - (x - x.floor)) at H
  rwa [sub_sub_cancel] at H

namespace GoodK
variable {k : K}

theorem price (hk : GoodK k) : Price (-1.93) k :=
  cut_price.price.of_abs_le (hk.2.trans (le_abs_self _))

protected theorem neg (hk : GoodK k) : GoodK (-k) :=
  ⟨hk.1.neg, (abs_neg k).le.trans hk.2⟩

protected theorem zero : GoodK 0 := ⟨IntK.zero, (abs_zero).le.trans cut_pos.le⟩

protected theorem one : GoodK 1 := ⟨IntK.one, (abs_one).le.trans one_le_cut⟩

theorem of_high (i : IntK k) (h : High (-1.93) k) : GoodK k :=
  ⟨i, by zprice +sign [h, cut_pos, cut_price]⟩

end GoodK

theorem rf_add (x y : Rad) : rf (x+y) = rf x + rf y := rfl

theorem rf_smul (c : KC) (x : Rad) : rf (c • x) = c • rf x := rfl

variable [Book] [Loom] [Prime]
variable {s : ℝ} {k : K}

theorem Fit.ess {i : Side} {b : Bool} {x : Rad} (hx : Fit s i k b x) : ess x := hx.tube.ess

section Wrap
variable (i : Side) (k : K) (b : Bool)

theorem wrap_add (x y : Y → KC) :
    wrap i k b (x+y) = wrap i k b x + wrap i k b y := by
  simp only [wrap, show (fun _ : K => x+y) = (fun _ => x) + (fun _ => y) from rfl,
    Line.packOne_add, rf_add, smul_add]
  exact add_add_add_comm ..

theorem wrap_smul (c : KC) (x : Y → KC) :
    wrap i k b (c • x) = c • wrap i k b x := by
  simp only [wrap, show (fun _ : K => c • x) = c • (fun _ => x) from rfl,
    Line.packOne_smul, rf_smul, smul_add, smul_comm (_ : K) c]

def wrapLinear : (Y → KC) →ₗ[KC] Rad :=
  ⟨⟨wrap i k b, wrap_add i k b⟩, wrap_smul i k b⟩

theorem wrap_ksmul (c : K) (x : Y → KC) :
    wrap i k b (c • x) = c • wrap i k b x := (wrapLinear i k b).map_smul_of_tower c x

end Wrap

variable [Rotor]

theorem Thin.J {v : pins.V} (hv : Thin v) : Thin (J v) := hv.diag _

namespace Core
variable {v w : pins.V}

theorem iff : Core v ↔ Supported (fun j => tail j ≠ 1) v :=
  ⟨fun hv j h1 h2 => h1 (hv j h2), fun h _ hj => h.vanish (· hj)⟩

theorem zero : Core 0 := iff.mpr Supported.zero

theorem add (hv : Core v) (hw : Core w) : Core (v+w) :=
  iff.mpr ((iff.mp hv).add (iff.mp hw))

theorem smul (hv : Core v) (c : KC) : Core (c • v) := iff.mpr ((iff.mp hv).smul _)

theorem J (hv : Core v) : Core (J v) := iff.mpr ((iff.mp hv).diag _)

end Core

variable [Through]

theorem thin_iff (L u k : K) (b : Bool) (v : pins.V) :
    Thin v ↔ (band L u k b).Narrow v := Iff.rfl

variable [FanTheory]

open FanTheory

def sharpLinear : pins.V →ₗ⋆[KC] pins.V :=
  ⟨⟨sharp, sharp_add⟩, sharp_smul⟩

theorem sharp_ksmul (c : K) (v : pins.V) : sharp (c • v) = c • sharp v := by
  rw [← IsScalarTower.algebraMap_smul KC c v, sharp_smul, KC.algebraMap_apply,
    KC.conj_ofK, ← KC.algebraMap_apply, IsScalarTower.algebraMap_smul]

theorem sharp_neg (v : pins.V) : sharp (-v) = -sharp v := map_neg sharpLinear _

theorem echo_sharp (k : K) (b : Bool) (v : pins.V) :
    echo k b (sharp v) = emit (-k) b v := by rw [echo, sharp_sharp]

omit [Through] [FanTheory] in
theorem emit_sharp (k : K) (b : Bool) (v : pins.V) :
    emit k b (sharp v) = echo (-k) b v := by rw [echo, neg_neg]

variable (hk : GoodK k) (b : Bool)
include hk

def emitLinear : pins.V →ₗ[KC] Side → Rad :=
  ⟨⟨emit k b, emit_add hk b⟩, emit_smul hk b⟩

theorem emit_neg (v : pins.V) : emit k b (-v) = -emit k b v :=
  map_neg (emitLinear hk b) _

theorem emit_ksmul (c : K) (v : pins.V) : emit k b (c • v) = c • emit k b v :=
  (emitLinear hk b).map_smul_of_tower c v

theorem echo_add (v w : pins.V) : echo k b (v+w) = echo k b v + echo k b w := by
  rw [echo, sharp_add, emit_add hk.neg]; rfl

theorem echo_smul (c : KC) (v : pins.V) :
    echo k b (c • v) = conj c • echo k b v := by
  rw [echo, sharp_smul, emit_smul hk.neg]; rfl

def echoLinear : pins.V →ₗ⋆[KC] Side → Rad :=
  ⟨⟨echo k b, echo_add hk b⟩, echo_smul hk b⟩

theorem echo_ksmul (c : K) (v : pins.V) : echo k b (c • v) = c • echo k b v := by
  rw [echo, sharp_ksmul, emit_ksmul hk.neg]; rfl
theorem echo_J (v : pins.V) : echo k b (J v) = -echo k b v := by
  rw [echo, sharp_J, emit_neg hk.neg, emit_J hk.neg]; rfl

theorem echo_fit (v : pins.V) (i : Side) : Fit 0.95 i (-k) b (echo k b v i) :=
  emit_fit hk.neg ..

theorem echo_band (v : pins.V) (i : Side) : RadBand 20 (echo k b v i) :=
  emit_band hk.neg ..

theorem ip_eq (v w : pins.V) :
    v.ip w = ∑ i, (kip2 (emit k b v i) (emit k b w i) +
      conj (kip2 (echo k b v i) (echo k b w i))) := by
  have h := ip_recv hk b v (fun i => (emit_fit hk b w i).ess.1) (fun i => (echo_fit hk b w i).ess.1)
  rwa [recv_emit hk] at h

theorem ip_H (L : K) (v w : pins.V) :
    v.ip (H L k b w) = ∑ i, (kip2 (emit k b v i) (send L k b w i) +
      conj (kip2 (echo k b v i) (send L (-k) b (sharp w) i))) :=
  ip_recv hk b v (send_softZ L hk b w) (send_softZ L hk.neg b (sharp w))

theorem echo_H (L : K) {v : pins.V} (hv : Core v) :
    echo k b (H L k b v) = send L (-k) b (sharp v) := by
  rw [echo, sharp_H _ hk, emit_H _ hk.neg _ (core_sharp.mpr hv)]

theorem thin_iff_fit (v : pins.V) :
    Thin v ↔ (∀ i, Fit 0 i k b (emit k b v i)) ∧ (∀ i, Fit 0 i (-k) b (echo k b v i)) := by
  constructor
  · intro hv
    exact ⟨fit_thin hk b hv, fit_thin hk.neg b (thin_sharp.mpr hv)⟩
  · rintro ⟨he,hd⟩
    have h := (recv_fit hk he hd).1
    rwa [recv_emit hk] at h

variable (θ : Side → KC)

theorem join_add (v w : pins.V) :
    join θ k b (v+w) = join θ k b v + join θ k b w := by
  rw [join, join, join, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [emit_add hk, echo_add hk, Pi.add_apply, Pi.add_apply, add_add_add_comm, smul_add]

theorem join_smul (c : K) (v : pins.V) :
    join θ k b (c • v) = c • join θ k b v := by
  rw [join, join, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [emit_ksmul hk, echo_ksmul hk, Pi.smul_apply, Pi.smul_apply, ← smul_add, smul_comm]

def joinLinear : pins.V →ₗ[K] Rad :=
  ⟨⟨join θ k b, join_add hk b θ⟩, join_smul hk b θ⟩

theorem join_I_J (v : pins.V) :
    join θ k b (KC.I • J v) = KC.I • join θ k b v := by
  rw [join, join, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [emit_smul hk, echo_smul hk, emit_J hk, echo_J hk, KC.conj_I, neg_smul_neg,
    Pi.smul_apply, Pi.smul_apply, ← smul_add, smul_comm]

omit hk

theorem join_sharp (v : pins.V) : join θ k b (sharp v) = join θ (-k) b v := by
  rw [join, join]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [emit_sharp, echo_sharp, add_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan

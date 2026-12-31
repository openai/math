module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIREnergy

/-!
# Installation into the wall oscillator

Besides its ordinary covariance and norm properties, the installation into a cell has
an exact isometry property on the zoom field when the bandwidth is sufficiently small
compared with the ratio of wall-scale to cell-scale, and there is an inner hole at the origin.
See ADS qpack.

* `energy_laws`: properties of the (cell-scaled) compact energy operator
  in radiation coordinates (`rEnergy`).
* `install`: properties of installation and its adjoint.
* `osc_laws`: symmetries of the wall oscillator.
* `kip2_inst`: isometry; `kip2_inst_across`: orthogonality.
* Also holomorphy and liftability of families.

Collected as `InstallTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

section

variable [Zoom]

/-- Adjoint of the unitary installation (before reflection). -/
def winstAdj (q u : K) (a : WallOsc) : WallOsc :=
  wsqueeze u⁻¹ (wtime (-q) (kJump twCenter a))

/-- Pull from wall oscillator to packet variables. -/
def instAdj (q u : K) (a : WallOsc) : Rad :=
  fun z => arr2 (winstAdj q u a z) (winstAdj q u (wflip a) z)

/-- Properties of the scaled energy. -/
structure EnergyLaws : Prop where
  lin (u : K) : CLinOn SoftZ (rEnergy u)
  adj {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (u : K) :
    kip2 y (rEnergy u x) = kip2 (rEnergy u y) x

  rspin {x : Rad} (hx : SoftZ x) (u : K) (r : KS3) :
    rEnergy u (rspin r x) = rspin r (rEnergy u x)
  rang {x : Rad} (hx : SoftZ x) (u : K) (b : Fin 3 → K) :
    rEnergy u (rang b x) = rang b (rEnergy u x)
  rflip {x : Rad} (hx : SoftZ x) (u : K) :
    rEnergy u (rflip x) = rflip (rEnergy u x)
  rdil {x : Rad} (hx : SoftZ x) (u : K) {a : K} (ha : 0 < a) :
    rEnergy u (rdil a x) = a⁻¹ • rdil a (rEnergy (a*u) x)

  tube {p : ℝ} {s : RayRow} (hs : RowGood p s)
      {x : Rad} (hx : Tube p s x) (u : K) :
    Tube p s (rEnergy u x)
  band {p : ℝ} {x : Rad} (hx : Band p x) (u : K) :
    Band p (rEnergy u x)
  ess {x : Rad} (hx : ess x) (u : K) :
    ess (rEnergy u x)
  rad {p : ℝ} {x : Rad} (hx : RadBand p x) (u : K) :
    RadBand p (rEnergy u x)

  price {p : ℝ} {x : Rad} (hx : Band p x) {u : K}
      {a : ℝ} (pu : Price 0 u) (px : Price a x) :
    Price (a-2*p) (rEnergy u x)
  price_error {p : ℝ} {x : Rad} (hx : Band p x) {u : K}
      {a U : ℝ} (pu : Price U u) (px : Price a x) :
    Price (a + 2*U - 2*p) (rEnergy u x - mADens 1 x)

  lifts {X S : Type} [Reps X S] {s : Set X} {u : X → K} {x : X → Rad} {p : ℝ}
      (hx : ∀ t ∈ s, Band p (x t)) (au : LiftsOn u s) (ax : LiftPacket x s) :
    LiftPacket (fun t => rEnergy (u t) (x t)) s
  arc {u : K → K} {x : K → Rad} {p : ℝ}
      (hx : ∀ t ∈ delta, Band p (x t)) (au : Arc u) (ax : Arc x) :
    Arc (fun t => rEnergy (u t) (x t))

  /-- Invert on annular packets. -/
  inv {p : ℝ} {u δ : K} (hp : 0 ≤ p) (hu : High (2*p) u) (hd : High (2*p) δ)
      {x : Rad} (hx : RadBand p x) :
    ∃ y, RadBand p y ∧ rEnergy u y + δ • y = x ∧
      (Pack.rflip x = x → Pack.rflip y = y) ∧
      (∀ a, Price a x → Price (a-2*p) y) ∧
      (∀ s, RowGood p s → Tube p s x → Tube p s y)
  ker {p : ℝ} {u δ : K} (hp : 0 ≤ p) (hu : High (2*p) u) (hd : High (2*p) δ)
      {x : Rad} (hx : RadBand p x) (h : rEnergy u x + δ • x = 0) :
    x = 0

/-- Unitary on oscillator states. -/
structure OscMotion (f : WallOsc → WallOsc) : Prop where
  lin : CLinOn SoftZ f
  soft {x : WallOsc} : SoftZ x → SoftZ (f x)
  kip {x y : WallOsc} (hx : SoftZ x) (hy : SoftZ y) :
    kip2 (f x) (f y) = kip2 x y

/-- And preserves positivity and bandwidth. -/
structure OscTight (f : WallOsc → WallOsc) : Prop extends OscMotion f where
  pos {x : WallOsc} : Pos x → Pos (f x)
  band {x : WallOsc} {p : ℝ} (hp : 0 ≤ p) :
    Band p x → Band p (f x)

/-- Symmetric on oscillator states. -/
structure OscGen (f : WallOsc → WallOsc) : Prop where
  lin : CLinOn SoftZ f
  soft {x : WallOsc} : SoftZ x → SoftZ (f x)
  adj {x y : WallOsc} (hx : SoftZ x) (hy : SoftZ y) :
    kip2 y (f x) = kip2 (f y) x
  pos {x : WallOsc} : Pos x → Pos (f x)
  band {x : WallOsc} {p : ℝ} (hp : 0 ≤ p) :
    Band p x → Band p (f x)

/-- Symmetries of the wall oscillator.
See also `wtime` properties in the general development of the oscillator. -/
structure OscLaws : Prop where
  time (t : K) : OscTight (wtime t)
  spin (r : KS3) : OscTight (wspin r)
  inversion : OscTight winvert
  flip : OscMotion wflip
  energy : OscGen wEnergy
  ang (b : Fin 3 → K) : OscGen (wAng b)

  wspin_one {x : WallOsc} (hx : SoftZ x) : wspin 1 x = x
  wspin_mul {x : WallOsc} (hx : SoftZ x) (r s : KS3) :
    wspin (r*s) x = wspin r (wspin s x)
  wspin_wtime {x : WallOsc} (hx : SoftZ x) (r : KS3) (t : K) :
    wspin r (wtime t x) = wtime t (wspin r x)
  wtime_wflip {x : WallOsc} (hx : SoftZ x) (t : K) :
    wtime t (wflip x) = wflip (wtime t x)
  wspin_wflip {x : WallOsc} (hx : SoftZ x) (r : KS3) :
    wspin r (wflip x) = wflip (wspin r x)

  arc_wspin {p : ℝ} (hp : 0 ≤ p) {r : K → KS3} {x : K → WallOsc}
      (hx : ∀ t ∈ delta, Band p (x t))
      (dr : ∀ t ∈ delta, High (2*p) ((r t).1 - (r 0).1))
      (ar : Arc r) (ax : Arc x) :
    Arc (fun t => wspin (r t) (x t))
  hasDifZ_wspin {x : WallOsc} (hx : SoftZ x) (u : Fin 3 → K) :
    HasDifZ (fun t : K => wspin (KS3.exp ((t/2) • u)) x) 0 1 (-KC.I • wAng u x)

/-- Properties of installation. -/
structure Install (q u : K) : Prop where
  lin : CLinOn SoftZ (inst q u)
  soft {x : Rad} : SoftZ x → SoftZ (inst q u x)
  pos {x : Rad} : ess x → Pos (inst q u x)
  norm_le {x : Rad} (hx : SoftZ x) :
    knorm2 (inst q u x) ≤ 2 * knorm2 x

  adj {x : Rad} (hx : SoftZ x) {y : WallOsc} (hy : SoftZ y) :
    kip2 y (inst q u x) = kip2 (instAdj q u y) x
  adj_lin : CLinOn SoftZ (instAdj q u)
  adj_soft {x : WallOsc} : SoftZ x → SoftZ (instAdj q u x)
  adj_ess {x : WallOsc} : Pos x → ess (instAdj q u x)
  adj_norm {x : WallOsc} (hx : SoftZ x) :
    knorm2 (instAdj q u x) = K.sqrt 2 * knorm2 x
  inst_adj {x : WallOsc} (hx : SoftZ x) :
    inst q u (instAdj q u x) = x+x

  band {p U : ℝ} (hp : 0 ≤ p) (hu : ExactPrice U u)
      {x : Rad} (hx : Band p x) :
    Band (p + |U|/2) (inst q u x)
  price {p U : ℝ} (hp : 0 ≤ p) (hu : ExactPrice U u)
      {x : Rad} (hx : Band p x) {a : ℝ} (px : Price a x) :
    Price (a-4*p-|U|) (inst q u x)
  adj_band {p U : ℝ} (hp : 0 ≤ p) (hu : ExactPrice U u)
      {x : WallOsc} (hx : Band p x) :
    Band (p + |U|/2) (instAdj q u x)

  inst_rEnergy {x : Rad} (hx : SoftZ x) :
    inst q u (rEnergy u x) = u • wEnergy (inst q u x)
  inst_rang {x : Rad} (hx : SoftZ x) (b : Fin 3 → K) :
    inst q u (rang b x) = wAng b (inst q u x)
  inst_rspin {x : Rad} (hx : SoftZ x) (r : KS3) :
    inst q u (rspin r x) = wspin r (inst q u x)
  inst_rflip {x : Rad} (hx : ess x) :
    inst q u (rflip x) = winvert (inst q u x)
  wtime_inst {x : Rad} (hx : SoftZ x) (t : K) :
    wtime t (inst q u x) = inst (q+t) u x
  inst_rdil {x : Rad} (hx : SoftZ x) {a : K} (ha : 0 < a) :
    inst q u (rdil a x) = inst q (a*u) x

  /- Before reflection -/

  pre : OscMotion (winst q u)
  pre_pos {x : WallOsc} : Pos x → Pos (winst q u x)
  pre_band {p U : ℝ} (hp : 0 ≤ p) (hu : ExactPrice U u)
      {x : WallOsc} (hx : Band p x) :
    Band (p + |U|/2) (winst q u x)

  pre_rev : OscMotion (winstAdj q u)
  left_inv {x : WallOsc} (hx : SoftZ x) :
    winstAdj q u (winst q u x) = x
  right_inv {x : WallOsc} (hx : SoftZ x) :
    winst q u (winstAdj q u x) = x

  wflip_winst {x : WallOsc} (hx : SoftZ x) :
    wflip (winst q u x) = winvert (winst q u (x ∘ KSpin.phase (K.pi / 2) ∘ antip))
  wtime_winst {x : WallOsc} (hx : SoftZ x) (t : K) :
    wtime t (winst q u x) = winst (q+t) u x
  wspin_winst {x : WallOsc} (hx : SoftZ x) (r : KS3) :
    wspin r (winst q u x) = winst q u (x ∘ spin r⁻¹)

end

class InstallTheory : Prop where
  energy_laws [Zoom] : EnergyLaws
  osc_laws [Zoom] : OscLaws
  install [Zoom] (q : K) {u : K} (hu : 0 < u) : Install q u

  /-- Exact isometry property. -/
  kip2_inst_wide [Zoom] {p : ℝ} (hp : 0 < p)
      {u : K} {U : ℝ} (hu : Narrow (10^6 * p) U u) (q : K)
      {x y : Rad} (hx : Band (U-10*p) x) (hy : RadBand p y) :
    kip2 (inst q u y) (inst q u x) = kip2 y x

  /-- Orthogonality of cells. -/
  kip2_inst_across_wide [Zoom] {p : ℝ} (hp : 0 < p)
      {u v : K} {U V : ℝ} (hu : Narrow (10^6 * p) U u) (hv : Narrow (10^6 * p) V v)
      {q q' : K} {r : ℝ} (hr : r ≤ V/2) (ha : Across r q q')
      {x y : Rad} (hx : Band ((U+V)/2 - r - 10*p) x) (hy : RadBand p y) :
    kip2 (inst q' v y) (inst q u x) = 0

  /-- Testing with annular packets suffices. -/
  detect_band [Zoom] {p : ℝ} (hp : 0 < p)
      {x : Rad} (hx : Band p x) (he : helic x) :
    ∃ y, RadSmall (10*p) y ∧ (rflip x = x → rflip y = y) ∧ kip2 y x = (knorm2 x : KC)

  integral_radBand [Zoom] {X R : Type} [Reps X R] (μ : MeasureZ X) [μ.Finite]
      {x : X → Rad} {p : ℝ}
      (hx : ∀ t ∈ μ.set, RadBand p (x t))
      (lx : LiftPacket x μ.set) :
    RadBand p (fun z => ∫ᶻ t, x t z ∂μ)

  inst_integral [Zoom] {X R : Type} [Reps X R] (μ : MeasureZ X) [μ.Finite]
      {x : X → Rad} {p : ℝ}
      (hx : ∀ t ∈ μ.set, Band p (x t))
      (lx : LiftPacket x μ.set)
      (q : K) {u : K} (hu : 0 < u) :
    inst q u (fun z => ∫ᶻ t, x t z ∂μ) =
      fun z => ∫ᶻ t, inst q u (x t) z ∂μ

  lifts_inst [Zoom] {X R : Type} [Reps X R] {s : Set X}
      {q u : X → K} {x : X → Rad}
      {U p : ℝ} (hu : ∀ t ∈ s, 0 < u t ∧ Price (-U) (u t) ∧ Price (-U) (u t)⁻¹)
      (hx : ∀ t ∈ s, Band p (x t))
      (lq : LiftsOn q s) (lu : LiftsOn u s) (lx : LiftPacket x s) :
    LiftPacket (fun t => inst (q t) (u t) (x t)) s

  arc_inst [Zoom] {q u : K → K} {x : K → Rad} {p U : ℝ}
      (hp : 0 ≤ p) (hu : 0 < u 0) (iu : ExactPrice U (u 0))
      (du : ∀ t ∈ delta, High (2*p) (u t / u 0 - 1))
      (dq : ∀ t ∈ delta, High (2*p+|U|) (q t - q 0))
      (hx : ∀ t ∈ delta, Band p (x t))
      (aq : Arc q) (au : Arc u) (ax : Arc x) :
    Arc (fun t => inst (q t) (u t) (x t))

export InstallTheory (energy_laws osc_laws install kip2_inst_wide kip2_inst_across_wide detect_band
  integral_radBand inst_integral lifts_inst arc_inst)

variable [Zoom] [InstallTheory]

/-- Exact isometry property. -/
theorem kip2_inst {p : ℝ} (hp : 0 < p)
    {x y : Rad} (hx : Band p x) (hy : RadBand p y)
    {u : K} {U : ℝ} (hu : Narrow (10^6 * p) U u) (q : K) :
    kip2 (inst q u y) (inst q u x) = kip2 y x := by
  have h : p ≤ U-10*p := by linarith only [hp, hu.width]
  exact kip2_inst_wide hp hu q (hx.mono h h) hy

/-- Orthogonality of cells. -/
theorem kip2_inst_across {p : ℝ} (hp : 0 < p)
    {x y : Rad} (hx : Band p x) (hy : RadBand p y)
    {u v : K} {U V : ℝ} (hu : Narrow (10^6 * p) U u) (hv : Narrow (10^6 * p) V v)
    {q q' : K} (ha : Across ((min U V)/2) q q') :
    kip2 (inst q' v y) (inst q u x) = 0 := by
  have hr : min U V / 2 ≤ V/2 := by linarith only [min_le_right U V]
  have h : p ≤ (U+V)/2 - min U V / 2 - 10*p := by
    linarith only [hp, hr, hu.width]
  exact kip2_inst_across_wide hp hu hv hr ha (hx.mono h h) hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

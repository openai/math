module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.Signal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Leibniz
import OAI.Analysis.NormEstimates.Absorption

/-!
# Transport identities between the core and exit sections
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField
open scoped FastPack FastCol

variable [Scale]

/-!
## Canonical momentum algebra before damping

In a particle bundle at area coordinate `Y`, before
speed-damping begins, we work at fixed speed. We introduce
the canonical momenta (`kz`, `ka`), subtracting the axial
base speed. Compared to axial perturbation and angular momentum
they include slope corrections from the radial motion.

These satisfy a closed-curl transport equation with a divergence
form; after showing zero curl we get simpler, scalar-forced equations.
Here is the algebra.
-/

section

open Packet Compact

/-- Axial velocity perturbation, angular velocity,
area coordinate and reduced pressure. -/
structure Boat where
  b : Qpkt
  v : Qpkt
  Y : Qpkt
  P : Qpkt

namespace Boat

variable (w : Boat)

/-- Material derivative before damping. `travel` is free transport (∂t + speed ∂z). -/
def move : Qpkt →L[𝓒] Qpkt := travel + w.b • dz + w.v • da

lemma move_def (f) : w.move f = travel f + w.b * dz f + w.v * da f := rfl

/-- Angular momentum. -/
def s := 2 * w.Y * w.v
def inv := Ring.inverse (2 * w.Y)

/-- Material derivative of the area coordinate. -/
def H := w.move w.Y

/-- Radial velocity divided by radius. -/
def R := w.inv * w.H

/-- Radial component of acceleration divided by radius. -/
def rr := w.inv * w.move w.H - w.R ^ 2 - w.v ^ 2

def kz := w.b + w.R * dz w.Y
def ka := w.s + w.R * da w.Y
def curl := dz w.ka - da w.kz

/-- Kinetic energy relative to the axial base speed. -/
def kinetic := (2 : 𝓒)⁻¹ • w.b ^ 2 + w.Y * (w.R ^ 2 + w.v ^ 2)
def flux := w.kinetic - w.kz * w.b - w.ka * w.v

/-- Momentum equations before damping. -/
structure Pulls (S : Set Coord) : Prop where
  unit : IsUnit (2 * w.Y)
  axial : Agree S (w.move w.b + w.rr * dz w.Y) (-gz w.P)
  angular : Agree S (w.move w.s + w.rr * da w.Y) (-da w.P)

private lemma move_mul : Leibniz w.move :=
  (Leibniz.axpy travel_mul (pd_mul _) w.b).axpy da_mul _

variable (hy : IsUnit (2 * w.Y))
include hy

private lemma mul_inv : 2 * w.Y * w.inv = 1 := Ring.mul_inverse_cancel _ hy

private lemma radial : w.H = 2 * (w.Y * w.R) := by
  rw [R, ← mul_assoc, ← mul_assoc, w.mul_inv hy, one_mul]

private lemma rr_eq : w.rr = w.move w.R + w.R ^ 2 - w.v ^ 2 :=
  w.move_mul.radial_left w.Y w.H w.v (map_add ..) hy rfl

section

variable (d : Qpkt →L[𝓒] Qpkt)
  (hd : ∀ f g, d (f * g) = d f * g + f * d g)
include hd

private lemma d_kinetic :
    d w.kinetic = w.b * d w.b + w.s * d w.v +
      (w.v ^ 2 - w.R ^ 2) * d w.Y + w.R * d w.H := by
  have e : d ((2 : 𝓒)⁻¹ • w.b ^ 2) = w.b * d w.b := by
    rw [map_smul, sq, hd, mul_comm (d w.b), ← two_smul 𝓒, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : 𝓒) ≠ 0), one_smul]
  rw [kinetic, map_add, e, w.radial hy, two_mul, s]
  simp only [sq, hd, map_add]
  ring

variable (dt' : ∀ f, d (travel f) = travel (d f))
  (dz' : ∀ f, d (dz f) = dz (d f))
  (da' : ∀ f, d (da f) = da (d f))
include dt' dz' da'

/-- Key identity: adding to the surface equation gives a canonical one,
i.e., evolution with Lie derivative of the momentum covector and
a gradient source. -/
private lemma slope :
    w.move (w.R * d w.Y) + w.kz * d w.b + w.ka * d w.v =
      w.rr * d w.Y + d w.kinetic := by
  have e : d w.H = w.move (d w.Y) + d w.b * dz w.Y + d w.v * da w.Y := by
    rw [H, move_def, map_add, map_add, dt', hd, hd, dz', da', move_def]
    ring
  rw [move_mul, w.d_kinetic hy d hd, e, w.rr_eq hy, kz, ka]
  ring

private lemma step (f k : Qpkt) (hk : f + w.R * d w.Y = k) :
    travel k =
      w.move f + w.rr * d w.Y + d w.flux + w.b * (d w.kz - dz k) + w.v * (d w.ka - da k) := by
  have e : travel k = w.move f + w.move (w.R * d w.Y) - w.v * da k - w.b * dz k := by
    rw [← map_add, hk, move_def]; abel
  rw [e, flux, map_sub, map_sub, hd, hd]
  linear_combination w.slope hy d hd dt' dz' da'

end

omit hy
variable {S : Set Coord} {w}

lemma Pulls.kz (h : w.Pulls S) :
    Agree S (travel w.kz) (-gz w.P + dz w.flux + w.v * w.curl) := by
  have e := w.step h.unit dz (pd_mul _) dz_travel (fun _ => rfl) (pd_da _) w.b w.kz rfl
  rw [e, sub_self, mul_zero, add_zero]
  exact (h.axial.add (.refl _ _)).add (.refl _ _)

lemma Pulls.ka (h : w.Pulls S) :
    Agree S (travel w.ka) (-da w.P + da w.flux - w.b * w.curl) := by
  have e := w.step h.unit da da_mul da_travel (fun _ => (pd_da ..).symm) (fun _ => rfl) w.s w.ka rfl
  rw [e, sub_self, mul_zero, add_zero, ← neg_sub (dz w.ka), mul_neg, ← sub_eq_add_neg]
  exact (h.angular.add (.refl _ _)).sub (.refl _ _)

lemma Pulls.curl (h : w.Pulls S) (hs : IsOpen S) :
    Agree S (travel w.curl) (-(dz (w.b * w.curl) + da (w.v * w.curl))) := by
  have e := (h.ka.dz hs).sub h.kz.da
  simp only [dz_travel, da_travel, map_add, map_neg, map_sub, da_gz, pd_da] at e
  rw [Boat.curl, map_sub]
  have alg {G : Type} [AddCommGroup G] (x y z : G) : x - y - (x + z) = -(y + z) := by abel
  exact e.trans (.of_eq (alg ..))

end Boat
end

/-!
## Canonical momentum: closure

Before damping begins, the homogeneous curl equation and quiet
start give closedness. Also angular mean zero for the second
momentum component. We argue by retarded integration with gain.
-/

section

open Packet Compact

open Set

/-- Section after all fluctuating macro pressures are gone,
before speed damping starts. -/
abbrev mid : 𝓡 := cpowN (0.14 + 0.76 * Ex.b)

def throughMid := {z : 𝓡 | ¬ ZRight ‖mid‖ z}

/-- Through the mid section: damping is still off and speed constant. -/
def undamped : Set Coord := Frame.z ⁻¹' throughMid

private lemma throughMid_near {z z' : 𝓡} (hu : z ∈ throughMid)
    (h : ZNear .narrow z z') : z' ∈ throughMid :=
  (h.right_iff (by rw [Width.zMax]; trop)).not.mpr hu

private lemma undamped_open : IsOpen undamped :=
  (clopen_of_stable one_pos (fun _ _ hu h => throughMid_near hu (.of_one h.le))).isOpen.preimage
    Frame.z.continuous

private lemma undamped_left {x x'} (hx : x ∈ undamped) (h : Frame.z x' ≤ Frame.z x) :
    x' ∈ undamped :=
  fun hr => hx (hr.of_le h)

namespace Boat

abbrev leftCost := Real.exp (-0.287)

/-- Hypotheses for closedness. `zGain` tracks retarded integration loss
(important for far-left contributions). -/
structure Early (w : Boat) : Prop extends w.Pulls undamped where
  quiet_z : Silent w.kz
  quiet_a : Silent w.ka
  small {x} (hx : x ∈ qSlab.dom) (hu : x ∈ undamped) :
    max ‖ev x w.b‖ ‖ev x w.v‖ ≤ leftCost * zGain (Frame.z x)

lemma da_price (f : Qpkt) (l x) : ‖da f l x‖ ≤ ‖f l x‖ := by
  change ‖Label.im l * f l x‖ ≤ _
  trop [Label.norm_im_le l]

namespace Early

variable {w : Boat}

private def Cost (w : Boat) (M : ℝ) : Prop :=
  ∀ x ∈ qSlab.dom, x ∈ undamped → ‖ev x w.curl‖ ≤ M

private lemma transport (hw : w.Early) {M} (hM : Cost w M)
    (l : Label) {x} (hx : x ∈ qSlab.dom) (hu : x ∈ undamped) :
    min ‖emissionTimescale‖ ‖Frame.z x‖ * ‖travel w.curl l x‖ ≤ Real.exp (-0.005) * M := by
  let R := leftCost * zGain (Frame.z x)
  have pair {x'} (hx' : x' ∈ qSlab.dom) (hz : ZNear .narrow (Frame.z x) (Frame.z x'))
      (f : Qpkt) (hf : f = w.b ∨ f = w.v) : ‖(f * w.curl) l x'‖ ≤ R * M := by
    have hu' : x' ∈ undamped := throughMid_near hu hz
    have hs := hw.small hx' hu'
    rw [hz.zGain] at hs
    refine ((ev x' (f * w.curl)).norm_apply_le l).trans ?_
    rw [map_mul]
    unfold R
    rcases hf with rfl | rfl <;> trop [hs, hM _ hx' hu']
  have hd : ‖dz (w.b * w.curl) l x‖ ≤ ‖K‖ * (R * M) :=
    TrigonometricField.dz_point hx
      (fun _ hz hx' => pair hx' (.of_K (by simpa using hz.le)) _ (.inl rfl))
  have ha := (da_price ..).trans (pair hx (.refl ..) _ (.inr rfl))
  rw [hw.curl undamped_open l x hx hu]
  change _ * ‖-(dz (w.b * w.curl) l x + da (w.v * w.curl) l x)‖ ≤ _
  unfold R zGain zSpan at hd ha
  trop [hd, ha, (norm_nonneg _).trans (hM x hx hu)]

/-- Before damping the curl vanishes. Its free transport derivative
uses the assumed budget times the velocity size times K (Bernstein),
so retarded integration returns an improved budget. -/
theorem closed (hw : w.Early) : Agree undamped (dz w.ka) (da w.kz) := by
  have test : AbsorptionTest (Cost w) := .all fun _ => .all fun _ => .all fun _ => .bound _
  suffices c : Cost w 0 from fun l x hx hu => sub_eq_zero.mp
    (norm_le_zero_iff.mp (((ev x w.curl).norm_apply_le l).trans (c x hx hu)))
  refine test.absorb_zero (show Real.exp (-0.005) < 1 by trop)
    ⟨‖w.curl‖, fun _ _ _ => norm_ev_le ..⟩ ?_
  intro M _ hM x hx hu
  refine Pack.norm_le (fun l => ?_)
  have hs : Silent w.curl := hw.quiet_a.dz.sub hw.quiet_z.da
  rw [← ret_left hs]
  exact ret_bound hs.travel hx (fun _ hx' he _ _ =>
    hw.transport hM l hx' (undamped_left hu he))

private lemma curl_zero (hw : w.Early) : Agree undamped w.curl 0 := by
  rw [Boat.curl]
  exact (hw.closed.sub (.refl _ _)).trans (.of_eq (sub_self _))

lemma equation_z (hw : w.Early) :
    Agree undamped (travel w.kz) (-gz w.P + dz w.flux) :=
  hw.kz.trans (((Agree.refl _ _).add (hw.curl_zero.mul_left w.v)).trans
    (.of_eq (by rw [mul_zero, add_zero])))

lemma equation_a (hw : w.Early) :
    Agree undamped (travel w.ka) (-da w.P + da w.flux) :=
  hw.ka.trans (((Agree.refl _ _).sub (hw.curl_zero.mul_left w.b)).trans
    (.of_eq (by rw [mul_zero, sub_zero])))

/-- No angular mean in canonical angular momentum. Indeed once curl
vanishes, on an axisymmetric label we have exact free transport. -/
theorem mean_zero (hw : w.Early) {l} (hl : Label.m l = 0)
    {x} (hx : x ∈ qSlab.dom) (hu : x ∈ undamped) :
    w.ka l x = 0 := by
  rw [← ret_left hw.quiet_a]
  refine norm_le_zero_iff.mp (ret_bound hw.quiet_a.travel hx
    (fun x' hx' he _ _ => ?_))
  have hi : Label.im l = 0 := by simp [Label.im, hl]
  rw [hw.equation_a l x' hx' (undamped_left hu he)]
  simp [da_apply, hi]

end Early
end Boat

end

/-!
## Transit between sections

Between the section of the frozen calculation and the section where
the macro inputs are axisymmetric; and from there to the exit for the
wake. Transfer estimates on one component, when transported well by
`travel`.
-/

section

open Label Packet Compact Set

open HarmonicTransfer.Frame

/-- Exit section. -/
abbrev endZ : 𝓡 := Bs / 2

/-- Legs of the journey: first (core cut to mid), last (mid to exit).
We work in fatter intervals than point-to-point. -/
structure Leg where
  lo : 𝓡
  hi : 𝓡
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  le : ‖lo‖ ≤ ‖hi‖
  min : ‖edge‖ ≤ ‖lo‖
  max : ‖hi‖ ≤ ‖Bs‖

abbrev first : Leg :=
  ⟨edge, mid, cpowN_pos _, cpowN_pos _, by trop, le_rfl, by trop⟩
abbrev last : Leg :=
  ⟨mid, endZ, cpowN_pos _, div_pos (cpowN_pos _) (by norm_num),
    by trop, by trop, by trop⟩

namespace Leg

def range (l : Leg) : Set 𝓡 := {u | 0 < u ∧ ‖l.lo‖ ≤ ‖u‖ ∧ ‖u‖ ≤ ‖l.hi‖}

lemma lo_mem (l : Leg) : l.lo ∈ l.range := ⟨l.lo_pos, le_rfl, l.le⟩
lemma hi_mem (l : Leg) : l.hi ∈ l.range := ⟨l.hi_pos, l.le, le_rfl⟩

lemma connected (l : Leg) : OrdConnected l.range := by
  constructor
  rintro u ⟨hu, h, _⟩ v ⟨_, _, g⟩ r ⟨a, b⟩
  have hr := hu.trans_le a
  exact ⟨hr, h.trans (norm_mono hu.le a), (norm_mono hr.le b).trans g⟩

lemma near {l : Leg} {u v} (h : u ∈ l.range) (g : ZNear .narrow u v) : v ∈ l.range :=
  have r : Width.narrow.zMax⁻¹ < ‖u‖ :=
    lt_of_lt_of_le (by rw [Width.zMax]; trop) (l.min.trans h.2.1)
  ⟨g.pos r h.1, (g.norm r).symm ▸ h.2⟩

end Leg

/-- Costing q-derivatives by the inverse of this radius is cheap
enough for our perturbation argument (`post`). -/
abbrev speedRadius : ℝ := Real.exp (-0.281)

/-- Restriction to one leg, one slow-time step, one speed patch. -/
structure Box (r : Leg) (τ q : 𝓡) (x : Coord) : Prop where
  dom : x ∈ qSlab.dom
  zone : z x ∈ r.range
  time : ‖t x - τ‖ < ‖sig‖⁻¹
  band : ‖x.2 - q‖ < speedRadius

variable {r : Leg} {τ q : 𝓡} {l : Label} {x : Coord} {M : ℝ}

lemma Box.setZ (hx : Box r τ q x) {u} (hu : u ∈ r.range) : Box r τ q (setZ x u) :=
  ⟨Panel.setZ_dom hx.dom, by rwa [z_setZ], by rw [t_setZ]; exact hx.time,
    by rw [setZ_prod]; exact hx.band⟩

lemma Box.setT (hx : Box r τ q x) {s} (hs : s ∈ timeTile.dom) (h : ‖s - t x‖ < ‖sig‖⁻¹) :
    Box r τ q (setT x s) :=
  ⟨Panel.setT_dom hx.dom hs, by rw [z_setT]; exact hx.zone,
    by rw [t_setT]; exact um_trans_lt h hx.time, by rw [setT_prod]; exact hx.band⟩

lemma Box.qnorm (hx : Box r τ q x) : ‖x.2‖ = 1 := norm_of_mem_qBand hx.dom.2

lemma Box.undamped (hx : Box first τ q x) : x ∈ undamped :=
  fun h => h.1.not_ge hx.zone.2.2

variable {f : Qpkt}

lemma Box.dz_bound (hx : Box r τ q x) (h : ∀ x, Box r τ q x → ‖f l x‖ ≤ M) :
    ‖dz f l x‖ ≤ ‖K‖ * M :=
  TrigonometricField.dz_point hx.dom (fun _ hu _ => h _ (hx.setZ (Leg.near hx.zone (.of_K hu.le))))

lemma Near.slide (h : Near q l) {v} (hv : ‖v - q‖ ≤ ‖B‖⁻¹) : Near v l := by
  refine um_trans_lt ?_ h
  rw [← mul_sub]
  trop [hv, norm_k_le l]

lemma Near.change (h : Near q l) {v} (hv : ‖v - q‖ < speedRadius) : Near v l :=
  h.slide (by trop [hv])

/-- Second leg: every compact field supported on near-resonant
labels (the two gauges force this). -/
lemma Box.resonant (hx : Box last τ q x) (hf : CompactSym .narrow f)
    (hl : f l x ≠ 0) : Near q l := by
  have hg : Near x.2 l := by
    have h : ‖mid‖ ≤ ‖z x‖ := hx.zone.2.1
    refine lt_of_le_of_lt ((hf l).overlap hx.dom hl) ?_
    unfold Width.zMax phaseRate
    trop [h]
  exact hg.change (by rw [norm_sub_rev]; exact hx.band)

/-- Unchirped coefficient. -/
def ping (f : Qpkt) (l : Label) (x : Coord) :=
  dechirp f l (t x) (z x) x.1.2 x.2

lemma ping_eq (f : Qpkt) (l x) :
    ping f l x = wave (ω l * t x + -(ω l / x.2) * z x) * f l x := rfl

lemma norm_ping (f : Qpkt) (l x) : ‖ping f l x‖ = ‖f l x‖ := by simp [ping_eq]

lemma norm_ping_sub (f g : Qpkt) (l x) :
    ‖ping f l x - ping g l x‖ = ‖(f - g) l x‖ := by
  simp [ping_eq, ← mul_sub]

/-- Target for `travel` relative to the main budget;
after multiplying by leg length we still save `loss`. -/
abbrev driveCost : ℝ := Real.exp (-0.147)
abbrev loss : ℝ := Real.exp (-0.006)

/-- Well-transported coefficient. -/
structure Transit (r : Leg) (τ q : 𝓡) (f : Qpkt) (l : Label) (M : ℝ) : Prop where
  compact : CompactSym .narrow f
  bound : ∀ {x}, Box r τ q x → ‖f l x‖ ≤ M
  drive : ∀ {x}, Box r τ q x → ‖travel f l x‖ ≤ driveCost * M

namespace Transit

private lemma frozen (h : Transit r τ q f l M) (hx : Box r τ q x) :
    ‖x.2 * dz f l x - cI * ω l * f l x‖ ≤ driveCost * M := by
  have ht : ‖dt f l x + cI * ω l * f l x‖ ≤ ‖sig‖ * M :=
    (h.compact l).t.dt_add hx.dom (fun _ hs hs' => h.bound (hx.setT hs' hs))
  have hd := h.drive hx
  rw [travel_at _ _ hx.dom] at hd
  rw [← add_sub_add_left_eq_sub _ _ (dt f l x)]
  trop [ht, hd]

/-- Transfer of spin, after dechirping. Here `f` can be any well-transported field.
Slow-time Bernstein gave the same budget on the frozen transport derivative,
so just integrate after dechirping. -/
theorem cross (h : Transit r τ q f l M) (hx : Box r τ q x) :
    ‖ping f l x - ping f l (setZ x r.lo)‖ ≤ loss * M := by
  suffices e : ‖ping f l (setZ x (z x)) - ping f l (setZ x r.lo)‖ ≤
      ‖z x - r.lo‖ * (driveCost * M) by
    rw [setZ_same] at e
    exact e.trans (by trop [h.bound hx, r.max, hx.zone.2.2, r.le])
  simp only [setZ_prod, setZ_base]
  refine Frozen.propagation hx.dom.1.1.1 hx.dom.1.2 hx.dom.2 _ (fun u hu => ?_)
  simpa only [setZ_prod, setZ_base] using
    h.frozen (hx.setZ (r.connected.uIcc_subset r.lo_mem hx.zone hu))

/-- If off resonance, this coefficient is small. Indeed it has a slow
envelope for the original carrier too; see compact frozen gain. -/
theorem off (h : Transit r τ q f l M) (hn : ¬ Near q l) (hx : Box r τ q x) :
    ‖f l x‖ ≤ loss * M := by
  have ge : 1 ≤ ‖k l * x.2 - ω l‖ :=
    le_of_not_gt (fun hg => hn (Near.change hg (by rw [norm_sub_rev]; exact hx.band)))
  have gain : ‖k l * x.2 - ω l‖ * ‖f l x‖ ≤ driveCost * M := by
    refine h.compact.frozen_gain hx.dom (lt_of_lt_of_le ?_ ge) (fun u hu => ?_)
    · exact show ‖rho‖ < 1 from by trop
    simpa only [setZ_prod] using h.frozen (hx.setZ (Leg.near hx.zone (.of_small hu.le)))
  trop [ge, gain, h.bound hx]

end Transit

/-- Speed Bernstein via compact-symbol radial (joint z,q) derivatives. -/
lemma Box.dq_bound (hx : Box r τ q x) (hf : CompactSym .narrow f)
    (h : ∀ x, Box r τ q x → ‖f l x‖ ≤ M) :
    ‖dq f l x‖ ≤ speedRadius⁻¹ * M := by
  have arm : ‖arm x‖ ≤ ‖Bs‖ := (arm_le x).trans (hx.zone.2.2.trans r.max)
  have rad : ‖TrigonometricField.pd (radial x) (f l) x‖ ≤ M * speedRadius⁻¹ := by
    refine ((hf l).rad.promote hx.dom ?_ (fun s hs hy => h _ ⟨hy, ?_, ?_, ?_⟩)).pd.val
    · change radialRate _ _ ≤ _
      simp [radialRate]
      trop
    · apply Leg.near hx.zone
      apply ZNear.of_one
      rw [map_add, map_smul, z_radial, add_sub_cancel_left]
      trop [hs, arm]
    · simpa only [radial_eq, map_add, map_smul, t_ez, t_eQ, smul_zero, add_zero] using hx.time
    · rw [Prod.snd_add, Prod.smul_snd, snd_radial, add_sub_right_comm]
      trop [hs, hx.band, hx.qnorm]
  refine (speed_trade hx.dom (f l)).trans (max_le (rad.trans_eq (mul_comm ..)) ?_)
  change ‖Compact.arm x‖ * ‖dz f l x‖ ≤ _
  trop [arm, hx.dz_bound h, h x hx]

/-! ### Spin after axisymmetry

Here we have good transport on the angular spin itself since
the exterior pressure and macro are axisymmetric. Before
axisymmetry we'll transport the canonical momenta instead.
-/

/-- On our legs there are no K labels in macro fields. -/
lemma Box.short (hx : Box r τ q x) (hf : Macro .narrow f) (hl : isK l) :
    f l x = 0 :=
  hf.core.short hl hx.dom ((show ‖B‖ / ‖K‖ < ‖edge‖ by trop).trans_le
    (r.min.trans hx.zone.2.1))

/-- On the last leg the macros are axisymmetric. -/
lemma Box.axis (hx : Box last τ q x) (hf : Macro .narrow f) :
    ev x (da f) = 0 := by
  apply Pack.ext
  intro l
  change im l * f l x = 0
  by_cases hl : l = 0
  · simp [hl, im]
  rw [hf.core.outer hl hx.dom (((show ‖B‖ < ‖mid‖ by trop)).trans_le hx.zone.2.1), mul_zero]

namespace Boat

abbrev coarse : ℝ := Real.exp (-0.289)

def drift (w : Boat) := damp * (w.b + speed * Compact.pitch * w.v)

/-- All the evolution hypotheses we'll need through exit. -/
structure Route (w : Boat) : Prop extends w.Early where
  angular_full : ∃ a : Qpkt, w.move w.s + w.drift * dq w.s + a * da w.Y = -da w.P
  comp_b : CompactSym .narrow w.b
  comp_v : CompactSym .narrow w.v
  comp_Y : CompactSym .narrow w.Y
  macro_Y : Macro .narrow w.Y
  macro_P : Macro .narrow w.P
  real : star w.s = w.s
  small_b : ‖w.b‖ ≤ coarse
  small_v : ‖w.v‖ ≤ coarse
  close : ‖2 * w.Y - 1‖ ≤ coarse
  small_t : ‖dt w.Y‖ ≤ coarse
  small_z : ‖dz w.Y‖ ≤ coarse
  small_a : ‖da w.Y‖ ≤ coarse

namespace Route

variable {w : Boat}

/-- No angular mean in angular momentum at mid.
Both features are needed: through mid there is no damping
(so use the canonical case); at mid itself there is no angular slope. -/
lemma mean_mid (hw : w.Route) (hx : Box last τ q x)
    (hz : z x = mid) (hl : m l = 0) : w.s l x = 0 := by
  have e : ev x w.s = ev x w.ka := by
    rw [ka, map_add, map_mul, hx.axis hw.macro_Y, mul_zero, add_zero]
  change ev x w.s l = 0
  rw [e]
  exact hw.mean_zero hl hx.dom (fun h => h.1.not_ge (by rw [hz]))

lemma comp_s (hw : w.Route) : CompactSym .narrow w.s := by
  rw [s, two_mul]
  exact (hw.comp_Y.add hw.comp_Y).mul hw.comp_v

private def Post (w : Boat) (τ q : 𝓡) (M : ℝ) : Prop :=
  ∀ x, Box last τ q x → ∀ l, ‖w.s l x‖ ≤ M

/-- On the last leg the material derivative (including drift)
of angular momentum vanishes. So any budget `M` for its coefficients
means it also transits well with budget `M`. -/
private theorem post (hw : w.Route) (h : Post w τ q M) (l) :
    Transit last τ q w.s l M := by
  refine ⟨hw.comp_s, fun hx => h _ hx l, ?_⟩
  intro x hx
  have dzs : ‖ev x (dz w.s)‖ ≤ ‖K‖ * M :=
    Pack.norm_le (fun i => hx.dz_bound (fun _ hy => h _ hy i))
  have das : ‖ev x (da w.s)‖ ≤ M :=
    Pack.norm_le fun i => (da_price ..).trans (h _ hx i)
  have dqs : ‖ev x (dq w.s)‖ ≤ speedRadius⁻¹ * M :=
    Pack.norm_le (fun i => hx.dq_bound hw.comp_s (fun _ hy => h _ hy i))
  have drift : ‖w.drift‖ ≤ ‖B‖⁻¹ * coarse := by
    unfold Boat.drift
    trop [norm_damp, hw.small_b, norm_speed, Compact.norm_pitch, hw.small_v]
  obtain ⟨a, hspin⟩ := hw.angular_full
  rw [move_def] at hspin
  apply ((ev x (travel w.s)).norm_apply_le l).trans
  rw [add_assoc, add_assoc, add_assoc] at hspin
  rw [eq_sub_of_add_eq hspin]
  simp only [map_sub, map_neg, map_add, map_mul, hx.axis hw.macro_Y, hx.axis hw.macro_P]
  trop [das, dzs, dqs, (norm_ev_le x _).trans hw.small_b,
    (norm_ev_le x _).trans hw.small_v, (norm_ev_le x _).trans drift]

/-- Second-leg bootstrap: spin transported on the scale of its input
at mid. Indeed the free transport derivative is small by viewing
the correction to free transport as a perturbation. Here box-local
Bernstein is used also on the speed variable. -/
theorem post_cross (hw : w.Route) (hM : 0 ≤ M)
    (h : ∀ x, Box last τ q x → z x = mid → ∀ l, ‖w.s l x‖ ≤ M) :
    Transit last τ q w.s l M := by
  apply hw.post
  have test : AbsorptionTest (Post w τ q) := .all fun _ => .all fun _ => .bounds _
  refine test.absorb_max hM (show loss < 1 by trop)
    ⟨‖w.s‖, fun _ _ _ => norm_at_le ..⟩ ?_
  intro N _ p x hx l
  rw [← norm_ping]
  have h0 : ‖ping w.s l (setZ x last.lo)‖ ≤ M := by
    rw [norm_ping]
    exact h _ (hx.setZ last.lo_mem) (z_setZ ..) _
  trop [h0, (hw.post p l).cross hx]

end Route
end Boat

end

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff.PoseJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.PaleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapQuad

/-!
# Generator packets and first differences

Reflecting stability proof. Look at how the Poincaré operators
act on fan packets with action-adapted transverse profiles.
See ADS (hstable, pose calculations). Here we include the
transition dilation as frequency changes. We obtain a pole
expansion, and estimates through first frequency differences
of the remainder. Applications already here:

* Extracting the contrast of a motion sideband and its physical
  conjugate, crucial for measuring a phase-sensitive variation
  with the singular phase columns.
* Horizontal-boost Ward errors: applying the centered boost to
  a dyad, then sampling against direct probes like the potential
  or a distinct-chamber direct term. This can be controlled by
  fixed-profile frequency differences through second order.
  `Transfer.Samples.beat` says that on horizontal signal pairs
  the reading becomes a constant multiple of momentum, modulo
  a small error.
* We also record how vertical motions on the primary have a
  leading profile of odd latitude parity (assuming price on
  the parity defect of the primary profile).

See `packet` (action norm ~plume), `tack_packet` (operator on
one sideband to another), `braid_price` and `braid_diff`
(estimates), `contrast`. `stock`: primary packet profile;
`canvas`: in geometric screen coordinates; `motion`:
primary variation; `spar`: its (action-normalized) profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Mem WGeo Fan Ward
open scoped ComplexConjugate

open scoped ZoomCalc.FPrice ZoomCalc.KRing

-- Common toolkit; allow it throughout.

set_option linter.unusedSectionVars false
section
variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Module KC B] [UnitaryCart B] [IsScalarTower K KC B]

lemma kipK_left (c : K) (u v : A → B) :
    kip2 (c • u) v = ↑c * kip2 u v := by
  rw [← IsScalarTower.algebraMap_smul KC, kip2_smul_left, KC.algebraMap_apply, KC.conj_ofK]

lemma kipK_right (c : K) (u v : A → B) :
    kip2 u (c • v) = ↑c * kip2 u v := by
  rw [← IsScalarTower.algebraMap_smul KC, kip2_smul_right, KC.algebraMap_apply]

end

variable [JetKit] [Request] [Design] [Block]

/-! ## Generator linearity on tubes -/
namespace Gen

@[simp] theorem twin_twin (d : Gen) : d.twin.twin = d := by cases d <;> simp [twin]

theorem law (d : Gen) (hd : d ≠ .dilation) (t : K) :
    Law (d.go t) (d.twin.go t) := by
  cases d
  · exact law_aft
  · contradiction
  · simpa only [go, twin, star_liftZ] using law_zed liftZ
  · simpa only [go, twin, star_liftZ] using law_roc liftZ
  · simpa only [go, twin, ← star_circ] using law_zed (circ _)
  · simpa only [go, twin, ← star_circ] using law_heel (circ _) t
  · simpa only [go, twin, ← star_circ] using law_rot (circ _)

variable {u v : Rad}

theorem skew (hu : SoftZ u) (hv : SoftZ v) (d : Gen) (t : K) :
    kip2 u (d.go t v) = -kip2 (d.twin.go t u) v := by
  by_cases hd : d = .dilation
  · subst d
    simp only [go, twin, Pi.sub_apply, Pi.smul_apply, kip2_sub_left, kip2_sub_right,
      kipK_left, kipK_right, dilate_skew hu hv, law_aft.skew hu hv]
    ring
  exact (d.law hd t).skew hu hv

variable {p : ℝ} {s : RayRow}

theorem go_add (hs : RowGood p s) (hu : Tube p s u) (hv : Tube p s v) (d : Gen) (t : K) :
    d.go t (u+v) = d.go t u + d.go t v := by
  have hav := Tube.locus.add hu hv
  apply KIPTheory.kip2_ext (d.tube hs hav t).ess.1
    (Tube.locus.add (d.tube hs hu t) (d.tube hs hv t)).ess.1
  intro w hw
  rw [kip2_add_right, skew hw hav.ess.1, skew hw hu.ess.1, skew hw hv.ess.1, kip2_add_right]
  abel

theorem go_smul (hs : RowGood p s) (hu : Tube p s u) (d : Gen) (t : K) (z : KC) :
    d.go t (z • u) = z • d.go t u := by
  have hz := Tube.locus.smul hu z
  apply KIPTheory.kip2_ext (d.tube hs hz t).ess.1 (Tube.locus.smul (d.tube hs hu t) z).ess.1
  intro w hw
  rw [kip2_smul_right, skew hw hz.ess.1, skew hw hu.ess.1, kip2_smul_right, mul_neg]

theorem go_smulK (hs : RowGood p s) (hu : Tube p s u) (d : Gen) (t c : K) :
    d.go t (c • u) = c • d.go t u := by
  rw [← IsScalarTower.algebraMap_smul KC, go_smul hs hu, IsScalarTower.algebraMap_smul]

end Gen

variable [QuadTheory]

/-! ## Dilation transition -/

variable {p q : ℝ} {u v : Screen}

lemma band_dil (hu : Band 0 u) {s} (hs : ExactPrice 0 s) :
    Band 0 (qDil s u) := by
  simpa only [sub_zero, add_zero] using QuadTheory.phaseBand_qDil hu hs

lemma price_dil (hu : Price p u) {s} (hs : ExactPrice 0 s) :
    Price p (qDil s u) := by simpa using QuadTheory.price_qDil hu hs.low

lemma dil_diff (hu : Band 0 u) (pu : Price p u) {s t}
    (hs : ExactPrice 0 s) (ht : ExactPrice 0 t) (hd : Price q (s-t)) :
    Price (p+q) (qDil s u - qDil t u) := by
  intro y
  by_cases hy : Price (-0) y
  · have he : Price q (s⁻¹ • y - t⁻¹ • y) := by
      have hy' : Price (-0) y := hy
      fprice +diff [hd, hs, ht, hy']
    rw [Pi.sub_apply, qDil, qDil]
    rw [← sub_add_sub_cancel _ (t⁻¹ • u (s⁻¹ • y)), ← sub_smul, ← smul_sub]
    fprice +diff [hu.price_sub pu he, pu, hd, hs, ht]
  rw [Pi.sub_apply]
  exact ((band_dil hu hs).sub (band_dil hu ht)).eq_zero hy ▸ Price.zero

variable [Book] [Loom] [Prime]

/-- Packet with action norm plume times that of input profile u. -/
def packet (i : Side) (k : K) (b : Bool) (u : Screen) : Rad :=
  plume • Pale.ray i k b u

def scale (i : Side) (k : K) : K :=
  K.sqrt (radius i * f0 i k)

def enter (i : Side) (k : K) : Screen → Screen :=
  qDil (scale i k)⁻¹

def leave (i : Side) (k : K) : Screen → Screen :=
  qDil (scale i k)

lemma key_f (i j k) : (Pale.key i j).f (g i k) = f0 i k := by
  change g i k / Pose.beta i = _
  rw [f0, div_eq_mul_inv, mul_comm]

lemma key_D (i j k) : ((Pale.key i j).bowl (g i k)).D 0 = scale i k := by
  rw [scale, ← key_f i j k]; rfl

lemma env (i j u k) : (Pale.key i j).env u (g i k) = enter i k u := by
  rw [Sideband.Key.env, key_D]; rfl

lemma packet_wrap (i k b u) : packet i k b u = wrap i k b (enter i k u) := by
  rw [packet, Pale.ray, smul_inv_smul₀ plume_pos.ne', env]

def packetMap (i : Side) (k : K) (b : Bool) : Screen →ₗ[KC] Rad where
  toFun := packet i k b
  map_add' u v := by simp only [packet_wrap, enter, qDil_add_state, wrap_add]
  map_smul' c u := by simp only [packet_wrap, enter, qDil_smul, wrap_smul, RingHom.id_apply]

lemma packet_add (i k b u v) : packet i k b (u+v) = packet i k b u + packet i k b v :=
  map_add (packetMap i k b) ..

lemma packet_smul (i k b) (z : KC) (u) : packet i k b (z • u) = z • packet i k b u :=
  map_smul (packetMap i k b) ..

lemma packet_k (i k b) (z : K) (u) : packet i k b (z • u) = z • packet i k b u :=
  (packetMap i k b).map_smul_of_tower ..

lemma ray_eq (i k b u) : Pale.ray i k b u = plume⁻¹ • packet i k b u := by
  rw [packet, inv_smul_smul₀ plume_pos.ne']

variable [Rotor] [Through] [FanTheory] [Pale.Theory]
variable {k l : K}

lemma radius_pos (i) : 0 < radius i := abs_pos.mpr (beta_cost i).ne_zero

lemma f0_pos (i) (hk : GoodK k) : 0 < f0 i k := by
  have a : 0 < freq i k / Pose.beta i := (fan_tuned i hk).row.positive 0
  rw [f0, g, mul_comm, mul_assoc, ← div_eq_mul_inv]
  exact mul_pos plank_pos a

lemma f0_cost (i) (hk : GoodK k) : ExactPrice 0 (f0 i k) := by
  unfold f0; fprice [g_cost i hk]
  exact (beta_cost i).ne_zero

lemma scale_pos (i) (hk : GoodK k) : 0 < scale i k :=
  K.sqrt_pos.mpr (mul_pos (radius_pos i) (f0_pos i hk))

lemma scale_sq (i) (hk : GoodK k) : scale i k ^ 2 = radius i * f0 i k :=
  K.sq_sqrt (mul_pos (radius_pos i) (f0_pos i hk)).le

lemma scale_cost (i) (hk : GoodK k) : ExactPrice 0 (scale i k) := by
  unfold scale
  simpa only [add_zero, zero_div] using
    ((radius_cost i).mul (f0_cost i hk)).sqrt (mul_pos (radius_pos i) (f0_pos i hk)).le

lemma scale_inv (i) (hk : GoodK k) : ExactPrice 0 (scale i k)⁻¹ := by
  simpa only [neg_zero] using (scale_cost i hk).inv

lemma freq_sub (i k l) : freq i k - freq i l = k-l := add_sub_add_left_eq_sub ..

lemma g_sub (i k l) : g i k - g i l = plank*(k-l) := by
  rw [g, g, ← mul_sub, freq_sub]

lemma g_diff (i) (hd : Price 0 (k-l)) : Price (2*pitch) (g i k - g i l) := by
  rw [g_sub]; fprice [hd]

lemma f0_diff (i) (hd : Price 0 (k-l)) : Price (2*pitch) (f0 i k - f0 i l) := by
  rw [f0, f0, ← mul_sub]; fprice [g_diff i hd]

lemma scale_sum (i) (hk : GoodK k) (hl : GoodK l) :
    ExactPrice 0 (scale i k + scale i l) := by
  constructor
  · fprice [scale_cost i hk, scale_cost i hl]
  apply (scale_cost i hk).low.of_abs_le
  rw [abs_of_pos (scale_pos i hk)]
  exact (le_add_of_nonneg_right (scale_pos i hl).le).trans (le_abs_self _)

lemma scale_sub (i) (hk : GoodK k) (hl : GoodK l) :
    scale i k - scale i l =
      radius i * ((Pose.beta i)⁻¹ * (plank*(k-l))) / (scale i k + scale i l) := by
  rw [eq_div_iff (scale_sum i hk hl).ne_zero, mul_comm, ← sq_sub_sq, scale_sq i hk,
    scale_sq i hl, f0, f0, ← g_sub, ← mul_sub, ← mul_sub]

lemma scale_diff (i) (hk : GoodK k) (hl : GoodK l) (hd : Price 0 (k-l)) :
    Price (2*pitch) (scale i k - scale i l) := by
  rw [scale_sub i hk hl]
  fprice [hd, scale_sum i hk hl]

def climb (i : Side) (k : K) (d : Gen) : K :=
  scale i (k+d.step) / scale i k

lemma climb_cost (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step)) :
    ExactPrice 0 (climb i k d) := by
  unfold climb
  simpa only [sub_zero] using (scale_cost i hk').div (scale_cost i hk)

lemma climb_formula (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step)) :
    climb i k d - 1 = radius i * ((Pose.beta i)⁻¹ * (plank*d.step)) /
      ((scale i (k+d.step) + scale i k) * scale i k) := by
  rw [climb, div_sub_one (scale_pos i hk).ne', scale_sub i hk' hk, add_sub_cancel_left,
    div_mul_eq_div_div]

lemma climb_one (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step)) :
    Price (2*pitch) (climb i k d - 1) := by
  rw [climb_formula i d hk hk']
  fprice [step_price d, scale_sum i hk' hk, scale_cost i hk]

lemma climb_diff (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hl : GoodK l) (hl' : GoodK (l+d.step)) (hd : Price 0 (k-l)) :
    Price (4*pitch) (climb i k d - climb i l d) := by
  have h' : Price 0 (k+d.step - (l+d.step)) := by rwa [add_sub_add_right_eq_sub]
  rw [← sub_sub_sub_cancel_right (climb i k d) (climb i l d) 1,
    climb_formula i d hk hk', climb_formula i d hl hl']
  fprice +diff [step_price d, scale_diff i hk hl hd, scale_diff i hk' hl' h',
    scale_cost i hk, scale_cost i hl, scale_sum i hk' hk, scale_sum i hl' hl]
    with [pitch_pos]

lemma enter_leave (i) (hk : GoodK k) (u) : enter i k (leave i k u) = u := by
  rw [enter, leave, ← qDil_mul, inv_mul_cancel₀ (scale_pos i hk).ne', qDil_one]

lemma leave_enter (i) (hk : GoodK k) (u) : leave i k (enter i k u) = u := by
  rw [enter, leave, ← qDil_mul, mul_inv_cancel₀ (scale_pos i hk).ne', qDil_one]

lemma climb_enter (i k d u) :
    leave i (k+d.step) (enter i k u) = qDil (climb i k d) u := by
  rw [enter, leave, climb, div_eq_mul_inv, qDil_mul]

lemma enter_band (i) (hk : GoodK k) (hu : Band 0 u) : Band 0 (enter i k u) :=
  band_dil hu (scale_inv i hk)

lemma leave_band (i) (hk : GoodK k) (hu : Band 0 u) : Band 0 (leave i k u) :=
  band_dil hu (scale_cost i hk)

lemma enter_price (i) (hk : GoodK k) (pu : Price p u) : Price p (enter i k u) :=
  price_dil pu (scale_inv i hk)

lemma leave_price (i) (hk : GoodK k) (pu : Price p u) : Price p (leave i k u) :=
  price_dil pu (scale_cost i hk)

lemma enter_diff (i) (hk : GoodK k) (hl : GoodK l) (hd : Price 0 (k-l))
    (hu : Band 0 u) (pu : Price 0 u) : Price (2*pitch) (enter i k u - enter i l u) := by
  unfold enter
  rw [← zero_add (2*pitch)]
  apply dil_diff hu pu (scale_inv i hk) (scale_inv i hl)
  fprice +diff [scale_cost i hk, scale_cost i hl, scale_diff i hk hl hd]

lemma leave_pair (i) (hk : GoodK k) (hl : GoodK l) (hd : Price 0 (k-l))
    (hv : Band 0 v) (pv : Price p v) (huv : Price (2*pitch+p) (u-v)) :
    Price (2*pitch+p) (leave i k u - leave i l v) := by
  unfold leave
  rw [← sub_add_sub_cancel _ (qDil (scale i k) v), ← qDil_sub_state]
  apply (leave_price i hk huv).add
  rw [add_comm]
  exact dil_diff hv pv (scale_cost i hk) (scale_cost i hl) (scale_diff i hk hl hd)

/-! ## Generator on packets -/

def tack (i : Side) (k : K) (d : Gen) (u : Screen) : Screen :=
  leave i (k+d.step) (sprit i k d (enter i k u))

def braid (i : Side) (k : K) (d : Gen) (u : Screen) : Screen :=
  tack i k d u - (d.pole i * freq i k) • u

def slip (i : Side) (k : K) (d : Gen) (u : Screen) : Screen :=
  qDil (climb i k d) u - u

lemma enter_tack (i) (d : Gen) (hk' : GoodK (k+d.step)) (u) :
    enter i (k+d.step) (tack i k d u) = sprit i k d (enter i k u) :=
  enter_leave i hk' _

lemma tack_packet (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hu : Band 0 u) (b) :
    d.go (Fan.line i).τ (packet i k b u) =
      packet i (k+d.step) (d.change b) (tack i k d u) := by
  rw [packet_wrap, packet_wrap, enter_tack _ _ hk']
  exact (go_wrap i d hk hk' (enter_band i hk hu) b).2

lemma tack_band (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hu : Band 0 u) : Band 0 (tack i k d u) :=
  leave_band i hk' (go_wrap i d hk hk' (enter_band i hk hu) true).1

lemma braid_band (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hu : Band 0 u) : Band 0 (braid i k d u) :=
  (tack_band i d hk hk' hu).sub (hu.const_smul (d.pole i * freq i k))

lemma slip_price (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hu : Band 0 u) (pu : Price p u) : Price (p+2*pitch) (slip i k d u) := by
  have h := dil_diff hu pu (climb_cost i d hk hk') ExactPrice.one (climb_one i d hk hk')
  rw [qDil_one] at h
  exact h

lemma slip_diff (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hl : GoodK l) (hl' : GoodK (l+d.step)) (hd : Price 0 (k-l))
    (hu : Band 0 u) (pu : Price 0 u) :
    Price (4*pitch) (slip i k d u - slip i l d u) := by
  rw [slip, slip, sub_sub_sub_cancel_right, ← zero_add (4*pitch)]
  exact dil_diff hu pu (climb_cost i d hk hk') (climb_cost i d hl hl')
    (climb_diff i d hk hk' hl hl' hd)

lemma braid_eq (i k d u) :
    braid i k d u =
      leave i (k+d.step) (rim i k d (enter i k u)) +
      (d.pole i * freq i k) • slip i k d u := by
  rw [braid, tack, rim, slip, ← climb_enter, leave, qDil_sub_state, qDil_smul, smul_sub]
  exact (sub_add_sub_cancel ..).symm

open scoped Gen

theorem braid_price (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hu : Band 0 u) (pu : Price p u) :
    Price (p-d.loss) (braid i k d u) := by
  rw [braid_eq]
  apply (leave_price i hk' (rim_price i hk (enter_band i hk hu) (enter_price i hk pu) d)).add
  fprice [freq_cost i hk, slip_price i d hk hk' hu pu] with [d.loss_range.1]

theorem braid_diff (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hl : GoodK l) (hl' : GoodK (l+d.step)) (hd : Price 0 (k-l))
    (hu : Band 0 u) (pu : Price 0 u) :
    Price (2*pitch-d.loss) (braid i k d u - braid i l d u) := by
  rw [braid_eq, braid_eq, add_sub_add_comm]
  apply Price.add
  · rw [show 2*pitch-d.loss = 2*pitch+(0-d.loss) by ring]
    apply leave_pair i hk' hl' (by rwa [add_sub_add_right_eq_sub])
      (rim_band i d hl hl' (enter_band i hl hu))
      (rim_price i hl (enter_band i hl hu) (enter_price i hl pu) d)
    rw [← add_sub_assoc, add_zero]
    exact rim_diff i hk hd (enter_band i hk hu) (enter_band i hl hu) (enter_price i hl pu)
      (enter_diff i hk hl hd hu pu) d
  · have e : Price 0 (freq i k - freq i l) := (freq_sub ..).symm ▸ hd
    fprice +diff [e, freq_cost i hl, slip_diff i d hk hk' hl hl' hd hu pu,
      slip_price i d hl hl' hu pu] with [pitch_pos, d.loss_range.1]

/-! ## The two-leg contrast

The sum of matrix elements on a transition and its physical
conjugate *at the same initial frequency* isn't zero: the
conjugate motion would have to start at the shifted frequency for
skew-adjointness. We can now extract the leading defect.
-/

lemma packet_fit (i) (hk : GoodK k) (hu : Band 0 u) (b) :
    Fan.Fit 0 i k b (packet i k b u) := by
  rw [packet_wrap]
  exact (FanTheory.fit_iff hk).mpr ⟨_, enter_band i hk hu, rfl⟩

lemma packet_tube (i) (hk : GoodK k) (hu : Band 0 u) (b) :
    Tube pitch (row i k) (packet i k b u) := by
  have h := (packet_fit i hk hu b).tube; rw [add_zero] at h; exact h

lemma packet_kip (i) (hk : GoodK k) (hu : Band 0 u) (hv : Band 0 v) (b) :
    kip2 (packet i k b u) (packet i k b v) = plank * kip2 u v := by
  rw [packet, packet, kipK_left, kipK_right, Pale.Theory.kip2_ray i hk b hu hv,
    plank, KC.ofK_pow, pow_two, mul_assoc]

lemma go_ray (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hu : Band 0 u) (b) :
    d.go (Fan.line i).τ (Pale.ray i k b u) =
      Pale.ray i (k+d.step) (d.change b) (tack i k d u) := by
  rw [ray_eq, ray_eq, Gen.go_smulK (fan_tuned i hk).row (packet_tube i hk hu b),
    tack_packet i d hk hk' hu]

lemma step_ok (d : Gen) : GoodK d.step := by
  have h (s) : GoodK (shade s) := by
    cases s
    · exact GoodK.one.neg
    · exact GoodK.one
  cases d <;> first | exact GoodK.zero | exact h _

lemma tack_skew (i) (d : Gen) (hk : GoodK k) (hk' : GoodK (k+d.step))
    (hu : Band 0 u) (hv : Band 0 v) :
    kip2 u (tack i k d v) = -kip2 (tack i (k+d.step) d.twin u) v := by
  have e : k+d.step+d.twin.step = k := by simp
  have he : GoodK (k+d.step+d.twin.step) := by rwa [e]
  have h := d.skew (Pale.Theory.fit_ray i hk' (d.change true) hu).ess.1
    (Pale.Theory.fit_ray i hk true hv).ess.1 (Fan.line i).τ
  have b : d.twin.change (d.change true) = true := by cases d <;> rfl
  rwa [go_ray i d hk hk' hv, go_ray i d.twin hk' he hu, e, b,
    Pale.Theory.kip2_ray i hk' _ hu (tack_band i d hk hk' hv),
    Pale.Theory.kip2_ray i hk _ (tack_band i _ hk' he hu) hv] at h

lemma norm_price (hu : Band 0 u) : Price p (knorm2 u) ↔ Price p u := by
  constructor
  · intro h
    simpa only [mul_zero, zero_div, sub_zero] using KIPTheory.price_of_price_knorm2 hu h
  · intro h
    simpa only [mul_zero, zero_div, sub_zero] using KIPTheory.price_knorm2 hu h

lemma kip_price (hu : Band 0 u) (hv : Band 0 v) (pu : Price p u) (pv : Price q v) :
    Price (p+q) (kip2 u v) :=
  hu.integrableZ.price_kip2 hv.integrableZ ((norm_price hu).mpr pu) ((norm_price hv).mpr pv)

lemma tack_eq (i k d u) :
    tack i k d u = braid i k d u + (d.pole i * freq i k) • u :=
  (sub_add_cancel ..).symm

theorem contrast (i) (d : Gen)
    (hu : Band 0 u) (hv : Band 0 v) (pu : Price 0 u) (pv : Price 0 v) :
    Price (2*pitch-d.loss) (
      kip2 u (tack i 0 d v) + kip2 (tack i 0 d.twin u) v -
        (d.pole i * d.step) * kip2 u v) := by
  have a := (step_ok d).neg
  have b : GoodK (-d.step+d.step) := by rw [neg_add_cancel]; exact GoodK.zero
  have c : GoodK (0+d.step) := by rw [zero_add]; exact step_ok d
  have r := braid_diff i d GoodK.zero c a b (by rw [zero_sub, neg_neg]; exact step_price d) hv pv
  have h := kip_price (v:=braid i 0 d v - braid i (-d.step) d v)
    hu ((braid_band i d GoodK.zero c hv).sub (braid_band i d a b hv)) pu r
  rw [zero_add, kip2_sub_right] at h
  refine paint _ ?_ h
  have e := tack_skew i d a b hu hv
  rw [neg_add_cancel] at e
  rw [← neg_eq_iff_eq_neg.mpr e, tack_eq, tack_eq,
    kip2_add_right, kip2_add_right, kip2_smul_right, kip2_smul_right, freq, freq]
  kring +merge

/-! ## Direct probes and horizontal boost transfer

We need a boost variation of a direct probe (often potential or a
fixed other chamber). After subtracting off the leading constant
multiple of energy, the probe on a fixed profile pair has small
*differences* up to second order in angular frequency (`Pale`).
Here we show we can act by the centered horizontal boost and it
remains small, even through one difference. That's crucial when
the tested variation itself carries a pole.

`Leak`: the subtracted probe.
`Signal`: test variations, axial sidebands ±1, with pole parts
matched. After testing the boost variation against this signal
pair, we still have the small remainder (see `Leak.silent`).
-/

namespace Transfer

structure Form (F : Ward.Probe) : Prop where
  add_left (x y z) : F (x+y) z = F x z + F y z
  add_right (x y z) : F x (y+z) = F x y + F x z
  smul_left (c : KC) (x y) : F (c • x) y = conj c * F x y
  smul_right (c : KC) (x y) : F x (c • y) = c * F x y

def sample (F : Ward.Probe) (i : Side) (u v : Screen) (k : K) : KC :=
  F (packet i k true u) (packet i k true v)

structure Leak (F : Ward.Probe) (i : Side) : Prop extends Form F where
  small {u v : Screen} : Sideband.Fit u → Sideband.Fit v → Pale.SmallDiff (sample F i u v)

def listen (i : Side) (F : Ward.Probe) : Ward.Probe :=
  push (Gen.go (Fan.line i).τ (.heel false))
    (Gen.go (Fan.line i).τ (.heel true)) F

/-- A signal in the k=1 horizontal band, wave and echo, against
base u. -/
def Signal (i : Side) (u : Screen) (x y : Rad) : Prop :=
  ∃ (c : KC) (v w : Screen), Price 0 c ∧ Sideband.Fit v ∧ Sideband.Fit w ∧
    x = packet i 1 true (v + (c * ↑(plank⁻¹)) • u) ∧
    y = packet i (-1) true (w + (-conj c * ↑(plank⁻¹)) • u)

def ear (F : Ward.Probe) (i : Side) (k l : K) (u v : Screen) : KC :=
  listen i F (packet i k true u) (packet i l true v)

def slide (f : K → KC) (k l : K) : KC := ↑(plank⁻¹) * (f l - f k)

/-- Small on the two edges of the stencil, through one difference. -/
structure Duet (x y : KC) : Prop where
  fst : Price 0.9 x
  diff : Price (0.9 + 2*pitch) (x-y)

lemma Duet.snd {x y} (h : Duet x y) : Price 0.9 y := by
  rw [← sub_sub_cancel x y]
  fprice [h.fst, h.diff] with [pitch_pos]

lemma Duet.add {x y z w} (h : Duet x y) (g : Duet z w) : Duet (x+z) (y+w) :=
  ⟨h.fst.add g.fst, by rw [add_sub_add_comm]; exact h.diff.add g.diff⟩

namespace Third

variable {f : K → KC} (h : Pale.SmallDiff f)
include h

lemma slope : Duet (slide f 0 1) (slide f (-1) 0) where
  fst := by simpa only [slide, KC.smul_def] using h.first
  diff := by
    rw [add_comm]
    refine paint _ ?_ (plank_cost.price.smul h.second)
    simp only [slide, KC.smul_def]
    kring [plank_pos.ne']

lemma left : Duet (f 0) (f (-1)) where
  fst := h.center
  diff := by
    rw [add_comm]
    refine paint _ ?_ (plank_cost.price.ofK.mul (slope h).snd)
    unfold slide; kring [plank_pos.ne']

lemma right : Duet (f 1) (f 0) := by
  have d : Price (0.9 + 2*pitch) (f 1-f 0) := by
    rw [add_comm]
    refine paint _ ?_ (plank_cost.price.ofK.mul (slope h).fst)
    unfold slide; kring [plank_pos.ne']
  refine ⟨?_, d⟩
  rw [← sub_add_cancel (f 1) (f 0)]
  fprice [d, h.center] with [pitch_pos]

lemma cost {k : K} (hk : k = 0 ∨ k = -1 ∨ k = 1) : Price 0.9 (f k) := by
  rcases hk with rfl|rfl|rfl
  · exact h.center
  · exact (left h).snd
  · exact (right h).fst

end Third

variable {F : Ward.Probe}

lemma step_out (i k) (b : Bool) (u v : Screen) (z : KC) :
    packet i k b (u + z • v) = packet i k b u + z • packet i k b v := by
  rw [packet_add, packet_smul]

lemma Form.slideLeft (h : Form F) (i k) (u v w : Screen) (z : KC) :
    sample F i (u+z • w) v k = sample F i u v k + conj z * sample F i w v k := by
  rw [sample, step_out, h.add_left, h.smul_left]; rfl

lemma Form.slideRight (h : Form F) (i k) (u v w : Screen) (z : KC) :
    sample F i u (v+z • w) k = sample F i u v k + z * sample F i u w k := by
  rw [sample, step_out, h.add_right, h.smul_right]; rfl

lemma braid_pair (i) (s : Bool) (hk : GoodK k) (hk' : GoodK (k+shade s))
    (hl : GoodK l) (hl' : GoodK (l+shade s))
    (hd : Price 0 (l-k)) (hu : Sideband.Fit u) :
    Sideband.Fit (braid i k (.heel s) u) ∧
    ∃ w, Sideband.Fit w ∧ braid i l (.heel s) u = braid i k (.heel s) u + (plank : KC) • w := by
  let β (k) := braid i k (.heel s) u
  have a : Band 0 (β k) := braid_band i (.heel s) hk hk' hu.band
  have b : Band 0 (β l) := braid_band i (.heel s) hl hl' hu.band
  have f := braid_price i (.heel s) hk hk' hu.band hu.price
  have g := braid_diff i (.heel s) hl hl' hk hk' hd hu.band hu.price
  rw [Gen.loss, sub_zero] at f g
  refine ⟨⟨a, f⟩, (plank : KC)⁻¹ • (β l - β k),
    ⟨(b.sub a).const_smul (plank : KC)⁻¹, ?_⟩, ?_⟩
  · dsimp only [β]; fprice [g]
  · rw [smul_inv_smul₀ plank_cost.ofK.ne_zero]; exact (add_sub_cancel ..).symm

lemma ear_tack (F) (i) (hk : GoodK k) (hl : GoodK l) (e : l = k+1)
    (hu : Band 0 u) (hv : Band 0 v) :
    ear F i k l u v =
    sample F i u (tack i l (.heel false) v) k + sample F i (tack i k (.heel true) u) v l := by
  have ep : k + (Gen.heel true).step = l := e.symm
  have em : l + (Gen.heel false).step = k := by simp [e, Gen.step, shade]
  rw [ear, listen, push, tack_packet _ _ hl (by rwa [em]) hv,
    tack_packet _ _ hk (by rwa [ep]) hu, em, ep]; rfl

lemma ear_eq (h : Form F) (i) (hk : GoodK k) (hl : GoodK l) (e : l = k+1)
    (hu : Band 0 u) (hv : Band 0 v) :
    ear F i k l u v =
    sample F i u (braid i l (.heel false) v) k + sample F i (braid i k (.heel true) u) v l +
      half * (g i k * slide (sample F i u v) k l - sample F i u v k) := by
  have r : freq i l = freq i k + 1 := by rw [e, freq, freq, add_assoc]
  rw [ear_tack F i hk hl e hu hv, tack_eq, tack_eq, h.slideRight, h.slideLeft, slide, r, g]
  simp only [Gen.pole, shade, Bool.false_eq_true, ↓reduceIte]
  kring +merge [plank_pos.ne']

lemma Duet.shift {x y z} (h : Duet x y) (hz : Price 0.9 z) :
    Duet x (y + plank*z) := by
  refine ⟨h.fst, ?_⟩
  rw [← sub_sub]
  fprice [h.diff, hz]

variable {i : Side}

namespace Leak

/-- Even the first difference of the boost variation is small. -/
theorem turns (h : Leak F i) (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    Duet (ear F i 0 1 u v) (ear F i (-1) 0 u v) := by
  rw [ear_eq h.toForm i .zero .one (by ring) hu.band hv.band,
      ear_eq h.toForm i GoodK.one.neg .zero (by ring) hu.band hv.band]
  refine (Duet.add ?_ ?_).add ?_
  · obtain ⟨hb, w, hw, e⟩ := braid_pair i false .one
      (by simpa [shade] using GoodK.zero) .zero
      (by simpa [shade] using GoodK.one.neg) (by rw [zero_sub]; exact Price.one.neg) hv
    rw [e, h.toForm.slideRight]
    exact (Third.left (h.small hu hb)).shift (Third.left (h.small hu hw)).snd
  · obtain ⟨hb, w, hw, e⟩ := braid_pair i true .zero
      (by simpa [shade] using GoodK.one) GoodK.one.neg
      (by simpa [shade] using GoodK.zero) (by rw [sub_zero]; exact Price.one.neg) hu
    rw [e, h.toForm.slideLeft, KC.conj_ofK]
    exact (Third.right (h.small hb hv)).shift (Third.right (h.small hw hv)).snd

  · have a := Third.left (h.small hu hv)
    have b := Third.slope (h.small hu hv)
    have d : Price (2*pitch) (g i 0 - g i (-1)) :=
      g_diff i (by rw [zero_sub, neg_neg]; exact Price.one)
    constructor
    · fprice [a.fst, b.fst, g_cost i .zero]
    · fprice +diff [a.diff, b.diff, a.snd, b.snd, d, g_cost i GoodK.one.neg] with [pitch_pos]

end Leak

lemma ear_linLeft (h : Form F) (hk : GoodK k) (l)
    {w} (hu : Band 0 u) (hw : Band 0 w) (z : KC) (v) :
    ear F i k l (u+z • w) v = ear F i k l u v + conj z * ear F i k l w v := by
  have a := packet_tube i hk hu true
  have b := packet_tube i hk hw true
  have r := (fan_tuned i hk).row
  unfold ear listen push
  rw [step_out, Gen.go_add r a (Tube.locus.smul b z), Gen.go_smul r b,
    h.add_left, h.smul_left, h.add_left, h.smul_left]
  ring

lemma ear_linRight (h : Form F) (k) (hl : GoodK l)
    {w} (hv : Band 0 v) (hw : Band 0 w) (z : KC) (u) :
    ear F i k l u (v+z • w) = ear F i k l u v + z * ear F i k l u w := by
  have a := packet_tube i hl hv true
  have b := packet_tube i hl hw true
  have r := (fan_tuned i hl).row
  unfold ear listen push
  rw [step_out, Gen.go_add r a (Tube.locus.smul b z), Gen.go_smul r b,
    h.add_right, h.smul_right, h.add_right, h.smul_right]
  ring

theorem Leak.silent (h : Leak F i) (hu : Sideband.Fit u) {x y} (s : Signal i u x y) :
    Price 0.9 (vary (listen i F) (packet i 0 true u) x y) := by
  obtain ⟨c,v,w,pc,hv,hw,rfl,rfl⟩ := s
  unfold vary
  rw [← ear, ← ear, ear_linRight h.toForm _ .one hv.band hu.band,
    ear_linLeft h.toForm GoodK.one.neg _ hw.band hu.band]
  refine paint (ear F i 0 1 u v + ear F i (-1) 0 w u +
    (c * ↑(plank⁻¹)) * (ear F i 0 1 u u - ear F i (-1) 0 u u)) (by kring +merge) ?_
  fprice [pc, (h.turns hu hu).diff, (h.turns hu hv).fst, (h.turns hw hu).snd]

/-! ## Specialization to primary profiles -/

lemma Signal.basic (i u) {w} (hv : Sideband.Fit v) (hw : Sideband.Fit w) :
    Signal i u (packet i 1 true v) (packet i (-1) true w) :=
  ⟨0, v, w, Price.zero, hv, hw, by simp, by simp⟩

lemma braid_heel_fit (i s) (hu : Sideband.Fit u) :
    Sideband.Fit (braid i 0 (.heel s) u) := by
  have hd : GoodK (0+(Gen.heel s).step) := by rw [zero_add]; exact step_ok _
  exact ⟨braid_band i (.heel s) .zero hd hu.band,
    by simpa only [Gen.loss, sub_zero] using braid_price i (.heel s) .zero hd hu.band hu.price⟩

lemma Signal.heel (i) (hu : Sideband.Fit u) :
    Signal i u
      (Ward.heel (circ true) (Fan.line i).τ (packet i 0 true u))
      (Ward.heel (circ false) (Fan.line i).τ (packet i 0 true u)) := by
  have a (s) : Ward.heel (circ s) (Fan.line i).τ (packet i 0 true u) =
      packet i (shade s) true (braid i 0 (.heel s) u +
      (half * shade s * (freq i 0 : KC)) • u) := by
    have h := tack_packet i (.heel s) .zero (by rw [zero_add]; exact step_ok _) hu.band true
    rw [zero_add, tack_eq] at h
    exact h
  rw [a, a]
  refine ⟨↑half * ↑(g i 0), _, _, ?_, braid_heel_fit i true hu, braid_heel_fit i false hu, ?_, ?_⟩
  · fprice [g_cost i .zero]
  all_goals
    simp only [shade, Bool.false_eq_true, ↓reduceIte]
    congr 3
    unfold g; kring +merge [plank_pos.ne']

lemma field_form (f) : Form (field f) where
  add_left _ _ _ := kip2_add_left ..
  add_right x y z := by simp only [field_adj, kip2_add_right]
  smul_left _ _ _ := kip2_smul_left ..
  smul_right c x y := by simp only [field_adj, kip2_smul_right]

lemma direct_form (x) : Form (direct 0 x) where
  add_left _ _ _ := kip2_add_left ..
  add_right _ _ _ := by rw [direct, afO, afOrder_add_fst, kip2_add_right]; rfl
  smul_left _ _ _ := kip2_smul_left ..
  smul_right _ _ _ := by rw [direct, afO, afOrder_smul_fst, kip2_smul_right]; rfl

def minus (F : Ward.Probe) (c : K) : Ward.Probe :=
  fun x y => F x y - c * field 1 x y

def residual (F : Ward.Probe) (i : Side) (c : K) (u v : Screen) (k : K) : KC :=
  sample F i u v k - (c * (g i k / Pose.beta i)) • kip2 u v

structure Samples (i : Side) (F : Ward.Probe) (c : K) : Prop extends Form F where
  small {u v : Screen} : Sideband.Fit u → Sideband.Fit v →
    Pale.SmallDiff (residual F i c u v)

lemma pot_residual (f : KS2 → K) (i u v) :
    residual (field (fun n => f n)) i (f (KS2.longitude 0 0)) u v = Pale.potError f i u v := rfl

lemma energy_samples (i) : Samples i (field 1) 1 := by
  refine ⟨field_form _, fun {u v} hu hv => ?_⟩
  have h := (Pale.Theory.sample i hu hv).1
  simpa only [← pot_residual, Pi.one_apply, KC.ofK_one, ← Pi.one_def] using h

lemma pot_samples (i) : Samples i (field (fun n => pot 0 n)) (pot 0 (KS2.longitude 0 0)) := by
  refine ⟨field_form _, fun {u v} hu hv => ?_⟩
  rw [pot_residual]
  exact (Pale.Theory.sample i hu hv).2.1

lemma direct_samples {j : Side} (h : i.1 ≠ j.1) :
    Samples i (direct 0 (X j)) (Pale.mass j * Pale.delay i j) :=
  ⟨direct_form _, fun hu hv => (Pale.Theory.sample i hu hv).2.2 j h⟩

lemma linear_diff {f g : K → KC} (hf : Pale.SmallDiff f) (hg : Pale.SmallDiff g)
    {c : KC} (hc : Price 0 c) : Pale.SmallDiff (fun k => f k - c * g k) where
  center := by fprice [hf.center, hg.center, hc]
  first := by
    rw [sub_sub_sub_comm, ← mul_sub, smul_sub, ← mul_smul_comm]
    fprice [hf.first, hg.first, hc]
  second := by
    refine paint (((plank^2)⁻¹ • ((f 1 - f 0) - (f 0 - f (-1)))) -
      c * ((plank^2)⁻¹ • ((g 1 - g 0) - (g 0 - g (-1))))) ?_ ?_
    · simp only [KC.smul_def]; ring
    fprice [hf.second, hg.second, hc]

lemma Samples.leak {c : K} (h : Samples i F c) (pc : Price 0 c) : Leak (minus F c) i := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun {u v} hu hv => ?_⟩
  · intros; simp only [minus, h.add_left, (field_form _).add_left]; ring
  · intros; simp only [minus, h.add_right, (field_form _).add_right]; ring
  · intros; simp only [minus, h.smul_left, (field_form _).smul_left]; ring
  · intros; simp only [minus, h.smul_right, (field_form _).smul_right]; ring
  · rw [show sample (minus F c) i u v = fun k =>
        residual F i c u v k - c * residual (field 1) i 1 u v k by
      funext k; simp only [residual, sample, minus, KC.smul_def]; kring +merge]
    exact linear_diff (h.small hu hv) ((energy_samples i).small hu hv) pc.ofK

lemma Signal.fit {x y} (s : Signal i u x y) (hu : Band 0 u) :
    Fan.Fit 0 i 1 true x ∧ Fan.Fit 0 i (-1) true y := by
  obtain ⟨c,v,w,_,hv,hw,rfl,rfl⟩ := s
  constructor
  · apply packet_fit i .one
    exact hv.band.add (hu.const_smul (c * ↑(plank⁻¹)))
  · apply packet_fit i GoodK.one.neg
    exact hw.band.add (hu.const_smul (-conj c * ↑(plank⁻¹)))

lemma listen_eq (i F) :
    listen i F =
    push (heel (circ false) (Fan.line i).τ) (heel (star (circ false)) (Fan.line i).τ) F := by
  rw [star_circ]; rfl

lemma listen_energy {u v : Rad} (hu : SoftZ u)
    (hk : GoodK k) (hv : Fan.Fit 0 i k true v) :
    listen i (field 1) u v = field (flag (circ false)) u v := by
  rw [listen_eq, push_heel_field]
  apply push_roc _ hu hv.ess.1
  have ht := hv.tube; rw [add_zero] at ht
  exact (MomentTheory.dens_laws.act_tube (fan_tuned i hk).row (.const 1) ht).ess.1

theorem Samples.beat {c} (h : Samples i F c) (pc : Price 0 c)
    (hu : Sideband.Fit u) {x y} (s : Signal i u x y) :
    let z := packet i 0 true u
    Price 0.9 (vary (listen i F) z x y - c * vary (field (flag (circ false))) z x y) := by
  intro z
  obtain ⟨hx,hy⟩ := s.fit hu.band
  have hz : Fan.Fit 0 i 0 true z := packet_fit i .zero hu.band true
  have e : vary (listen i (minus F c)) z x y =
      vary (listen i F) z x y - c * vary (listen i (field 1)) z x y := by
    unfold vary listen push minus
    ring
  unfold vary at e ⊢
  rw [listen_energy hz.ess.1 .one hx, listen_energy hy.ess.1 .zero hz] at e
  rw [← e]
  exact (h.leak pc).silent hu s

end Transfer

/-! ## Primary packets and motions -/

/-- Gain over the normalized profile. -/
def gain (i : Side) : K := knorm2 (X i) / plume

def stock (i : Side) : Screen := gain i • Pale.seed i

def canvas (i : Side) : Screen := enter i 0 (stock i)

def motion (i : Side) (d : Gen) : Rad := d.go (Fan.line i).τ (X i)

/-- Oscillator slot of the physical motion (action normalization,
so one factor of plume). -/
def spar (i : Side) (d : Gen) : Screen :=
  plume • tack i 0 d (stock i)

@[scoped fprice] lemma gain_cost (i) : ExactPrice 0 (gain i) := by
  have h : ExactPrice pitch (knorm2 (X i)) := FanTheory.size_X _
  simpa only [gain, sub_self] using h.div plume_cost

lemma normX_pos (i) : 0 < knorm2 (X i) :=
  (knorm2_nonneg _).lt_of_ne (FanTheory.size_X i).ne_zero.symm

lemma gain_pos (i) : 0 < gain i := div_pos (normX_pos i) plume_pos

lemma seed_band (i) : Band 0 (Pale.seed i) := (Pale.Theory.tame i).band

@[scoped fprice] lemma seed_price (i) : Price 0 (Pale.seed i) := by
  rw [← norm_price (seed_band i), Pale.Theory.norm_seed]; exact Price.one

lemma seed_kip (i) : kip2 (Pale.seed i) (Pale.seed i) = 1 := by
  rw [(seed_band i).integrableZ.kip2_self, Pale.Theory.norm_seed, one_pow, KC.ofK_one]

lemma seed_fit (i) : Sideband.Fit (Pale.seed i) := ⟨seed_band i, seed_price i⟩

lemma stock_band (i) : Band 0 (stock i) := (seed_band i).const_smul (gain i)

@[scoped fprice] lemma stock_price (i) : Price 0 (stock i) := by
  unfold stock; fprice

lemma stock_fit (i) : Sideband.Fit (stock i) := ⟨stock_band i, stock_price i⟩

lemma canvas_band (i) : Band 0 (canvas i) := enter_band i .zero (stock_band i)

@[scoped fprice] lemma canvas_price (i) : Price 0 (canvas i) :=
  enter_price i .zero (stock_price i)

lemma stock_kip (i) : kip2 (stock i) (stock i) = ↑(gain i ^ 2) := by
  rw [stock, kipK_left, kipK_right, seed_kip, mul_one, KC.ofK_pow, pow_two]

lemma stock_packet (i) : packet i 0 true (stock i) = X i := by
  rw [stock, packet_k, packet, Pale.Theory.ray_seed, smul_smul, gain,
    div_mul_cancel₀ _ plume_pos.ne', smul_inv_smul₀ (normX_pos i).ne']

lemma canvas_wrap (i) : wrap i 0 true (canvas i) = X i :=
  (packet_wrap ..).symm.trans (stock_packet i)

lemma zero_step_ok (d : Gen) : GoodK (0+d.step) := by rw [zero_add]; exact step_ok d

lemma spar_band (i d) : Band 0 (spar i d) :=
  (tack_band i d .zero (zero_step_ok d) (stock_band i)).const_smul plume

lemma motion_packet (i) (d : Gen) :
    motion i d = packet i d.step (d.change true) (tack i 0 d (stock i)) := by
  rw [motion, ← stock_packet, tack_packet _ _ .zero (zero_step_ok d) (stock_band i), zero_add]

lemma spar_ray (i) (d : Gen) :
    Pale.ray i d.step (d.change true) (spar i d) = motion i d := by
  rw [ray_eq, spar, packet_k, inv_smul_smul₀ plume_pos.ne', motion_packet]

lemma motion_wrap (i) (d : Gen) :
    motion i d = wrap i d.step (d.change true) (sprit i 0 d (canvas i)) := by
  rw [motion, ← canvas_wrap, (go_wrap i d .zero (zero_step_ok d) (canvas_band i) _).2,
    zero_add]

lemma motion_fit (i) (d : Gen) : Fan.Fit 0 i d.step (d.change true) (motion i d) := by
  rw [← spar_ray]
  exact Pale.Theory.fit_ray i (step_ok d) _ (spar_band i d)

lemma spar_braid (i) (d : Gen) :
    Price (pitch - d.loss) (spar i d -
      (plume * d.pole i * (freq i 0 : KC)) • stock i) := by
  rw [mul_assoc, mul_smul, ← KC.algebraMap_apply plume, IsScalarTower.algebraMap_smul,
    spar, ← smul_sub, ← braid]
  fprice [braid_price i d .zero (zero_step_ok d) (stock_band i) (stock_price i)]

@[scoped fprice] lemma spar_price (i d) : Price (-pitch) (spar i d) := by
  rw [spar, tack_eq]
  fprice [braid_price i d .zero (zero_step_ok d) (stock_band i) (stock_price i),
    freq_cost i .zero] with [pitch_pos, d.loss_range.2]

lemma spar_even (i) (d : Gen) (hd : d.pole i = 0) : Price 0 (spar i d) := by
  have h := spar_braid i d
  rw [hd, mul_zero, zero_mul, zero_smul, sub_zero] at h
  exact h.mono (sub_nonneg.mpr d.loss_range.2)

lemma seed_eq (i) : Pale.seed i = (gain i)⁻¹ • stock i := by
  rw [stock, inv_smul_smul₀ (gain_pos i).ne']

/-- The in-phase component, through the first difference. -/
theorem spar_contrast (i) (d : Gen) :
    Price (3*pitch-d.loss) (
      kip2 (Pale.seed i) (spar i d) + kip2 (spar i d.twin) (Pale.seed i) -
        plume * (d.pole i * d.step) * gain i) := by
  have c := contrast i d (stock_band i) (stock_band i) (stock_price i) (stock_price i)
  rw [seed_eq, spar, spar, kipK_left, kipK_right, kipK_left, kipK_right,
    show 3*pitch-d.loss = (pitch-0) + (2*pitch-d.loss) by ring]
  refine paint _ ?_ ((plume_cost.div (gain_cost i)).price.ofK.mul c)
  rw [stock_kip]
  kring +merge [(gain_pos i).ne']

lemma Gen.vertical_pole {d : Gen} (hd : d.Vertical) (i) : d.pole i = 0 := by
  rcases vertical_cases hd with rfl | rfl | ⟨_,rfl⟩ <;> rfl

lemma spar_fit (i) {d : Gen} (hd : d.Vertical) : Sideband.Fit (spar i d) :=
  ⟨spar_band i d, spar_even i d (Gen.vertical_pole hd _)⟩

lemma enter_spar (i) (d : Gen) :
    enter i d.step (spar i d) = plume • sprit i 0 d (canvas i) := by
  rw [enter, spar, qDil_smulK]
  exact congrArg _ (by
    simpa only [zero_add, canvas, enter] using enter_tack i d (zero_step_ok d) (stock i))

theorem spar_gust (i) {d : Gen} (hd : d.Vertical) :
    Price pitch (enter i d.step (spar i d) - gust i 0 d (canvas i)) := by
  rw [enter_spar, ← add_zero pitch]
  exact sprit_vert i .zero hd (canvas_band i) (canvas_price i)

lemma shift_price {a b} (ha : Price 0 a) (hb : Price 0 b)
    (hu : Band 0 u) (pu : Price p u) : Price p (shiftOp a b u) := by
  intro y
  unfold shiftOp
  by_cases hy : Price (-0) y
  · have hy' : Price 0 y := by simpa only [neg_zero] using hy
    fprice [dif_cost hu pu north_cost y, pu, ha, hb, hy']
  have e : difZ u y north = 0 := (hu.difZ north).eq_zero hy
  rw [e, hu.eq_zero hy, mul_zero, mul_zero, add_zero]
  exact Price.zero

lemma shift_sub (hu : Band 0 u) (hv : Band 0 v) (a b) :
    shiftOp a b (u-v) = shiftOp a b u - shiftOp a b v := by
  funext y
  have hd : difZ (u-v) y north = _ := (hu.holAt _).difZ_sub (hv.holAt _) north
  simp only [shiftOp, Pi.sub_apply, hd]
  ring

lemma shift_flip (hu : Band 0 u) (a b) :
    shiftOp a b (u ∘ yflip) = -(shiftOp a b u ∘ yflip) := by
  funext y
  rw [Pi.neg_apply, Function.comp_apply, shiftOp, flip_dif _ (hu.holAt _), flip_north,
    (hu.holAt _).difZ_dir_neg, Function.comp_apply, shiftOp, flip_1, KC.ofK_neg]
  ring

lemma gust_price (i) (hk : GoodK k) (hu : Band 0 u) (pu : Price p u) (d) :
    Price p (gust i k d u) := by
  apply shift_price d.move_cost _ hu pu
  fprice [g_cost i hk]

lemma flip_dil (u t) : qDil t u ∘ yflip = qDil t (u ∘ yflip) := by
  funext y
  have e : yflip (t⁻¹ • y) = t⁻¹ • yflip y := flipY.map_smul _ _
  simp only [Function.comp_apply, qDil, e]

lemma canvas_even (i) (h : Price p (stock i ∘ yflip - stock i)) :
    Price p (canvas i ∘ yflip - canvas i) := by
  rw [canvas, enter, flip_dil, ← qDil_sub_state]
  exact enter_price i .zero h

theorem spar_odd (i) {d : Gen} (hd : d.Vertical)
    (h : Price pitch (stock i ∘ yflip - stock i)) :
    Price pitch (spar i d ∘ yflip + spar i d) := by
  let v := enter i d.step (spar i d)
  let w := gust i 0 d (canvas i)
  have b := canvas_band i
  have a := gust_price i .zero ((flip_band b).sub b) (canvas_even i h) d
  change Price pitch (shiftOp _ _ (canvas i ∘ yflip - canvas i)) at a
  rw [shift_sub (flip_band b) b, shift_flip b] at a
  have r : Price pitch (v-w) := spar_gust i hd
  have t : Price pitch (v ∘ yflip - w ∘ yflip) := fun y => r (yflip y)
  have g : Price pitch (v ∘ yflip + v) := by
    refine paint ((v ∘ yflip - w ∘ yflip) + (v-w) - (-(w ∘ yflip)-w))
      (by abel) ((t.add r).sub a)
  have e : spar i d = qDil (scale i d.step) v := (leave_enter i (step_ok d) _).symm
  rw [e, flip_dil, ← qDil_add_state]
  exact leave_price i (step_ok d) g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Skiff

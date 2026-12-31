module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slice
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Feather.ExtensionAcrossLogSpeedGaps
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Hours
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic

/-!
# Leading plain geodesic on a strip

Combine the extension and the designated layout masks and speeds on
the strip, as fields (Reed layer). Package sizes and basic equations.

On-day (or late quiet), transfer geodesic equations for `P` and
`J` to density equations on plain fields, at fixed passive labels.

We also give mass conservation for the horizontal equation.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set
open scoped FastPack

namespace Mallet
open Filter Skyline ChargingGeometry
open scoped Topology

/-! ## Reading the equation on fibers -/

section
variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable {p : SkinPt}

/-- Horizontal left side on a flux pair. -/
@[expose] def lhs (u h : Plain) := PiT u + stride h

theorem fiber_lhs (m : Fiber) (hp : p ∈ skin.dom) {u h : Plain} {f g : Sheet}
    (eu : (m.crop u : Sheet) =ᶠ[𝓝 p] f)
    (eh : (m.crop h : Sheet) =ᶠ[𝓝 p] g) :
    lhs u h (m.atP p) =
      dirDerivWithin univ (1, 0) f p + MovingLoop.m p • f p +
        (MovingLoop.g p)⁻¹ • dirDerivWithin univ (0, 1) g p := by
  rw [← m.crop_apply _ hp, lhs, map_add, m.crop_pi, m.crop_stride,
    stride_apply, PiT_apply]
  simp only [TrigonometricField.add_apply, TrigonometricField.mul_apply]
  rw [invG_apply hp, strain_apply hp, TrigonometricField.dt, TrigonometricField.dz,
    TrigonometricField.pd_apply _ _ hp, TrigonometricField.pd_apply _ _ hp, eu.self_of_nhds]
  simp only [dirDerivWithin_univ]
  rw [eu.fderiv_eq, eh.fderiv_eq, Algebra.smul_def, Algebra.smul_def]
  rfl

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
private theorem germ_reg {u : Skin} {f : SkinPt → 𝓡}
    (hp : p ∈ skin.dom) (eu : (u : Sheet) =ᶠ[𝓝 p] (fun p => f p)) :
    RegularAt f p :=
  (u.reg.regAt (skin.isOpen.mem_nhds hp)).cre.congr
    (eu.mono fun x h => by dsimp; rw [h, cre_ofReal])

private theorem from_real (m : Fiber) (hp : p ∈ skin.dom) {u h : Plain} {f g : SkinPt → 𝓡}
    (eu : (m.crop u : Sheet) =ᶠ[𝓝 p] (fun p => f p))
    (eh : (m.crop h : Sheet) =ᶠ[𝓝 p] (fun p => g p))
    (eqn : dirDerivWithin univ (1, 0) f p + MovingLoop.m p * f p +
      (MovingLoop.g p)⁻¹ * dirDerivWithin univ (0, 1) g p = 0) :
    lhs u h (m.atP p) = 0 := by
  rw [fiber_lhs m hp eu eh, (germ_reg hp eu).cdr.dirDerivWithin_ofReal,
    (germ_reg hp eh).cdr.dirDerivWithin_ofReal]
  rw [Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_add,
    ← map_mul, ← map_add, eqn, map_zero]

end

end Mallet

/-! ## Horizontal mass -/

section
variable [Scale] [Params] [FarApart] [MovingLoop]

/-- Mass per horizontal slice (arclength integral). -/
def fill : Skin →L[𝓒] TrigonometricField hours.tile :=
  (TrigonometricField.stripe (c := axisTile) (l := 0) (r := 1) (fun _ _ => trivial)).comp
    ((metric : Skin) • ContinuousLinearMap.id 𝓒 _)

private theorem formula (f) :
    fill f = TrigonometricField.stripe (c := axisTile) (l := 0) (r := 1) (fun _ _ => trivial)
      (metric * f : Skin) := rfl

variable [MovingLoop.Wind] [MovingLoop.Room]

theorem fill_apply (f) {t} (ht : t ∈ hours.dom) :
    fill f t = intervalIntegral 0 1 (fun z => MovingLoop.g (t, z) • f (t, z)) := by
  erw [formula, TrigonometricField.stripe_apply _ _ ht]
  refine intervalIntegral_congr fun z _ => ?_
  rw [TrigonometricField.mul_apply, metric_apply
    (show (t, z) ∈ skin.dom from ⟨ht, trivial⟩), Algebra.smul_def]
  rfl

theorem fill_stride {f : Skin} (hf : Function.Periodic f Frame.ez) :
    fill (stride f) = 0 := by
  rw [formula, metric_stride]
  refine (TrigonometricField.stripe_pd ..).trans (sub_eq_zero.mpr ?_)
  ext t ht
  rw [TrigonometricField.slice_apply f trivial ht, TrigonometricField.slice_apply f trivial ht]
  have e : f (t + 0, 0 + 1) = f (t, 0) := hf (t, 0)
  rwa [add_zero, zero_add] at e

theorem fill_of_const {t} (ht : t ∈ hours.dom) {f : Skin} {c : 𝓒}
    (h : ∀ z, f (t, z) = c) : fill f t = MovingLoop.len t • c := by
  rw [fill_apply _ ht]
  have ni : NearlyInternalOn (fun z => MovingLoop.g (t, z)) (uIcc 0 1) :=
    MovingLoop.regular_g.ni.comp ((NearlyInternalOn.const t).prod .id) (fun _ _ => trivial)
  exact (intervalIntegral_congr fun _ _ => congrArg (_ • ·) (h _)).trans
    (intervalIntegral_clm ni ((ContinuousLinearMap.id 𝓡 𝓡).smulRight c))

theorem fill_crop (m : Fiber) (f : Plain) {t} (ht : t ∈ hours.dom) :
    fill (m.crop f) t = intervalIntegral 0 1 (fun z => MovingLoop.g (t, z) • f (m.atP (t, z))) := by
  rw [fill_apply _ ht]
  exact intervalIntegral_congr fun _ _ => congrArg (_ • ·) (m.crop_apply _ ⟨ht, trivial⟩)

/-- Mass conservation on a time interval. -/
theorem fill_crop_eq (m : Fiber) {u h : Plain} {s t}
    (per : Function.Periodic h Frame.ez)
    (hs : s ∈ hours.dom) (ht : t ∈ hours.dom)
    (eqn : ∀ a ∈ uIcc s t, ∀ z,
      PiT u (m.atP (a, z)) + stride h (m.atP (a, z)) = 0) :
    fill (m.crop u) t = fill (m.crop u) s := by
  rw [fill_apply _ ht, fill_apply _ hs]
  refine ChargingGeometry.mass_const hours_band
    (m.crop u).reg (m.crop h).reg (fun _ _ => m.period per _)
    hs ht fun a ha => ChargingGeometry.mass_eq_zero fun z => ?_
  have hp : (a, z) ∈ skin.dom := ⟨hours.ordConnected.uIcc_subset hs ht ha, trivial⟩
  exact (Mallet.fiber_lhs (u := u) (h := h) m hp .rfl .rfl).symm.trans (eqn a ha z)

end

namespace Mallet
open Filter Skyline ChargingGeometry
open scoped Topology

/-! ## Strip fields -/

/-- A strip. -/
structure Reed where
  b : Block
  i : Strip

namespace Reed
-- Common context for elementary labels and the full Reed estimates;
-- some lemmas wouldn't need all the instances.
variable [Scale] [Params] [FarApart]
variable (s : Reed) {x x' : PlainPt} {slow : Bool} {r : ℝ}

omit [Params] [FarApart] in
theorem anchor_late : (2 / 3 : 𝓡) ≤ anchor := anchor_seed.1
theorem anchor_mem : anchor ∈ hours.dom := hours_band.anchor

private theorem anchor_fill [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
    (m : Fiber) {u : Plain}
    (h : ∀ x ∈ plain.dom, (point x).1 ∈ still → u x = 1) :
    fill (m.crop u) anchor = MovingLoop.len calm := by
  have anchor_len : MovingLoop.len anchor = MovingLoop.len calm :=
    intervalIntegral_congr fun z _ => (MovingLoop.Room.pause_calm (after_calm anchor_still.1.le)).g z
  rw [fill_of_const anchor_mem (c := 1), Algebra.smul_def, anchor_len, mul_one]
  intro z
  have hp : (anchor, z) ∈ skin.dom := ⟨anchor_mem, trivial⟩
  exact (m.crop_apply _ hp).trans (h _ (m.mem hp) anchor_still)

theorem win (hx : x ∈ plain.dom) : (point x).1 ∈ window :=
  hours_band.subset hx.1.1.1

variable [Selected] [Layout] [Skyline] [SkylineLaw] {p : SkinPt}

/-- Here the extended velocity follows an actual ray (safe or quiet). -/
abbrev OnRay (x : PlainPt) :=
  wideDay s.b s.i x.2 ≠ 0 ∨ Frame.t x ∈ still

/-- Where we will need the equations. -/
abbrev Live (x : PlainPt) :=
  day s.b s.i x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x

theorem onRay (hx : x ∈ plain.dom) (l : s.Live x) : s.OnRay x := by
  rcases l with d | t
  · exact .inl (by rw [SkylineLaw.day_wide hx.2 d]; exact one_ne_zero)
  exact .inr ⟨lt_of_lt_of_le (by norm_num [calm]) t, (win hx).2⟩

omit [Params] [FarApart] [Selected] [Layout] [SkylineLaw] in
theorem ray_open (m : Fiber) (h : s.OnRay (m.atP p)) :
    ∀ᶠ p' in 𝓝 p, s.OnRay (m.atP p') := by
  rcases h with d | t
  · exact Eventually.of_forall fun _ => .inl d
  exact ((isOpen_Ioo.preimage continuous_fst).eventually_mem t).mono fun _ => .inr

abbrev v := lab s.b s.i
abbrev V := pick s.v

omit [FarApart] in
theorem vp : Pickable s.v := lab_pickable _ _

theorem v_bound {q} (hq : q ∈ qBand.dom) : ‖s.v q‖ ≤ scalePowerNorm 1.00001 :=
  (SkylineLaw.lab_norm_le _ _ hq).trans (by trop [])

theorem V_norm (hx : x ∈ plain.dom) : ‖s.V x‖ = ‖s.v x.2‖ :=
  (congrArg norm (s.vp.apply hx)).trans (norm_algebraMap' ..)

theorem V_bound (hx : x ∈ plain.dom) : ‖s.V x‖ ≤ scalePowerNorm 1.00001 :=
  (s.V_norm hx).trans_le (s.v_bound hx.2)

variable [MovingLoop] [ReadySlot]

omit [MovingLoop] in
theorem vet {q} (hq : q ∈ qBand.dom) : s.v q ∈ Feather.vet := by
  change max _ _ ≤ grid.top
  rw [ReadySlot.top_eq]
  refine max_le ?_ (s.v_bound hq)
  rw [Feather.norm_low]
  trop []

abbrev label (x : PlainPt) := (point x, s.v x.2)

omit [MovingLoop] [ReadySlot] in
theorem label_reg : RegularOn s.label plain.dom :=
  RegularOn.id.fst.fst.prod (s.vp.reg.comp RegularOn.id.snd (fun _ h => h.2))

omit [MovingLoop] in
theorem maps : MapsTo s.label plain.dom Feather.stage :=
  fun _ hx => ⟨⟨win hx, trivial⟩, s.vet hx.2⟩

omit [ReadySlot] in
theorem label_jet (hr : 1 ≤ r) (hx : x ∈ plain.dom) :
    PositiveOrderJetBound (plainCap slow r x) s.label x
      (MovingLoop.cap (point x) ×ˢ Feather.scope (s.v x.2)) := by
  refine PositiveOrderJetBound.prod ?_ (((SkylineLaw.lab_cjet _ _ hx.2).comp
    (plainCap_q_map hr)).mono (le_max_right ..)).map
  exact (PositiveOrderJetBound.refl _ (zero_mem_plainCap hr)).fst.fst.mono fun _ h =>
    ⟨le_trans h.1 (inv_le_one_of_one_le₀ (tempo_one_le hx.1.1.1)), h.2⟩

omit [FarApart] [Selected] [Skyline] [SkylineLaw] [MovingLoop] [ReadySlot] in
theorem bump (x : PlainPt) : s.label (x + Frame.ez) = (point x + (0, 1), s.v x.2) :=
  Prod.ext rfl (congrArg s.v (add_zero _))

variable [Ray] [MovingLoop.Wind] [MovingLoop.Room]

/-- Gain “P/V” along the designated speed map. -/
def G : Plain := TrigonometricField.build plain fun x => Feather.G (s.label x)
/-- Pullback of the Jacobian in the speed parameter. -/
def J : Plain := TrigonometricField.build plain fun x => Feather.J (s.label x)
/-- Extended leading velocity. -/
@[expose] def P := s.V * s.G

omit [MovingLoop.Wind] [MovingLoop.Room] in
private theorem g0 (hx : x ∈ plain.dom) (hr : 1 ≤ r) :
    JetBound (plainCap slow r x) (fun x => Feather.G (s.label x)) x ‖Feather.G (s.label x)‖ :=
  (Feather.G_jet (win hx) (s.vet hx.2) (SkylineLaw.lab_nonneg _ _ hx.2)).comp
    (f := s.label) (s.label_jet hr hx)

private theorem gc :
    plain.Fits (fun x => Feather.G (s.label x)) ∧ Clear slow 1 s.G :=
  build_plain (Feather.G_reg.comp s.label_reg s.maps)
    (fun x hx => by
      rw [bump]
      exact Feather.G_period (win hx) (s.vet hx.2))
    (fun _ hx => (s.g0 hx le_rfl).mono (Feather.G_unit (win hx) (s.vet hx.2)))
    le_rfl (by trop [])

private theorem jc :
    plain.Fits (fun x => Feather.J (s.label x)) ∧ Clear slow 1 s.J :=
  build_plain (Feather.J_reg.comp s.label_reg s.maps)
    (fun x hx => by
      rw [bump]
      exact Feather.J_period (win hx) (s.vet hx.2))
    (fun _ hx => ((Feather.J_jet (win hx) (s.vet hx.2)
      (SkylineLaw.lab_nonneg _ _ hx.2)).comp
      (f := s.label) (s.label_jet le_rfl hx)).mono
        (Feather.G_unit (win hx) (s.vet hx.2)))
    le_rfl (by trop [])

theorem G_clear (hr : 1 ≤ r) : Clear slow r s.G := s.gc.2.mono le_rfl hr
theorem J_clear (hr : 1 ≤ r) : Clear slow r s.J := s.jc.2.mono le_rfl hr
theorem P_clear (hr : 1 ≤ r) : Clear slow r s.P := (s.vp.clear hr).mul (s.G_clear hr)

theorem G_apply (hx : x ∈ plain.dom) : s.G x = Feather.G (s.label x) :=
  TrigonometricField.build_apply (s.gc (slow := true)).1 hx

theorem J_apply (hx : x ∈ plain.dom) : s.J x = Feather.J (s.label x) :=
  TrigonometricField.build_apply (s.jc (slow := true)).1 hx

theorem P_apply (hx : x ∈ plain.dom) : s.P x = Feather.P (s.label x) := by
  rw [P, TrigonometricField.mul_apply, s.vp.apply hx, s.G_apply hx, Feather.P, map_mul]

/-! ## Estimates -/

theorem G_jet (hr : 1 ≤ r) (hx : x ∈ plain.dom) :
    JetBound (plainCap slow r x) s.G x ‖s.G x‖ := by
  rw [s.G_apply hx, norm_algebraMap']
  exact (s.g0 hx hr).ofReal.congr
    ((plain.isOpen.eventually_mem hx).mono fun _ => s.G_apply)

theorem G_near (hr : 1 ≤ r) (hx : x ∈ plain.dom) (hx' : x' ∈ plain.dom)
    (h : plainNear slow r x x') : ‖s.G x'‖ = ‖s.G x‖ :=
  h.stable hx hx' fun _ => s.G_jet hr

theorem J_pos (hx : x ∈ plain.dom) : 0 < cre (s.J x) := by
  rw [s.J_apply hx, cre_ofReal]
  exact (Feather.J_full (win hx) (s.vet hx.2) (SkylineLaw.lab_nonneg _ _ hx.2)).1

theorem J_norm (hx : x ∈ plain.dom) : ‖s.J x‖ = ‖s.G x‖ := by
  rw [s.J_apply hx, s.G_apply hx, norm_algebraMap', norm_algebraMap']
  exact (Feather.J_full (win hx) (s.vet hx.2) (SkylineLaw.lab_nonneg _ _ hx.2)).2

theorem G_le (hx : x ∈ plain.dom) : ‖s.G x‖ ≤ 1 := by
  rw [s.G_apply hx, norm_algebraMap']
  exact Feather.G_unit (win hx) (s.vet hx.2)

theorem G_lower (hx : x ∈ plain.dom) : scalePowerNorm (-3.2) ≤ ‖s.G x‖ := by
  rw [s.G_apply hx, norm_algebraMap']
  have h := Feather.G_lower (win hx) (s.vet hx.2)
  rw [ReadySlot.top_eq] at h
  change 1 ≤ scalePowerNorm 1.00001 * ‖Feather.G (s.label x)‖ * _ at h
  trop [h, MovingLoop.Room.g_upper (point x)]

theorem G_dilute (hx : x ∈ plain.dom) (ht : Frame.t x ≤ ChargingGeometry.join) :
    ‖MovingLoop.g (point x)‖ * ‖s.G x‖ ≤ diskCost := by
  rw [s.G_apply hx, norm_algebraMap']
  exact Feather.G_dilute (win hx) (s.vet hx.2) ht

omit [Skyline] [SkylineLaw] [ReadySlot] [MovingLoop.Wind] [MovingLoop.Room] in
theorem P_norm (x) : ‖s.P x‖ = ‖s.V x‖ * ‖s.G x‖ := norm_mul _ _

theorem P_le (hx : x ∈ plain.dom) : ‖s.P x‖ ≤ ‖s.V x‖ :=
  (s.P_norm x).trans_le (mul_le_of_le_one_right (norm_nonneg _) (s.G_le hx))

theorem P_size (hx : x ∈ plain.dom) :
    ‖s.P x‖ ≤ max 1 (‖s.v x.2‖ / ‖MovingLoop.len (Frame.t x)‖) := by
  rw [s.P_apply hx, norm_algebraMap']
  exact Feather.P_size (win hx) (s.vet hx.2) (SkylineLaw.lab_nonneg _ _ hx.2)

theorem P_near (hr : 1 ≤ r) (hx : x ∈ plain.dom) (hx' : x' ∈ plain.dom)
    (h : plainNear slow r x x') : ‖s.P x'‖ = ‖s.P x‖ := by
  rw [P_norm, P_norm, s.G_near hr hx hx' h, s.V_norm hx', s.V_norm hx]
  rw [v, SkylineLaw.lab_norm_eq _ _ hx'.2 hx.2 (h.2.trans_le (inv_le_one_of_one_le₀ hr))]

/-! ## The leading equations -/

theorem slope : dqP s.P = dqP s.V * s.J := by
  ext x hx
  rw [TrigonometricField.mul_apply, s.vp.dq hx, s.J_apply hx, mul_comm, ← map_mul]
  have nh := qBand.isOpen_dom.mem_nhds hx.2
  have speed : HasDerivAt (fun q => Feather.P (s.label (x.1, q)))
      (Feather.J (s.label x) * deriv s.v x.2) x.2 :=
    (Feather.speed (win hx) (s.vet hx.2)).comp x.2 (s.vp.reg.regAt nh).diff.hasDerivAt
  exact dq_real _ hx (fun _ h => s.P_apply ⟨hx.1, h⟩) speed

private theorem G_still (hx : x ∈ plain.dom) (t : (point x).1 ∈ still) : s.G x = 1 := by
  rw [s.G_apply hx, label, Feather.G_still t (s.vet hx.2), map_one]

private theorem J_still (hx : x ∈ plain.dom) (t : (point x).1 ∈ still) : s.J x = 1 := by
  rw [s.J_apply hx, label, Feather.J_still (win hx) (s.vet hx.2) t, map_one]

theorem fill_G (m : Fiber) : fill (m.crop s.G) anchor = MovingLoop.len calm :=
  anchor_fill m fun _ => s.G_still

theorem fill_J (m : Fiber) : fill (m.crop s.J) anchor = MovingLoop.len calm :=
  anchor_fill m fun _ => s.J_still

/-- Use the extended velocity and Jacobian on either a wide band
or the quiet time interval. -/
theorem ray (hx : x ∈ plain.dom)
    (h : s.OnRay x) :
    s.P x = Ray.P (s.v x.2) (point x) ∧
    s.J x = Ray.J (s.v x.2) (point x) := by
  rcases h with h | t
  · have hl : ‖Feather.low‖ < Real.exp 0.04 := by
      rw [Feather.norm_low, Real.exp_lt_exp]; norm_num
    obtain ⟨a, b⟩ := Feather.on_ray (win hx) (s.vet hx.2) (SkylineLaw.wideDay_safe hx.2 h)
      (hl.trans_le (SkylineLaw.wideDay_fast hx.2 h))
      (Feather.deep_cbar (SkylineLaw.wideDay_near hx.2 h))
    rw [s.P_apply hx, s.J_apply hx]
    exact ⟨congrArg _ a, congrArg _ b⟩
  · change (point x).1 ∈ still at t
    rw [Ray.P_still _ t, Ray.J_still _ t, s.J_still hx t, map_one,
      P, TrigonometricField.mul_apply, s.G_still hx t, mul_one]
    exact ⟨s.vp.apply hx, rfl⟩

theorem germ (m : Fiber) (hp : p ∈ skin.dom) (h : s.OnRay (m.atP p)) :
    ((m.crop s.P : Sheet) =ᶠ[𝓝 p] fun z => Ray.P (s.v m.q) z) ∧
    ((m.crop s.J : Sheet) =ᶠ[𝓝 p] fun z => Ray.J (s.v m.q) z) := by
  rw [EventuallyEq, EventuallyEq, ← eventually_and]
  filter_upwards [skin.isOpen.eventually_mem hp, s.ray_open m h] with z hz l
  rw [m.crop_apply _ hz, m.crop_apply _ hz]
  exact s.ray (m.mem hz) l

theorem P_lhs (hx : x ∈ plain.dom) (l : s.Live x) :
    lhs s.P ((1 / 2 : 𝓡) • (s.P * s.P)) x = 0 := by
  let m := Fiber.here hx
  have h := s.onRay hx l
  have e := (s.germ m hx.1.1 h).1
  let W := s.v m.q
  apply from_real m hx.1.1 (g := fun z => Ray.P W z ^ 2 / 2) e
  · rw [ContinuousLinearMap.map_smul_of_tower, m.crop_mul]
    filter_upwards [e] with z hz
    rw [TrigonometricField.smul_apply, TrigonometricField.mul_apply,
      hz, Algebra.smul_def, ← map_mul, ← map_mul, one_div,
      ← sq, ← div_eq_inv_mul]
  · exact Ray.P_eq (h.imp (SkylineLaw.wideDay_safe m.hq) (·.1)) (win hx)

theorem J_lhs (hx : x ∈ plain.dom) (l : s.Live x) :
    lhs s.J (s.P * s.J) x = 0 := by
  let m := Fiber.here hx
  have h := s.onRay hx l
  obtain ⟨e, f⟩ := s.germ m hx.1.1 h
  let W := s.v m.q
  apply from_real m hx.1.1 (g := fun z => Ray.P W z * Ray.J W z) f
  · rw [m.crop_mul]
    filter_upwards [e, f] with z hz kz
    rw [TrigonometricField.mul_apply, hz, kz, ← map_mul]
  · exact Ray.J_eq (h.imp (SkylineLaw.wideDay_safe m.hq) (·.1)) (win hx)

end Reed
end Mallet
end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes

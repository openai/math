module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedMomentLocalization
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Compact.Pitch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrozenLeftIntegral
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RetardedTransport
public import OAI.Analysis.AsymptoticField.TimeDuringRest
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.Analysis.AsymptoticField.MVT

/-!
# Damping in compact-speed transport

Properties of the integrating factor taper and its logarithmic
stream derivative. In energetic estimates it costs
inverse axial length (beyond the entry scale). In symbolic estimates we
use *relative* jets of the taper. Then: the damped retarded inverse;
and conservative derivatives, whose sharper price estimates are in
`Billing`. This module re-exports also the speed and frozen primitives,
for convenience.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

@[expose] public section

abbrev Ex.Bw : ℝ := 0.14 + 0.77 * Ex.b
abbrev Bw : 𝓡 := cpowN Ex.Bw

end

open HarmonicTransfer.Frame TrigonometricField Compact
open scoped FastPack
attribute [-simp] norm_cpowN

namespace Compact

/-! ## Attenuation -/

@[expose] public section

namespace Attenuation

abbrev extent : 𝓡 := emissionTimescale ^ 2

/-- Wake taper in the axial coordinate. -/
def shaft : 𝓡 → 𝓡 := cclip Bw (2 * Bw) extent (2 * extent)

/-- Gate for the taper in the speed coordinate. -/
def openSpeed : 𝓡 → 𝓡 := cgate (3 / 4) (5 / 2) (1 / 10)

def factor (z q : 𝓡) : 𝓡 := Bw + openSpeed q * (shaft z - Bw)

def fac : TrigonometricField qSlab :=
  TrigonometricField.build qSlab fun x => factor (z x) x.2

def recip : TrigonometricField qSlab :=
  TrigonometricField.build qSlab fun x => ((factor (z x) x.2)⁻¹ : 𝓡)

end Attenuation

/-- Integrating factor. -/
def amp : Qpkt := Pack.single 0 Attenuation.fac
def recipAmp : Qpkt := Pack.single 0 Attenuation.recip

def dampFld : TrigonometricField qSlab :=
  speedFld * TrigonometricField.dz Attenuation.fac * Attenuation.recip

/-- Beam attenuation coefficient, q/z with cutoffs. -/
def damp : Qpkt := Pack.single 0 dampFld

/-- Retarded inverse of travel plus attenuation coefficient. -/
def dret : Qpkt →L[𝓒] Qpkt :=
  (ContinuousLinearMap.mul 𝓒 Qpkt recipAmp).comp
    (ret.comp (ContinuousLinearMap.mul 𝓒 Qpkt amp))

end

open Sweep
variable {w : Width} {x v : Coord}

namespace Attenuation

@[expose] public def val (x : Coord) := factor (z x) x.2

theorem bot_pos : 0 < Bw := cpowN_pos _
theorem top_pos : 0 < extent := pow_pos (cpowN_pos _) _
theorem toe : Bw < 2 * Bw := lt_two_mul_self bot_pos
theorem heel : extent < 2 * extent := lt_two_mul_self top_pos

theorem range : 2 * Bw ≤ extent := by
  by_contra! h
  trop [norm_mono top_pos.le h.le]

theorem low : Bw ≤ extent := toe.le.trans range
theorem high : 2 * Bw ≤ 2 * extent := range.trans heel.le

theorem shaft_mem (a) : shaft a ∈ Icc Bw (2 * extent) :=
  cclip.mem toe heel (toe.le.trans high) a

theorem shaft_left {a} (ha : a ≤ Bw) : shaft a = Bw :=
  cclip.left toe heel low ha

theorem shaft_right {a} (ha : 2 * extent ≤ a) : shaft a = 2 * extent :=
  cclip.right toe heel high ha

theorem shaft_id {a} (ha : a ∈ Icc (2 * Bw) extent) : shaft a = a :=
  cclip.fix toe heel ha

theorem shaft_mono : Monotone shaft := cclip.monotone toe heel

theorem shaft_jet (a) : JetBound {v | ‖v‖ ≤ max ‖Bw‖ ‖a‖} shaft a ‖shaft a‖ := by
  -- Constant outside ramp.
  rcases lt_or_ge a Bw with ha | ha
  · rw [shaft_left ha.le]
    exact (JetBound.const _).congr ((gt_mem_nhds ha).mono fun _ h => shaft_left h.le)
  rcases lt_or_ge (2 * extent) a with hb | hb
  · rw [shaft_right hb.le]
    exact (JetBound.const _).congr ((lt_mem_nhds hb).mono fun _ h => shaft_right h.le)
  have bot := norm_mono bot_pos.le ha
  have top : ‖a‖ ≤ ‖extent‖ := by trop [norm_mono (bot_pos.le.trans ha) hb]
  have ap := (norm_pos_iff.mpr bot_pos.ne').trans_le bot
  rw [max_eq_right bot]
  -- Within entry scale both clips have jet control.
  rcases le_or_gt a (2 * Bw) with h | h
  · have al : ‖a‖ ≤ ‖Bw‖ := by trop [norm_mono (bot_pos.le.trans ha) h]
    exact ((cclip.offset toe heel ap (by simpa [two_mul]) (by simpa [two_mul] using top)).mono
      (al.trans (norm_mono bot_pos.le (shaft_mem a).1))).cjet le_rfl
  -- Past entry the toe is locally identity; heel still has control.
  have localJet := (CJetOffset.id_box a ap.le).congr
    ((lt_mem_nhds h).mono fun _ hu => ctoe.right toe hu.le)
  have le : ‖a‖ ≤ ‖shaft a‖ := by
    rcases le_total a extent with h' | h'
    · rw [shaft_id ⟨h.le, h'⟩]
    exact top.trans (norm_mono top_pos.le
      ((shaft_id ⟨range, le_rfl⟩).symm.trans_le (shaft_mono h')))
  exact (((localJet.neg.feedOffset
    (ctoe.offset (neg_lt_neg heel) ap
      (by rw [neg_sub_neg]; simpa [two_mul] using top))).neg).mono le).cjet le_rfl

theorem mono (q) : Monotone (fun a => factor a q) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (shaft_mono h) _) (cgate.mem ..).1)

theorem wake {a q} (ha : 2 * Bw ≤ a) (hb : a ≤ extent)
    (hq : q ∈ Icc (9 / 10) (21 / 10)) : factor a q = a := by
  rw [factor, openSpeed, cgate.one (by norm_num) (le_trans (by norm_num) hq.1)
    (hq.2.trans (by norm_num)), shaft_id ⟨ha, hb⟩, one_mul, add_sub_cancel]

theorem bounds (x) : val x ∈ Icc Bw (2 * extent) := by
  have g := sub_nonneg.mpr (shaft_mem (z x)).1
  refine ⟨le_add_of_nonneg_right (mul_nonneg (cgate.mem ..).1 g),
    le_trans ?_ (shaft_mem (z x)).2⟩
  exact add_le_of_le_sub_left (mul_le_of_le_one_left g (cgate.mem ..).2)

theorem pos (x) : 0 < val x := bot_pos.trans_le (bounds x).1

theorem norm_low (x) : 1 ≤ ‖val x‖ :=
  le_trans (by tfast) (norm_mono bot_pos.le (bounds x).1)

theorem reg : Regular val :=
  (RegularOn.const _).add (((cgate.reg _ _ _).after RegularOn.id.snd).mul
    (((cclip.reg _ _ _ _).after (RegularOn.id.clm z)).sub (RegularOn.const _)))

theorem rel (x) : JetBound (test x) val x ‖val x‖ := by
  have gate : JetBound (test x) (fun y => openSpeed y.2) x ‖openSpeed x.2‖ :=
    (cgate.jetNorm_rel (d := 1 / 10) (r := 1) (by tfast)).comp_linear
      (x := x) (P := test x) (.snd ..) (fun _ h => h.2)
  have arm := ((shaft_jet (z x)).comp_linear (P := test x) z
      (fun _ h => h.1.trans (max_le_max (by tfast) le_rfl))).sub (JetBound.const Bw)
  have arm_bound := norm_mono bot_pos.le (shaft_mem (z x)).1
  rw [max_eq_left arm_bound] at arm
  refine ((JetBound.const _).add (gate.mul arm)).mono
    (max_le (norm_mono bot_pos.le (bounds x).1) ?_)
  rw [← norm_mul]
  apply norm_mono (mul_nonneg (cgate.mem ..).1 (bot_pos.le.trans (shaft_mem _).1))
  rw [val, factor, mul_sub, ← add_sub_assoc]
  exact le_sub_iff_add_le'.mpr (add_le_add
    (mul_le_of_le_one_left bot_pos.le (cgate.mem ..).2) le_rfl)

theorem tame : Tame val :=
  ⟨reg.mono (subset_univ _), _, fun x _ => (rel x).mono (norm_mono (pos x).le (bounds x).2)⟩

theorem tame_inv : Tame (fun x => (val x)⁻¹) :=
  ⟨tame.reg.inv (fun _ _ => (pos _).ne'), 1, fun x _ => by
    have k := (rel x).inv (pos x).ne' le_rfl
    exact k.mono (by trop [norm_low x])⟩

theorem fac_at (hx : x ∈ qSlab.dom) : fac x = val x := tame.eqn hx

theorem recip_at (hx : x ∈ qSlab.dom) : recip x = (val x)⁻¹ :=
  tame_inv.eqn hx

theorem cancel : fac * recip = 1 := by
  ext x hx
  rw [TrigonometricField.mul_apply, recip_at hx,
    fac_at hx, ← map_mul, mul_inv_cancel₀ (pos x).ne', map_one]
  rfl

theorem star_fac : star fac = fac := by ext x hx; simp [fac_at hx]
theorem star_recip : star recip = recip := by ext x hx; simp [recip_at hx]

theorem star_d : star dampFld = dampFld := by
  rw [dampFld, star_mul', star_mul', star_recip, flat.real, dz, ← pd_star, star_fac]

theorem sym_fac : Symbol w 0 fac := tame.symbol
theorem sym_recip : Symbol w 0 recip := tame_inv.symbol
public theorem sym_d : Symbol w 0 dampFld :=
  (Symbol.speed.mul_left (sym_fac.derivative _)).mul_left sym_recip

theorem radius (x : Coord) : 0 < max ‖B‖ ‖z x‖ := lt_max_of_lt_left Zone.bp'

theorem pd_fac (hx : x ∈ qSlab.dom) (v) :
    pd v fac x = dirDerivWithin univ v val x :=
  pd_of_cdat hx ((ev_dom hx).mono fun _ => fac_at)
    (HasRegularDerivAlongAt.ofReal ⟨(rel x).reg, rfl⟩)

@[expose] public def rate (x : Coord) := x.2 * (dirDerivWithin univ ez val x * (val x)⁻¹)

public theorem regular_rate : Regular rate :=
  (show Regular Prod.snd by fun_prop).mul
    ((reg.cd uniqueDiffOn_univ _).mul (reg.inv fun _ _ => (pos _).ne'))

theorem log_jet {r} (hr : 0 < r)
    (h : ∀ s : 𝓡, ‖s‖ = r⁻¹ → s • v ∈ test x) :
    JetBound (test x) (fun y => dirDerivWithin univ v val y * (val y)⁻¹) x r :=
  (((rel x).dirDerivWithin_of_cost v hr h).mul ((rel x).inv (pos x).ne' le_rfl)).mono
    (by trop [hr, norm_low x])

public theorem rate_jet (h : ‖x.2‖ ≤ 1) :
    JetBound (test x) rate x (max ‖B‖ ‖z x‖)⁻¹ := by
  have v : JetBound (test x) Prod.snd x 1 := jet_q h (fun _ h => h.2)
  exact (v.mul (log_jet (inv_pos.mpr (radius x))
    (fun _ hs => test_z (hs.le.trans (inv_inv _).le)))).mono (one_mul _).le

theorem axial_deriv (x) :
    HasDerivAt (fun a => factor a x.2) (dirDerivWithin univ ez val x) (z x) := by
  have h := hasDerivAt_dirDerivWithin_line (rel x).reg.diff ez
  rw [← neg_add_cancel (z x)] at h
  simpa [val, ← add_assoc] using h.comp_const_add (-z x) (z x)

public theorem rate_eq {y} (hz : z x = z y) (hq : x.2 = y.2) :
    rate x = rate y := by
  have h := axial_deriv x
  rw [hz, hq] at h
  rw [rate, rate, h.unique (axial_deriv y)]
  simp [val, hz, hq]

public theorem formula (hx : x ∈ qSlab.dom) :
    dampFld x = rate x := by
  rw [dampFld, TrigonometricField.mul_apply, TrigonometricField.mul_apply,
    speedFld_apply hx, recip_at hx, dz, pd_fac hx,
    mul_assoc, rate, map_mul, map_mul]

public theorem rate_support (hd : rate x ≠ 0) :
    Bw ≤ z x ∧ ‖z x‖ ≤ ‖emissionTimescale‖ ^ 2 ∧ x.2 ∈ Icc (3 / 4) (5 / 2) := by
  have nc (b : 𝓡) : ¬ ∀ᶠ a in 𝓝 (z x), factor a x.2 = b := by
    intro e
    have eq := (axial_deriv x).unique ((hasDerivAt_const _ b).congr_of_eventuallyEq e)
    exact hd (by simp [rate, eq])
  have hl : Bw ≤ z x := by
    by_contra! h
    apply nc Bw
    filter_upwards [gt_mem_nhds h] with a ha
    simp [factor, shaft_left ha.le]
  refine ⟨hl, ?_, ?_⟩
  · have h : z x ≤ 2 * extent := by
      by_contra! h
      exact nc _ ((lt_mem_nhds h).mono fun a ha => by rw [factor, shaft_right ha.le])
    trop [norm_mono (bot_pos.le.trans hl) h]
  · suffices openSpeed x.2 ≠ 0 from Ioo_subset_Icc_self (cgate.support (by norm_num) this)
    intro h
    exact nc Bw (Eventually.of_forall fun _ => by simp [factor, h])

public theorem rate_awake (hz : 0 < z x)
    (hl : ‖Bw‖ < ‖z x‖) (hr : ‖z x‖ ≤ ‖emissionTimescale‖) (hq : x.2 ∈ Icc (9 / 10) (21 / 10)) :
    rate x = (x.2 / z x : 𝓡) := by
  have lo : 2 * Bw < z x := by by_contra! h; trop [norm_mono hz.le h, hl]
  have hi : z x < extent := by by_contra! h; trop [norm_mono top_pos.le h, hr]
  have eq : dirDerivWithin univ ez val x = 1 := by
    refine (axial_deriv x).unique ((hasDerivAt_id (z x)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds lo, gt_mem_nhds hi] with _ a b using wake a.le b.le hq
  rw [rate, eq, val, wake lo.le hi.le hq, one_mul, div_eq_mul_inv]

private theorem steady (f : QFld)
    (eq : ∀ x ∈ qSlab.dom, ∀ y ∈ qSlab.dom, z x = z y → x.2 = y.2 → f x = f y)
    (hz : z v = 0) (hq : v.2 = 0) : Packet.pd v (Pack.single 0 f : Qpkt) = 0 := by
  suffices pd v f = 0 by rw [Packet.pd_single, this, Pack.single_zero]
  ext x hx
  rw [TrigonometricField.zero_apply, pd_apply _ _ hx]
  have h : ContinuousAt (fun s : 𝓡 => x + s • v) 0 := by fun_prop
  refine (hasDerivAt_dirDerivWithin_line (f.diff hx) v).unique
    ((hasDerivAt_const _ (f x)).congr_of_eventuallyEq ?_)
  filter_upwards [h.eventually (ev_dom (by simpa only [zero_smul, add_zero]))] with s hs
  exact eq _ hs x hx (by simp [hz]) (by simp [hq])

theorem steady_amp (hz : z v = 0) (hq : v.2 = 0) : Packet.pd v amp = 0 :=
  steady _ (fun _ hx _ hy a b => by rw [fac_at hx, fac_at hy, val, val, a, b]) hz hq

theorem steady_ramp (hz : z v = 0) (hq : v.2 = 0) : Packet.pd v recipAmp = 0 :=
  steady _ (fun _ hx _ hy a b => by rw [recip_at hx, recip_at hy, val, val, a, b]) hz hq

theorem steady_d (hz : z v = 0) (hq : v.2 = 0) : Packet.pd v damp = 0 :=
  steady _ (fun _ hx _ hy a b => by rw [formula hx, formula hy, rate_eq a b]) hz hq

end Attenuation

open Attenuation
public section

theorem compact_amp : CompactSym w amp := .single sym_fac
theorem compact_recipAmp : CompactSym w recipAmp := .single sym_recip
theorem compact_damp : CompactSym w damp := .single sym_d

theorem dy_damp : Packet.pd ((0, 1), 0) damp = 0 := steady_d rfl rfl
theorem dt_amp : Packet.dt amp = 0 := steady_amp rfl rfl

theorem norm_damp_apply (hx : x ∈ qSlab.dom) : ‖dampFld x‖ ≤ (max ‖B‖ ‖z x‖)⁻¹ := by
  rw [formula hx, norm_algebraMap']
  exact (rate_jet (norm_q hx).le).norm

theorem damp_nonneg (hx : x ∈ qSlab.dom) : ∃ d : 𝓡, 0 ≤ d ∧ dampFld x = d := by
  refine ⟨_, ?_, formula hx⟩
  refine mul_nonneg (qBand.pos hx.2).le (mul_nonneg ?_ (inv_nonneg.mpr (pos x).le))
  apply col_deriv_nonneg (axial_deriv x)
  filter_upwards [eventually_mem_nhdsWithin] with y (hy : y < z x) using mono _ hy.le

theorem damp_support (hx : x ∈ qSlab.dom) (hd : dampFld x ≠ 0) :
    Bw ≤ z x ∧ ‖z x‖ ≤ ‖emissionTimescale‖ ^ 2 ∧ x.2 ∈ Icc (3 / 4) (5 / 2) :=
  rate_support fun h => hd (by rw [formula hx, h, map_zero])

theorem damp_eq (hx : x ∈ qSlab.dom) (hz : 0 < z x)
    (hl : ‖Bw‖ < ‖z x‖) (hr : ‖z x‖ ≤ ‖emissionTimescale‖) (hq : x.2 ∈ Icc (9 / 10) (21 / 10)) :
    dampFld x = (x.2 / z x : 𝓡) := by rw [formula hx, rate_awake hz hl hr hq]

theorem star_damp : star damp = damp := by rw [damp, Pack.star_single, neg_zero, star_d]

theorem norm_damp : ‖damp‖ ≤ ‖B‖⁻¹ := by
  rw [damp, Pack.norm_single]
  exact norm_le fun _ hx => (norm_damp_apply hx).trans (inv_anti₀ Zone.bp' (le_max_left ..))

theorem da_amp : Packet.da amp = 0 := by simp [amp, Packet.da_single]

theorem amp_recip : amp * recipAmp = 1 := by
  rw [amp, recipAmp, Pack.single_mul_single, add_zero, cancel]
  rfl

theorem dq_amp : ‖dq amp * recipAmp‖ ≤ ‖B‖ := by
  change ‖Packet.pd eQ amp * recipAmp‖ ≤ _
  rw [amp, recipAmp, Packet.pd_single, Pack.single_mul_single, Pack.norm_single]
  refine le_trans (norm_le fun x hx => ?_) Zone.bp.le
  rw [TrigonometricField.mul_apply, pd_fac hx, recip_at hx, ← map_mul, norm_algebraMap']
  exact (log_jet zero_lt_one (fun _ hs => test_q (by simpa using hs.le))).norm

theorem dz_amp : speed * Packet.dz amp = damp * amp := by
  rw [amp, speed, damp, dampFld, Packet.dz, Packet.pd_single, Pack.single_mul_single,
    Pack.single_mul_single, mul_assoc _ recip, mul_comm recip fac, cancel, mul_one]

end

theorem twist (p) : amp * (travel p + damp * p) = travel (amp * p) := by
  rw [travel_mul, travel_apply amp, dt_amp, zero_add, dz_amp]
  ring

/-! ## Damped inverse -/

variable {p : Qpkt}

theorem eq_dret (p) : dret p = recipAmp * ret (amp * p) := rfl

theorem undo (p) : recipAmp * (amp * p) = p := by
  rw [← mul_assoc, mul_comm recipAmp, amp_recip, one_mul]

public section

theorem star_dret (p) : star (dret p) = dret (star p) := by
  rw [eq_dret, eq_dret, star_mul', recipAmp, Pack.star_single, neg_zero, star_recip,
    star_ret, star_mul', amp, Pack.star_single, neg_zero, star_fac]

theorem dret_right (hs : Packet.Silent p) : travel (dret p) + damp * dret p = p := by
  rw [← undo (travel _ + _), twist, eq_dret, ← mul_assoc, amp_recip, one_mul,
    ret_right (hs.mul_left amp), undo]

theorem dret_left (hs : Packet.Silent p) : dret (travel p + damp * p) = p := by
  rw [eq_dret, twist, ret_left (hs.mul_left amp), undo]

theorem dy_dret (hs : Packet.Silent p) : Packet.pd eY (dret p) = dret (Packet.pd eY p) := by
  rw [eq_dret, eq_dret, Packet.pd_mul, steady_ramp rfl rfl, zero_mul, zero_add,
    dy_ret (hs.mul_left amp), Packet.pd_mul, steady_amp rfl rfl, zero_mul, zero_add]

theorem patch_dret (hs : Packet.Silent p) {i} (hx : x ∈ qSlab.dom) {M}
    (h : ∀ y, Back x y → min ‖emissionTimescale‖ ‖z y‖ * ‖p i y‖ ≤ M) :
    ‖dret p i x‖ ≤ M := by
  have hp : 0 ≤ M := le_trans (by positivity) (h x (.refl hx))
  have patch : ‖ret (amp * p) i x‖ ≤ ‖val x‖ * M := by
    apply Sweep.patch (hs.mul_left amp i).still hx
    intro y b
    have le : ‖val y‖ ≤ ‖val x‖ := by
      apply norm_mono (pos y).le
      rw [val, val, b.speed]
      exact mono _ b.earlier
    rw [amp, Pack.single_mul_apply, sub_zero, TrigonometricField.mul_apply, fac_at b.mem]
    trop [h y b, hp, le]
  rw [eq_dret, recipAmp, Pack.single_mul_apply, sub_zero, TrigonometricField.mul_apply, recip_at hx]
  trop [patch, hp]

end
end Compact

public section

variable {p : Qpkt} {w : Width}

theorem Packet.Silent.travel (hs : Packet.Silent p) : Packet.Silent (travel p) :=
  (hs.pd _).add ((hs.pd _).mul_left _)

theorem Packet.Silent.dret (hs : Packet.Silent p) : Packet.Silent (dret p) :=
  (hs.mul_left amp).ret.mul_left recipAmp

theorem CompactSym.dret (hp : CompactSym w p) (hs : Packet.Silent p) :
    CompactSym w (dret p) :=
  compact_recipAmp.mul ((compact_amp.mul hp).ret (hs.mul_left amp))

end

@[expose] public section

/-! ## Conservative derivatives and travel -/

namespace Compact

/-- Conservative derivative in the axial direction. -/
def Tz : Qpkt →L[𝓒] Qpkt :=
  Packet.dz + dq.comp (ContinuousLinearMap.mul 𝓒 Qpkt damp)

/-- Conservative derivative in the angular direction. -/
def Ta : Qpkt →L[𝓒] Qpkt :=
  Packet.da + dq.comp (ContinuousLinearMap.mul 𝓒 Qpkt (damp * speed * pitch))

theorem Tz_apply (f) : Tz f = Packet.dz f + dq (damp * f) := rfl

theorem Ta_apply (f) : Ta f = Packet.da f + dq (damp * speed * pitch * f) := rfl

theorem dz_travel (f) : Packet.dz (travel f) = travel (Packet.dz f) := by
  rw [travel_apply, map_add, Packet.pd_mul, Packet.pd_comm, dz_speed, zero_mul, zero_add]
  rfl

theorem da_travel (f) : Packet.da (travel f) = travel (Packet.da f) := by
  rw [travel_apply, map_add, Packet.da_mul, da_speed,
    zero_mul, zero_add, ← Packet.pd_da, ← Packet.pd_da]
  rfl

theorem speed_mul_at (f : Qpkt) (i) {x} (hx : x ∈ qSlab.dom) :
    (speed * f) i x = x.2 * f i x := by
  rw [speed, Pack.single_mul_apply, sub_zero, TrigonometricField.mul_apply, speedFld_apply hx]

theorem travel_at (f : Qpkt) (i) {x} (hx : x ∈ qSlab.dom) :
    travel f i x = Packet.dt f i x + x.2 * Packet.dz f i x := by
  rw [travel_apply, ← speed_mul_at _ _ hx]
  rfl

open Packet

theorem no_damp_left : Agree {x | Frame.z x < Bw} damp 0 := by
  intro i x hx hl
  rw [damp, Pack.single_apply]
  split
  · by_contra h
    exact (damp_support hx h).1.not_gt hl
  · rfl

theorem no_flux_left (p) : Agree {x | Frame.z x < Bw} (dq (damp * p)) 0 := by
  have h := no_damp_left.mul_right p
  rw [zero_mul] at h
  exact (h.pd (isOpen_Iio.preimage Frame.z.continuous) _).trans (.of_eq (map_zero _))

theorem tz_left (p) : Agree {x | Frame.z x < Bw} (Tz p) (Packet.dz p) :=
  ((Agree.refl _ _).add (no_flux_left _)).trans (.of_eq (add_zero _))

theorem ta_left (p) : Agree {x | Frame.z x < Bw} (Ta p) (Packet.da p) := by
  rw [Ta_apply, mul_assoc, mul_assoc]
  exact ((Agree.refl _ _).add (no_flux_left _)).trans (.of_eq (add_zero _))

end Compact

namespace CompactSym

variable {f : Qpkt} {w : Width}

theorem travel (hf : CompactSym w f) : CompactSym w (travel f) :=
  hf.dt.add (compact_speed.mul hf.dz)

theorem Tz (hf : CompactSym w f) : CompactSym w (Tz f) :=
  hf.dz.add (compact_damp.mul hf).dq

theorem Ta (hf : CompactSym w f) : CompactSym w (Ta f) :=
  hf.da.add (((compact_damp.mul compact_speed).mul compact_pitch).mul hf).dq

end CompactSym

end
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

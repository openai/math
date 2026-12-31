module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingTone
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.JetScale
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiation and primitives in physical angle

The angular coordinate change is itself tame. Its displacement, Jacobian and
inverse Jacobian are admissible as auxiliary fields at label zero, so multiplication
works on the whole algebra. Using them we have physical-angle derivative and
q derivative at fixed physical angle; these commute. Then a primitive on
the oscillatory part, gaining control also of its q derivative.

## Fields implementing the coordinate change
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
variable [Scale] [Params] [FarApart]

-- Keep geometric hypotheses, as in Tone.

section

omit [FarApart] in
theorem stretch_pos : 0 < stretch := by trop []

theorem stretch_lt : stretch < 1 := by trop []

omit [Params] [FarApart] in
theorem shift_open : IsOpen shiftDom := qBand.tile.isOpen.prod isOpen_univ

omit [Params] [FarApart] in
theorem shift_mem {q} (hq : q ∈ qBand.dom) (α) : (q, α) ∈ shiftDom := ⟨hq, trivial⟩

namespace Dial
variable (d : Dial)

abbrev shiftCap (q α : 𝓡) :=
  {s : 𝓡 | ‖s‖ ≤ 1} ×ˢ {a : 𝓡 | ‖a‖ ≤ max stretch (d.rate q α)⁻¹}

section

omit [FarApart]

theorem jac_pos {q} (hq : q ∈ qBand.dom) (α) : 0 < d.jac q α :=
  lt_of_lt_of_le (by norm_num : (0 : 𝓡) < 1 / 10) (d.positive hq)

theorem reg_jac : RegularOn (Function.uncurry d.jac) shiftDom :=
  (RegularOn.const _).add (d.reg_shift.cds_univ shift_open [(0, 1)])

theorem period_jac : Function.Periodic (Function.uncurry d.jac) (0, d.period) := by
  intro p; exact congrArg (1 + ·) ((periodic_dirDerivWithin d.period_shift _) p)

theorem jet_jac {q} (hq : q ∈ qBand.dom) (α) :
    JetBound (d.shiftCap q α) (Function.uncurry d.jac) (q, α) 1 := by
  refine ((JetBound.const (1 : 𝓡)).add ((d.jet_shift hq).dirDerivWithin_of_width
    (0, 1) stretch_pos ?_)).mono (by rw [norm_one, div_self stretch_pos.ne', max_self])
  intro c hc
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ⟨norm_zero.trans_le zero_le_one, hc.trans_le (le_max_left ..)⟩

theorem norm_jac {q} (hq : q ∈ qBand.dom) (α) : ‖d.jac q α‖ = 1 :=
  le_antisymm (d.jet_jac hq α).norm (by
    have h := norm_mono (by norm_num) (show 1 / 10 ≤ d.jac q α from d.positive hq)
    trop [h])

end

end Dial

namespace Dial
variable (d : Dial)

private def proj : EchoPt →L[𝓡] (𝓡 × 𝓡) :=
  ((ContinuousLinearMap.snd ..).comp (.fst ..)).prod (.snd ..)

private def lift (f : (𝓡 × 𝓡) → 𝓡) : EchoPt → 𝓒 :=
  fun p => f (proj p)

/-- Entry of a real (q, angle)-function into a field. -/
@[no_expose] def angleField (f : (𝓡 × 𝓡) → 𝓡) := TrigonometricField.build drum (lift f)

/-- If the joint jets are affordable at shift cap, this gives the indicated
field values, even a tone at label zero provided periodic. -/
structure AngleSpec (f : (𝓡 × 𝓡) → 𝓡) (A : ℝ) : Prop where
  reg : RegularOn f shiftDom
  jet : ∀ {q}, q ∈ qBand.dom → ∀ α, JetBound (d.shiftCap q α) f (q, α) A

section

omit [FarApart]

private theorem shift_spec : d.AngleSpec d.shift stretch :=
  ⟨d.reg_shift, fun hq _ => d.jet_shift hq⟩

private theorem jac_spec : d.AngleSpec (Function.uncurry d.jac) 1 :=
  ⟨d.reg_jac, d.jet_jac⟩

private theorem inv_spec : d.AngleSpec (fun p => (d.jac p.1 p.2)⁻¹) 1 where
  reg := d.reg_jac.inv (fun _ hp => (d.jac_pos hp.1 _).ne')
  jet hq α := (d.jet_jac hq α).inv_unit (d.norm_jac hq α)

end

namespace AngleSpec
variable {d : Dial} {f : (𝓡 × 𝓡) → 𝓡} {A : ℝ}

private theorem coreJet (h : d.AngleSpec f A) {p} (hp : p ∈ drum.dom)
    {S : Set EchoPt} (hs : 0 ∈ S) (hm : MapsTo proj S (d.shiftCap p.1.2 p.2)) :
    JetBound S (lift f) p A :=
  ((h.jet hp.1.2 _).comp (f := proj) ((PositiveOrderJetBound.id hs Subset.rfl).clm proj hm)).ofReal

private theorem fits (h : d.AngleSpec f A) : drum.Fits (lift f) :=
  ⟨(h.reg.comp (RegularOn.id.clm proj) (fun _ hp => shift_mem hp.1.2 _)).ofReal,
    A, fun _ hp => h.coreJet hp drum.zero_mem_cap (fun _ hv =>
      ⟨le_trans hv.1.2 (d.q_radius.trans (inv_le_one_of_one_le₀ d.one_le_qRate)),
        le_trans hv.2 ((d.rate_radius ..).trans (le_max_right ..))⟩)⟩

theorem apply (h : d.AngleSpec f A) {p} (hp : p ∈ drum.dom) :
    angleField f p = f (p.1.2, p.2) := TrigonometricField.build_apply h.fits hp

theorem real (h : d.AngleSpec f A) : star (angleField f) = angleField f :=
  TrigonometricField.ext (fun _ hp => by rw [TrigonometricField.star_apply, h.apply hp]; simp)

private theorem cyclic (h : d.AngleSpec f A)
    (hc : Function.Periodic f (0, d.period)) :
    Function.Periodic (angleField f) (0, d.period) := by
  refine periodic_of_mem (cycle_mem _) (fun p hp => ?_)
  rw [h.apply ((cycle_mem _ _).mpr hp), h.apply hp]
  exact congrArg _ (hc (p.1.2, p.2))

private theorem pd (h : d.AngleSpec f A) {p} (hp : p ∈ drum.dom) (v : EchoPt) :
    TrigonometricField.pd v (angleField f) p = dirDerivWithin univ (v.1.2, v.2) f (p.1.2, p.2) := by
  have he : angleField f =ᶠ[𝓝 p] fun p => (f (proj p) : 𝓒) :=
    Eventually.mono (drum.isOpen.mem_nhds hp) (fun _ hx => h.apply hx)
  have hr : RegularAt f (proj p) := (h.jet hp.1.2 _).reg
  have hg : RegularAt proj p := RegularAt.id.clm _
  rw [TrigonometricField.pd_germ hp he,
    (hr.comp hg).cdr.dirDerivWithin_ofReal, hr.cdr.dirDerivWithin_after hg.cdr,
    dirDerivWithin_univ (f := proj), ContinuousLinearMap.fderiv]
  rfl

private theorem pd_zero (h : d.AngleSpec f A) {v : EchoPt}
    (hv : v.1.2 = 0) (ha : v.2 = 0) : TrigonometricField.pd v (angleField f) = 0 :=
  TrigonometricField.ext (fun _ hp => by
    rw [h.pd hp, hv, ha, Prod.mk_zero_zero, dirDerivWithin_univ, map_zero, map_zero]; rfl)

theorem tone [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {slow : Bool} (h : d.AngleSpec f A)
    (hc : Function.Periodic f (0, d.period)) : Tone slow d 0 (angleField f) := by
  refine tone_of_jet (A := A) ?_ (h.cyclic hc) (fun _ _ _ => zero_mem _) ?_
  · refine periodic_of_mem ez_mem_iff (fun p hp => ?_)
    rw [h.apply ((ez_mem_iff _).mpr hp), h.apply hp]
    simp [Frame.ez_prod]
  · intro p hp
    rw [unspin_zero, one_mul]
    exact (h.coreJet hp (d.cap_sub hp drum.zero_mem_cap) (fun _ hv =>
      ⟨le_trans hv.1.2 (inv_le_one_of_one_le₀ d.one_le_qRate),
        le_trans hv.2 (le_max_right stretch (d.rate p.1.2 p.2)⁻¹)⟩)).congr
          (Eventually.mono (drum.isOpen.mem_nhds hp) (fun _ hx => h.apply hx))

end AngleSpec

theorem pd_offset {p} (hp : p ∈ drum.dom) (v : EchoPt) :
    TrigonometricField.pd v d.offset p = dirDerivWithin univ (v.1.2, v.2) d.shift (p.1.2, p.2) :=
  d.shift_spec.pd hp v

theorem offset_apply {p} (hp : p ∈ drum.dom) :
    d.offset p = d.shift (p.1.2, p.2) := d.shift_spec.apply hp

theorem fac_apply {p} (hp : p ∈ drum.dom) :
    d.fac p = d.jac p.1.2 p.2 := d.jac_spec.apply hp

theorem fac_eq : d.fac = 1 + TrigonometricField.pd alphaDir d.offset := by
  apply TrigonometricField.ext
  intro p hp
  rw [d.fac_apply hp, TrigonometricField.add_apply, d.pd_offset hp,
    TrigonometricField.one_apply, jac, map_add, map_one]
  rfl

theorem invFac_apply {p} (hp : p ∈ drum.dom) :
    d.invFac p = cOfReal (d.jac p.1.2 p.2)⁻¹ := d.inv_spec.apply hp

theorem fac_invFac : d.fac * d.invFac = 1 := by
  apply TrigonometricField.ext
  intro p hp
  rw [TrigonometricField.mul_apply, d.fac_apply hp, d.invFac_apply hp, TrigonometricField.one_apply,
    cOfReal_apply, ← map_mul, mul_inv_cancel₀ (d.jac_pos hp.1.2 _).ne', map_one]

theorem cyclic_offset : Function.Periodic d.offset (0, d.period) :=
  d.shift_spec.cyclic d.period_shift

theorem norm_fac {p} (hp : p ∈ drum.dom) : ‖d.fac p‖ = 1 := by
  rw [d.fac_apply hp, norm_algebraMap', d.norm_jac hp.1.2]

theorem norm_invFac {p} (hp : p ∈ drum.dom) : ‖d.invFac p‖ = 1 := by
  rw [d.invFac_apply hp, cOfReal_apply, norm_algebraMap', norm_inv, d.norm_jac hp.1.2, inv_one]

theorem norm_pd_qDir_offset : ‖TrigonometricField.pd qDir d.offset‖ ≤ stretch := by
  refine TrigonometricField.norm_le (fun p hp => ?_)
  rw [d.pd_offset hp, norm_algebraMap']
  have h : (1, 0) ∈ d.shiftCap p.1.2 p.2 :=
    ⟨norm_one.le, norm_zero.trans_le (stretch_pos.le.trans (le_max_left ..))⟩
  exact ((d.jet_shift hp.1.2).cd h).norm

theorem real_offset : star d.offset = d.offset := d.shift_spec.real

theorem pd_hor_offset {v : EchoPt} (hv : v.1.2 = 0) (ha : v.2 = 0) :
    TrigonometricField.pd v d.offset = 0 := d.shift_spec.pd_zero hv ha

theorem real_fac : star d.fac = d.fac := d.jac_spec.real

theorem pd_hor_fac {v : EchoPt} (hv : v.1.2 = 0) (ha : v.2 = 0) :
    TrigonometricField.pd v d.fac = 0 := d.jac_spec.pd_zero hv ha

theorem real_invFac : star d.invFac = d.invFac := d.inv_spec.real

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {slow : Bool}

theorem tone_offset : Tone slow d 0 d.offset := d.shift_spec.tone d.period_shift

theorem tone_fac : Tone slow d 0 d.fac := d.jac_spec.tone d.period_jac

theorem tone_invFac : Tone slow d 0 d.invFac :=
  d.inv_spec.tone (fun p => congrArg Inv.inv (d.period_jac p))

end Dial

/-! ## The operators -/

namespace Dial
variable (d : Dial)

theorem rot_apply (f) (i) : d.rot f i = d.invFac * TrigonometricField.pd alphaDir (f i) := by
  rw [rot, sealImpl_eq, Pack.map_apply, smul_apply, smul_eq_mul]

theorem rot_eq (f) : d.rot f = Pack.single 0 d.invFac * Packet.pd alphaDir f :=
  Pack.ext (fun i => by rw [rot_apply, Pack.single_mul_apply, sub_zero, Packet.pd_apply])

theorem turn_eq (f) :
    d.turn f = Packet.pd qDir f - Pack.single 0 (TrigonometricField.pd qDir d.offset) * d.rot f := by
  rw [turn, sealImpl_eq, sub_apply,
    smul_apply, smul_eq_mul, Pack.embed_eq]

theorem rot_mul (f g) : d.rot (f * g) = d.rot f * g + f * d.rot g := by
  rw [rot_eq, rot_eq, rot_eq, Packet.pd_mul, mul_add, ← mul_assoc, mul_left_comm _ f]

theorem rot_call (f) : d.rot (call f) = 0 := by
  rw [rot_eq, pd_alphaDir_call, mul_zero]

theorem turn_apply (f) (i) :
    d.turn f i = TrigonometricField.pd qDir (f i) -
      TrigonometricField.pd qDir d.offset * d.rot f i := by
  rw [turn_eq, Pack.sub_apply, Packet.pd_apply, Pack.single_mul_apply, sub_zero]

theorem turn_call (f) : d.turn (call f) = call (dqP f) := by
  rw [turn_eq, pd_qDir_call, rot_call, mul_zero, sub_zero]

theorem fac_rot (f) (i) : d.fac * d.rot f i = TrigonometricField.pd alphaDir (f i) := by
  rw [d.rot_apply, ← mul_assoc, d.fac_invFac, one_mul]

theorem turn_rot (f) : d.turn (d.rot f) = d.rot (d.turn f) := by
  apply Pack.ext
  intro i
  have hc : TrigonometricField.pd qDir d.fac = TrigonometricField.pd alphaDir
    (TrigonometricField.pd qDir d.offset) := by
    have h1 : TrigonometricField.pd qDir (1 : TrigonometricField drum) =
      0 := TrigonometricField.pd_const _ 1
    rw [d.fac_eq, map_add, h1, zero_add, TrigonometricField.pd_comm]
  rw [d.turn_apply, d.rot_apply (d.turn f), d.turn_apply, map_sub,
    TrigonometricField.pd_comm alphaDir qDir, ← d.fac_rot,
      TrigonometricField.pd_mul, TrigonometricField.pd_mul, hc,
    add_sub_add_left_eq_sub, mul_sub, ← mul_assoc,
    mul_comm d.invFac, d.fac_invFac, one_mul,
    d.rot_apply (d.rot f), mul_left_comm d.invFac]

variable {d : Dial}

theorem Bare.offset (hb : d.Bare) : d.offset = 0 :=
  TrigonometricField.ext
    (fun p hp => by rw [d.offset_apply hp, hb.identity, Pi.zero_apply, map_zero]; rfl)

theorem Bare.rot_apply (hb : d.Bare) (g) : d.rot g = Packet.pd alphaDir g := by
  have hf : d.fac = 1 := by rw [d.fac_eq, hb.offset, map_zero, add_zero]
  exact Pack.ext (fun i => by rw [Packet.pd_apply, ← d.fac_rot, hf, one_mul])

theorem Bare.turn_apply (hb : d.Bare) (g) : d.turn g = Packet.pd qDir g := by
  rw [turn_eq, hb.offset, map_zero, Pack.single_zero, zero_mul, sub_zero]

end Dial

/-! ## Class preservation and weighted costs -/

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable {d : Dial} {f : Echo} {slow : Bool} {x : PlainPt} {A : ℝ}

theorem ClearAux.rot (hf : ClearAux slow d f) : ClearAux slow d (d.rot f) := by
  rw [d.rot_eq]
  exact (d.tone_invFac.single₀ d.real_invFac).mul (hf.pd _)

theorem ClearAux.turn (hf : ClearAux slow d f) : ClearAux slow d (d.turn f) := by
  rw [d.turn_eq, ← Packet.pd_single]
  exact (hf.pd _).sub (((d.tone_offset.single₀ d.real_offset).pd qDir).mul hf.rot)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearEcho.rot_off (hf : ClearEcho slow d f) (hx : x ∈ plain.dom)
    (ha : x.2 ∉ d.ang) (i α) : d.rot f i (x, α) = 0 := by
  rw [d.rot_apply, TrigonometricField.mul_apply, hf.pd_flat hx ha,
    show alphaDir.1 =
      0 by rfl, TrigonometricField.pd_zero_dir, TrigonometricField.zero_apply, mul_zero]

theorem ClearEcho.rot (hf : ClearEcho slow d f) : ClearEcho slow d (d.rot f) :=
  ⟨hf.toClearAux.rot, fun hx ha i α β =>
    (hf.rot_off hx ha i α).trans (hf.rot_off hx ha i β).symm⟩

theorem ClearEcho.turn (hf : ClearEcho slow d f) : ClearEcho slow d (d.turn f) := by
  refine ⟨hf.toClearAux.turn, fun hx ha i α β => ?_⟩
  rw [d.turn_apply, TrigonometricField.sub_apply, TrigonometricField.sub_apply,
    TrigonometricField.mul_apply, TrigonometricField.mul_apply,
    hf.rot_off hx ha, hf.rot_off hx ha, mul_zero, mul_zero, hf.pd_flat hx ha,
    hf.pd_flat hx ha qDir i β]

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem Dial.At.turn {B C : ℝ} (hq : d.At (Packet.pd qDir f) x A) (hr : d.At (d.rot f) x B)
    (hA : A ≤ C) (hB : stretch * B ≤ C) : d.At (d.turn f) x C := by
  rw [d.turn_eq]
  exact (hq.mono hA).sub (((single_zero hq.mem (fun _ =>
    (TrigonometricField.norm_apply_le ..).trans d.norm_pd_qDir_offset)).mul hr).mono hB)

namespace ClearAux

theorem rot_at (hf : ClearAux slow d f) (ha : d.At f x A) :
    d.At (d.rot f) x (A * scalePowerNorm 1.001) := by
  refine ⟨ha.mem, fun i α => ?_⟩
  rw [d.rot_apply, TrigonometricField.mul_apply, norm_mul, d.norm_invFac (echo_mem ha.mem α), one_mul]
  exact (hf.alpha_at ha).bound i α

theorem rot_at_bare (hf : ClearAux slow d f) (hb : d.Bare) (ha : d.At f x A) :
    d.At (d.rot f) x A := by
  rw [hb.rot_apply]
  exact hf.alpha_at_bare hb ha

end ClearAux
end


namespace Dial
variable (d : Dial)

variable {x : PlainPt} {u v : TrigonometricField drum}

theorem angle_ni (hx : x ∈ plain.dom) (u : TrigonometricField drum) (α) {S} :
    NearlyInternalOn (fun s => u (x, α + s)) S :=
  u.reg.ni.comp ((NearlyInternalOn.const _).prod ((NearlyInternalOn.const _).add .id))
    (fun _ _ => echo_mem hx _)

theorem angle_deriv (hx : x ∈ plain.dom) (u : TrigonometricField drum) (α s) :
    HasDerivAt (fun s => u (x, α + s)) (TrigonometricField.pd alphaDir u (x, α + s)) s := by
  have h : HasDerivAt (fun s => (x, α + s)) alphaDir s :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' s).const_add _)
  exact u.along h (echo_mem hx _)

theorem norm_listener_at (b) (hx : x ∈ plain.dom) {A : ℝ}
    (h : ∀ α, ‖u (x, α)‖ ≤ A) (α) : ‖d.listener b u (x, α)‖ ≤ A := by
  rw [listener_apply _ _ _ hx]
  refine (norm_intervalIntegral_le ((d.kernel_ni _).smul (angle_ni hx u α)) (A := A) ?_).trans ?_
  · intro s hs
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (d.norm_kernel b hs)).trans (h _)
  · rw [sub_zero, d.norm_period, one_mul]

theorem listener_congr (b) (hx : x ∈ plain.dom)
    (h : ∀ α, u (x, α) = v (x, α)) (α) :
    d.listener b u (x, α) = d.listener b v (x, α) := by
  simp only [listener_apply _ _ _ hx, h]

theorem listener_mul (b) (hx : x ∈ plain.dom) {c : 𝓒}
    (h : ∀ α, u (x, α) = c * v (x, α)) (α) :
    d.listener b u (x, α) = c * d.listener b v (x, α) := by
  rw [d.listener_congr b hx (v := c • v) h, map_smul]
  rfl

theorem listener_mean (u) (hx : x ∈ plain.dom) (α) :
    d.listener false u (x, α) = d.period⁻¹ • intervalIntegral 0 d.period (fun s => u (x, α + s)) := by
  simp only [listener_apply _ _ _ hx, kernel]
  simpa using intervalIntegral_smul (a := 0) (b := d.period) (angle_ni hx u α) d.period⁻¹

theorem listener_one : d.listener false 1 = 1 := by
  apply TrigonometricField.ext
  rintro ⟨x, α⟩ hp
  simp [listener_mean _ _ hp.1, inv_smul_smul₀ d.period_pos.ne']

theorem listener_mean_pd (hu : Function.Periodic u (0, d.period)) :
    d.listener false (TrigonometricField.pd alphaDir u) = 0 := by
  apply TrigonometricField.ext
  rintro ⟨x, α⟩ hp
  rw [d.listener_mean _ hp.1,
    intervalIntegral_eq_sub (angle_ni hp.1 u α)
      (fun s _ => (angle_deriv hp.1 u α s).hasDerivWithinAt)]
  have h : u (x, α + d.period) = u (x, α) := by simpa using hu (x, α)
  rw [h, add_zero, sub_self, smul_zero, TrigonometricField.zero_apply]

omit [FarApart] in
theorem kernel_deriv (s) : HasDerivAt (d.kernel true) (d.kernel false s) s :=
  (hasDerivAt_id' s).div_const d.period

theorem listener_prim_pd (hu : Function.Periodic u (0, d.period)) :
    d.listener true (TrigonometricField.pd alphaDir u) = u - d.listener false u := by
  apply TrigonometricField.ext
  rintro ⟨x, α⟩ hp
  rw [d.listener_apply _ _ hp.1, TrigonometricField.sub_apply, d.listener_apply _ _ hp.1,
    intervalIntegral_parts (d.kernel_ni true) (d.kernel_ni false)
      (angle_ni hp.1 u α) (angle_ni hp.1 (TrigonometricField.pd alphaDir u) α)
      (fun s _ => (d.kernel_deriv s).hasDerivWithinAt)
      (fun s _ => (angle_deriv hp.1 u α s).hasDerivWithinAt)]
  have h : u (x, α + d.period) = u (x, α) := by simpa using hu (x, α)
  simp [kernel, d.period_pos.ne', h]

theorem angle_const (h : TrigonometricField.pd alphaDir u = 0)
    (hx : x ∈ plain.dom) (α β) : u (x, α) = u (x, β) := by
  have e := intervalIntegral_eq_sub (a := β) (b := α) (angle_ni hx u 0)
    (f := fun s => TrigonometricField.pd alphaDir u (x, 0 + s))
    (fun s _ => (angle_deriv hx u 0 s).hasDerivWithinAt)
  simpa [h, sub_eq_zero] using e.symm

theorem listener_periodic (b) {v : EchoPt} (hv : ∀ p, p + v ∈ drum.dom ↔ p ∈ drum.dom)
    (hu : Function.Periodic u v) : Function.Periodic (d.listener b u) v := by
  apply periodic_of_mem hv
  rintro ⟨x, α⟩ hp
  have hx : x + v.1 ∈ plain.dom := ((hv _).mpr hp).1
  change d.listener b u (x + v.1, α + v.2) = _
  rw [listener_apply _ _ _ hx, listener_apply _ _ _ hp.1]
  refine intervalIntegral_congr (fun s _ => ?_)
  dsimp only
  rw [add_right_comm]
  exact congrArg _ (hu (x, α + s))

end Dial

/-!
## Listening on high-frequency labels

On these labels decompose as a derivative plus a power-small residual;
this can be iterated without exiting the symbol class, including the
weighted amplitude estimates. Thus the convolution mean vanishes. Then
the same decomposition handles the primitive.
-/

namespace Tone

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  {slow : Bool} {d : Dial} {i : Label} {u : TrigonometricField drum}

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem high (hu : Tone slow d i u) (hi : i ≠ 0) (hn : u ≠ 0) : ¬Label.low i := by
  by_contra hl
  exact hn (TrigonometricField.ext (fun _ hp => hu.vanishes hp (fun h => d.high h hi hl)))

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
private theorem freq_lb (hi : ¬Label.low i) (d : Dial) : 1 ≤ ‖ifreq i‖ :=
  (d.one_le_rate 0 0).trans ((d.rate_le ..).trans ((carrier_gap hi).le.trans_eq
    (norm_ifreq i).symm))

private def remd (i) (u : TrigonometricField drum) :=
    u - (ifreq i)⁻¹ • TrigonometricField.pd alphaDir u

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
private theorem remd_norm (h : ifreq i ≠ 0) (p) :
    ‖remd i u p‖ = ‖ifreq i‖⁻¹ * ‖TrigonometricField.pd alphaDir (unspin i * u) p‖ := by
  rw [pd_unspin_mul, show alphaDir.2 = 1 by rfl, map_one, mul_one,
    norm_unspin_mul, ← norm_inv, ← norm_smul,
      TrigonometricField.sub_apply, TrigonometricField.smul_apply,
    smul_sub, inv_smul_smul₀ h, norm_sub_rev]
  rfl

private def tail (i : Label) (u : TrigonometricField drum) : ℕ → TrigonometricField drum
| 0 => u
| n + 1 => remd i (tail i u n)

private theorem tone_tail (hu : Tone slow d i u) (n) : Tone slow d i (tail i u n) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact ih.sub ((ih.pd _).smul _)

private theorem tendsto_tail (hu : Tone slow d i u) (hi : ¬Label.low i) :
    Tendsto (tail i u) atTop (𝓝 0) := by
  have hp := zero_lt_one.trans_le (freq_lb hi d)
  let c := ‖ifreq i‖⁻¹ * ‖Om / Slot.rStar‖
  have hc : c < 1 := (inv_mul_lt_one₀ hp).mpr (by rw [norm_ifreq]; exact carrier_gap hi)
  refine (summable_of_ratio_norm_eventually_le hc
    (Eventually.of_forall fun n => TrigonometricField.norm_le (fun p h => ?_))).tendsto_atTop_zero
  unfold c
  rw [tail, remd_norm (norm_pos_iff.mp hp), mul_assoc,
    mul_comm ‖Om / Slot.rStar‖]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((tone_tail hu n).envelope_deriv h.1 p.2
    (fun _ _ => TrigonometricField.norm_apply_le ..)).trans
    (mul_le_mul_of_nonneg_left (d.rate_le ..) (norm_nonneg _))

private theorem tendsto_listener_tail (hu : Tone slow d i u) (hi : ¬Label.low i) (b) :
    Tendsto (fun n => d.listener b (tail i u n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, map_zero] using
    ((d.listener b).continuous.tendsto 0).comp (tendsto_tail hu hi)

theorem listener_mean_zero (hu : Tone slow d i u) (hi : i ≠ 0) :
    d.listener false u = 0 := by
  by_cases h : u = 0
  · rw [h, map_zero]
  refine tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_listener_tail hu (hu.high hi h) false).congr (fun n => ?_))
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tail, remd, map_sub, map_smul, d.listener_mean_pd (tone_tail hu n).cyclic,
      smul_zero, sub_zero]
    exact ih

/-- Transfer a closed additive property (such as legality or the
weighted bound) to the primitive convolution by the high-frequency
expansion. -/
private theorem listener_mem (hu : Tone slow d i u) (hi : i ≠ 0)
    (P : TrigonometricField drum → Prop) (hc : IsClosed {g | P g}) (hz : P 0)
    (ha : ∀ v w, P v → P w → P (v + w))
    (h : ¬Label.low i → ∀ n, P ((ifreq i)⁻¹ • tail i u n)) :
    P (d.listener true u) := by
  by_cases e : u = 0
  · rw [e, map_zero]; exact hz
  have hi' := hu.high hi e
  have ht := (tendsto_listener_tail hu hi' true).const_sub (d.listener true u)
  rw [sub_zero] at ht
  apply hc.mem_of_tendsto ht
  refine Eventually.of_forall (fun n => ?_)
  induction n with
  | zero => rw [tail, sub_self]; exact hz
  | succ n ih =>
    rw [tail, remd, map_sub, map_smul, d.listener_prim_pd (tone_tail hu n).cyclic,
      (tone_tail hu n).listener_mean_zero hi, sub_zero, sub_sub_eq_add_sub, add_sub_right_comm]
    exact ha _ _ ih (h hi' n)

theorem listener_high (hu : Tone slow d i u) (hi : i ≠ 0) :
    Tone slow d i (d.listener true u) :=
  listener_mem hu hi _ (isClosed_tone i) .zero (fun _ _ => Tone.add)
    (fun _ n => (tone_tail hu n).smul _)

theorem listener_bound (hu : Tone slow d i u) {x} (hx : x ∈ plain.dom)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ α, ‖u (x, α)‖ ≤ A * (d.weight α).w i)
    (α) : ‖d.listener true u (x, α)‖ ≤ A * (d.weight α).w i := by
  by_cases hi : i = 0
  · subst i
    simp only [LWeight.zero, mul_one] at h ⊢
    exact d.norm_listener_at true hx h α
  apply listener_mem hu hi (fun v => ‖v (x, α)‖ ≤ A * (d.weight α).w i)
  · exact isClosed_le (TrigonometricField.continuous_apply _).norm continuous_const
  · rw [TrigonometricField.zero_apply, norm_zero]
    exact mul_nonneg hA (LWeight.nonneg ..)
  · intro v w hv hw
    rw [TrigonometricField.add_apply]
    exact um_add hv hw
  intro hi' n
  have hp := zero_lt_one.trans_le (freq_lb hi' d)
  rw [TrigonometricField.smul_apply, norm_smul, norm_inv]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (freq_lb hi' d))).trans ?_
  induction n generalizing α with
  | zero => exact h _
  | succ n ih =>
    rw [tail, remd_norm (norm_pos_iff.mp hp), inv_mul_le_iff₀ hp,
      mul_comm ‖ifreq i‖, norm_ifreq]
    exact ((tone_tail hu n).envelope_deriv_weighted hx hA ih α).trans
      (mul_le_mul_of_nonneg_left ((d.rate_le ..).trans (carrier_gap hi').le)
        (mul_nonneg hA (LWeight.nonneg ..)))

end Tone

/-!
## Listening on legal packets, including Jacobian
-/

namespace Dial
variable (d : Dial)

def gather (b : Bool) : Echo →L[𝓒] Echo :=
  sealImpl (Pack.map (d.tuned b))

theorem gather_apply (b f i) :
    d.gather b f i = d.listener b (d.fac * f i) := by
  rw [gather, sealImpl_eq, Pack.map_apply, tuned, sealImpl_eq, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply]

theorem gather_call_mul (b f g) : d.gather b (call f * g) = call f * d.gather b g := by
  apply Pack.ext
  intro i
  rw [gather_apply, call_def, Pack.single_mul_apply, Pack.single_mul_apply, sub_zero, gather_apply,
    mul_left_comm d.fac]
  apply TrigonometricField.ext
  rintro ⟨x, α⟩ hp
  rw [TrigonometricField.mul_apply, TrigonometricField.fst_apply _ hp]
  exact d.listener_mul b hp.1 (fun β => by
    rw [TrigonometricField.mul_apply, TrigonometricField.fst_apply _ (echo_mem hp.1 β)]) α

theorem gather_pd (b f) {v : EchoPt} (hv : v.1.2 = 0) (ha : v.2 = 0) :
    d.gather b (Packet.pd v f) = Packet.pd v (d.gather b f) := by
  apply Pack.ext
  intro i
  rw [gather_apply, Packet.pd_apply, Packet.pd_apply,
    gather_apply, pd_listener, TrigonometricField.pd_mul,
    d.pd_hor_fac hv ha, zero_mul, zero_add]

theorem gather_star (b f) : d.gather b (star f) = star (d.gather b f) := by
  apply Pack.ext
  intro i
  rw [gather_apply, Pack.star_apply, Pack.star_apply, gather_apply,
    ← listener_star, star_mul', d.real_fac]

theorem norm_gather_at (b) {x} (hx : x ∈ plain.dom) {f : Echo} {i} {A : ℝ}
    (h : ∀ α, ‖f i (x, α)‖ ≤ A) (α) : ‖d.gather b f i (x, α)‖ ≤ A := by
  rw [gather_apply]
  refine d.norm_listener_at b hx (fun β => ?_) α
  rw [TrigonometricField.mul_apply, norm_mul, d.norm_fac (echo_mem hx β), one_mul]
  exact h _

theorem listener_mean_fac : d.listener false d.fac = 1 := by
  rw [fac_eq, map_add, listener_one, d.listener_mean_pd d.cyclic_offset, add_zero]

theorem gather_flat {x} (hx : x ∈ plain.dom) {f : Echo} {i} {c}
    (h : ∀ α, f i (x, α) = c) (α) :
    d.gather false f i (x, α) = c := by
  rw [gather_apply, d.listener_mul false hx (v := d.fac) (c := c) (fun β => by
    rw [TrigonometricField.mul_apply, h β, mul_comm]),
      listener_mean_fac, TrigonometricField.one_apply, mul_one]

private theorem rate_listener (b) {u : TrigonometricField drum} {v} {ρ : EchoPt → ℝ}
    (h : TrigonometricField.Rate v ρ u) (hρ : ∀ x α β, ρ (x, α) = ρ (x, β)) :
    TrigonometricField.Rate v ρ (d.listener b u) := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, ?_⟩
  rintro ⟨x, α⟩ hp n
  rw [TrigonometricField.pdn_map (d.pd_listener b v)]
  exact d.norm_listener_at b hp.1 (fun β => by rw [hρ x α β]; exact h _ (echo_mem hp.1 β) n) _

end Dial

section

variable {d : Dial} {f g : Echo} {x : PlainPt} {A : ℝ}
variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {slow : Bool}

theorem Tone.listener {i u} (hu : Tone slow d i u) (b) :
    Tone slow d i (d.listener b u) := by
  by_cases hi : i ≠ 0
  · cases b
    · rw [hu.listener_mean_zero hi]; exact .zero
    · exact hu.listener_high hi
  push Not at hi
  subst i
  have ha : TrigonometricField.pd alphaDir (d.listener false u) = 0 := by
    rw [d.pd_listener, d.listener_mean_pd hu.cyclic]
  have hm : TrigonometricField.Rate alphaDir (fun p => d.rate p.1.2 p.2) (d.listener false u) :=
    .of_pd_eq_zero (fun _ _ => (d.rate_pos ..).le) ha
  refine ⟨⟨d.listener_periodic b ez_mem_iff hu.period,
      d.rate_listener b hu.time (fun _ _ _ => rfl),
      d.rate_listener b hu.space (fun _ _ _ => rfl)⟩,
    d.rate_listener b hu.q (fun _ _ _ => rfl),
    d.listener_periodic b (cycle_mem _) hu.cyclic, ?_, fun _ _ => zero_mem _⟩
  have h := hu.alpha
  rw [unspin_zero, one_mul] at h ⊢
  cases b
  · exact hm
  · apply TrigonometricField.Rate.of_pd zero_lt_one (fun _ _ => d.one_le_rate ..)
    rw [d.pd_listener, d.listener_prim_pd hu.cyclic]
    exact h.sub hm

theorem ClearAux.gather (hf : ClearAux slow d f) (b) : ClearAux slow d (d.gather b f) where
  tone i := by rw [d.gather_apply]; exact (d.tone_fac.mul₀ (hf.tone i)).listener b
  real := by rw [← d.gather_star, hf.real]

theorem ClearAux.gather_at (hf : ClearAux slow d f) (ha : d.At f x A) :
    d.At (d.gather true f) x A := by
  refine ⟨ha.mem, fun i α => ?_⟩
  rw [d.gather_apply]
  refine (d.tone_fac.mul₀ (hf.tone i)).listener_bound ha.mem ha.nonneg (fun β => ?_) α
  rw [TrigonometricField.mul_apply, norm_mul, d.norm_fac (echo_mem ha.mem β), one_mul]
  exact ha.bound i β

end

/-!
## Angular projections
-/

namespace Dial
variable (d : Dial)

theorem hum_eq (f) : d.hum f = d.osc (d.gather true (d.osc f)) := by
  rw [hum, sealImpl_eq, gather, sealImpl_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

theorem avg_eq (f) : d.avg f = TrigonometricField.slice 0 (d.gather false f 0) := by
  rw [avg, sealImpl_eq, gather, sealImpl_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Pack.proj_apply, Pack.map_apply]

theorem avg_at (f) {x} (hx : x ∈ plain.dom) :
    d.avg f x = d.gather false f 0 (x, 0) := by
  rw [avg_eq]
  exact TrigonometricField.slice_apply _ (show 0 ∈ axisTile.dom from trivial) hx

theorem avg_apply (f) {x} (hx : x ∈ plain.dom) :
    d.avg f x = d.period⁻¹ • intervalIntegral 0 d.period (fun α => d.fac (x, α) * f 0 (x, α)) := by
  simp only [d.avg_at _ hx, gather_apply, listener_mean _ _ hx,
    zero_add, TrigonometricField.mul_apply]

theorem norm_avg_at (f) {x} (hx : x ∈ plain.dom)
    {A : ℝ} (h : ∀ α, ‖f 0 (x, α)‖ ≤ A) :
    ‖d.avg f x‖ ≤ A := by
  rw [d.avg_at _ hx]
  exact d.norm_gather_at false hx h 0

theorem avg_call (f) : d.avg (call f) = f :=
  TrigonometricField.ext (fun _ hx => (d.avg_at _ hx).trans
    (d.gather_flat hx (call_zero_apply f hx) _))

theorem osc_apply (f) : d.osc f = f - call (d.avg f) := by
  rw [osc, sealImpl_eq, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

theorem osc_call (f) : d.osc (call f) = 0 := by
  rw [osc_apply, avg_call, sub_self]

theorem avg_osc (f) : d.avg (d.osc f) = 0 := by
  rw [osc_apply, map_sub, avg_call, sub_self]

theorem osc_osc (f) : d.osc (d.osc f) = d.osc f := by
  rw [osc_apply, avg_osc, map_zero, sub_zero]

theorem avg_hum (f) : d.avg (d.hum f) = 0 := by
  rw [hum_eq, avg_osc]

theorem hum_osc (f) : d.hum (d.osc f) = d.hum f := by
  rw [hum_eq, osc_osc, ← hum_eq]

theorem avg_call_mul (f g) : d.avg (call f * g) = f * d.avg g := by
  apply TrigonometricField.ext
  intro x hx
  rw [d.avg_at _ hx, TrigonometricField.mul_apply, d.avg_at _ hx, gather_call_mul,
    call_def, Pack.single_mul_apply, sub_zero, TrigonometricField.mul_apply,
      TrigonometricField.fst_apply _ (echo_mem hx _)]

theorem avg_mul_call (f g) : d.avg (f * call g) = d.avg f * g := by
  rw [mul_comm, avg_call_mul, mul_comm]

theorem osc_call_mul (f g) : d.osc (call f * g) = call f * d.osc g := by
  rw [osc_apply, osc_apply, avg_call_mul, call_mul, mul_sub]

theorem rot_osc (f) : d.rot (d.osc f) = d.rot f := by
  rw [osc_apply, map_sub, rot_call, sub_zero]

variable {d : Dial} {f : Echo} {x : PlainPt} {A : ℝ}

theorem At.avg (ha : d.At f x A) : ‖d.avg f x‖ ≤ A :=
  d.norm_avg_at f ha.mem (ha.val 0)

theorem At.osc (ha : d.At f x A) : d.At (d.osc f) x A := by
  rw [osc_apply]
  exact ha.sub (.call ha.mem ha.avg)

end Dial

namespace Dial
variable (d : Dial)

theorem avg_pd (f) {v : PlainPt} (hv : v.2 = 0) :
    d.avg (Packet.pd (v, 0) f) = TrigonometricField.pd v (d.avg f) := by
  rw [avg_eq, avg_eq, d.gather_pd _ _ hv rfl, Packet.pd_apply, TrigonometricField.pd_slice]

theorem osc_pd (f) {v : PlainPt} (hv : v.2 = 0) :
    d.osc (Packet.pd (v, 0) f) = Packet.pd (v, 0) (d.osc f) := by
  rw [osc_apply, osc_apply, d.avg_pd _ hv, map_sub, pd_call]

theorem avg_dz (f) : d.avg (Packet.dz f) = TrigonometricField.dz (d.avg f) :=
  d.avg_pd (v := Frame.ez) f rfl

theorem osc_dz (f) : d.osc (Packet.dz f) = Packet.dz (d.osc f) :=
  d.osc_pd (v := Frame.ez) f rfl

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem avg_strideE (f) : d.avg (strideE f) = stride (d.avg f) := by
  rw [strideE_eq, avg_call_mul, avg_dz, stride_apply]

theorem osc_strideE (f) : d.osc (strideE f) = strideE (d.osc f) := by
  rw [strideE_eq, osc_call_mul, osc_dz, strideE_eq]

end Dial

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable {d : Dial} {f : Echo} {slow : Bool} {x : PlainPt} {A : ℝ}

theorem ClearAux.avg (hf : ClearAux slow d f) : Clear slow d.qRate (d.avg f) := by
  rw [d.avg_eq]
  have ht := (hf.gather false).tone 0
  have hz : star (d.gather false f 0) = d.gather false f 0 := by
    have := congrArg (fun g : Echo => g 0) (hf.gather false).real
    simpa only [Pack.star_apply, neg_zero] using this
  refine ⟨⟨ht.toSilk.slice (show 0 ∈ axisTile.dom from trivial), ?_⟩, ht.q.slice trivial⟩
  rw [TrigonometricField.slice, ← TrigonometricField.pull_star, hz]

theorem ClearAux.osc (hf : ClearAux slow d f) : ClearAux slow d (d.osc f) := by
  rw [d.osc_apply]
  exact hf.sub hf.avg.call.toClearAux

theorem ClearAux.hum (hf : ClearAux slow d f) : ClearAux slow d (d.hum f) := by
  rw [d.hum_eq]
  exact (hf.osc.gather true).osc

theorem ClearEcho.osc (hf : ClearEcho slow d f) : ClearEcho slow d (d.osc f) := by
  rw [d.osc_apply]
  exact hf.sub hf.toClearAux.avg.call

theorem ClearAux.gather_mean (hf : ClearAux slow d f) :
    d.gather false f = call (d.avg f) := by
  apply Pack.ext
  intro i
  have ht := d.tone_fac.mul₀ (hf.tone i)
  by_cases hi : i ≠ 0
  · rw [d.gather_apply, ht.listener_mean_zero hi, call_ne_zero _ hi]
  push Not at hi
  subst i
  apply TrigonometricField.ext
  rintro ⟨x, α⟩ hp
  rw [call_zero_apply _ hp.1, d.avg_at _ hp.1, d.gather_apply]
  exact Dial.angle_const (by rw [d.pd_listener, d.listener_mean_pd ht.cyclic]) hp.1 α 0

theorem ClearEcho.off (hf : ClearEcho slow d f) (hx : x ∈ plain.dom)
    (hn : x.2 ∉ d.ang) (α) :
    Packet.ev (x, α) f = Pack.embed (d.avg f x) := by
  rw [← call_apply (d.avg f) (echo_mem hx α), ← hf.toClearAux.gather_mean]
  exact Pack.ext (fun i => (d.gather_flat hx (fun β => hf.flat hx hn i β α) α).symm)

theorem ClearAux.hum_at (hf : ClearAux slow d f) (ha : d.At f x A) : d.At (d.hum f) x A := by
  rw [d.hum_eq]
  exact (hf.osc.gather_at ha.osc).osc

theorem ClearEcho.hum (hf : ClearEcho slow d f) : ClearEcho slow d (d.hum f) := by
  refine ⟨hf.toClearAux.hum, ?_⟩
  intro x hx hn i α β
  have ho : d.At (d.osc f) x 0 := by
    refine ⟨hx, fun j a => ?_⟩
    rw [← Packet.ev_apply, d.osc_apply, map_sub,
      hf.off hx hn, call_apply _ (echo_mem hx a), sub_self, Pack.zero_apply, norm_zero, zero_mul]
  have h := hf.toClearAux.osc.hum_at ho
  rw [d.hum_osc] at h
  exact (norm_le_zero_iff.mp (h.val i α)).trans (norm_le_zero_iff.mp (h.val i β)).symm

/-!
## Angular mean, primitive, lifted derivatives
-/

namespace ClearAux

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem avg_rot (hf : ClearAux slow d f) : d.avg (d.rot f) = 0 := by
  rw [d.avg_eq, d.gather_apply, d.fac_rot, d.listener_mean_pd (hf.tone 0).cyclic, map_zero]

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem osc_rot (hf : ClearAux slow d f) : d.osc (d.rot f) = d.rot f := by
  rw [d.osc_apply, hf.avg_rot, map_zero, sub_zero]

theorem rot_gather (hf : ClearAux slow d f) (ha : d.avg f = 0) :
    d.rot (d.gather true f) = f := by
  have hz : d.gather false f = 0 := by rw [hf.gather_mean, ha, map_zero]
  apply Pack.ext
  intro i
  have ht := d.tone_fac.mul₀ (hf.tone i)
  rw [d.rot_apply, d.gather_apply, d.pd_listener, d.listener_prim_pd ht.cyclic,
    ← d.gather_apply, hz, Pack.zero_apply, sub_zero, ← mul_assoc, mul_comm d.invFac,
    d.fac_invFac, one_mul]

theorem rot_hum (hf : ClearAux slow d f) : d.rot (d.hum f) = d.osc f := by
  rw [d.hum_eq, d.rot_osc, hf.osc.rot_gather (d.avg_osc _)]

theorem avg_turn (hf : ClearAux slow d f) : d.avg (d.turn f) = dqP (d.avg f) := by
  have h := hf.hum.turn.avg_rot
  rw [← d.turn_rot, hf.rot_hum, d.osc_apply, map_sub, map_sub,
    d.turn_call, d.avg_call, sub_eq_zero] at h
  exact h

theorem turn_hum_at (hf : ClearAux slow d f) (hx : x ∈ plain.dom)
    (h : ∀ q ∈ qBand.dom, ‖q - x.2‖ < d.qRate⁻¹ → d.At f (x.1, q) A) :
    d.At (d.turn (d.hum f)) x (A * d.qRate) := by
  have ha : d.At f x A := h _ hx.2 (by rw [sub_self, norm_zero]; exact inv_pos.mpr d.qRate_pos)
  refine (hf.hum.q_at hx (fun q hq hn => hf.hum_at (h q hq hn))).turn
    (B := A) (by rw [hf.rot_hum]; exact ha.osc) le_rfl ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (stretch_lt.le.trans d.one_le_qRate) ha.nonneg

end ClearAux
end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes

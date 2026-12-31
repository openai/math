module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EchoLaw
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Proper
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Sampling lifted packets

The inverse angle coordinate handles the χ equation at the same
angular precision as the forward map (and even gives norm isometry).
For sampling, shrink jet radii dramatically: with a crude displacement
bill the sampled angle stays licit into the bare angular radius.

## Inverse angle
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
variable [Scale] [Params] [FarApart]

local notation "box(" r ")" => Set.ofPred (fun v => ‖v‖ ≤ (r))
local notation "r₀" => scalePowerNorm (-10)

namespace Dial
variable (d : Dial)

omit [FarApart] in
theorem reg_chi : RegularOn (Function.uncurry d.chi) shiftDom :=
  RegularOn.id.snd.add d.reg_shift

omit [FarApart] in
theorem chi_period (q α) : d.chi q (α + d.period) = d.chi q α + d.period := by
  rw [chi, chi, show (q, α + d.period) = (q, α) + (0, d.period) by simp,
    d.period_shift, add_right_comm _ d.period]

variable {q : 𝓡}

section

omit [FarApart]

private theorem dirDerivWithin_chi (hq : q ∈ qBand.dom) (α v) :
    dirDerivWithin univ (0, v) (Function.uncurry d.chi) (q, α) = v * d.jac q α := by
  rw [show ((0, v) : 𝓡 × 𝓡) = v • (0, 1) by simp, dirDerivWithin_smul_dir, smul_eq_mul]
  have h := d.reg_shift.regAt (shift_open.mem_nhds (shift_mem hq α))
  change _ * dirDerivWithin univ (0, 1) (fun x => x.2 + d.shift x) (q, α) = _
  rw [RegularAt.id.snd.cdr.dirDerivWithin_add h.cdr, dirDerivWithin_univ, fderiv_snd]
  rfl

private theorem hasDeriv (hq : q ∈ qBand.dom) (α) :
    HasDerivAt (d.chi q) (d.jac q α) α := by
  have h := d.reg_chi.diff.differentiableAt (shift_open.mem_nhds (shift_mem hq α))
  rw [← one_mul (d.jac ..), ← d.dirDerivWithin_chi hq]
  exact hasDerivAt_dirDerivWithin_right h

theorem norm_chi_sub {q} (hq : q ∈ qBand.dom) (α β) :
    ‖d.chi q α - d.chi q β‖ = ‖α - β‖ := by
  have h : Regular (d.chi q) := d.reg_chi.holdLeft hq
  obtain ⟨a, _, e⟩ := h.ni.onSet.mvt (a := β) (b := α)
    (f' := d.jac q) fun x _ => d.hasDeriv hq x
  rw [e, norm_mul, norm_jac _ hq, one_mul]

theorem nonsingular (hq : q ∈ qBand.dom) : Function.Bijective (d.chi q) ∧
    ∀ α, Function.Bijective (fderiv 𝓡 (d.chi q) α) :=
  invertible_of_coercive (d.reg_chi.holdLeft hq) zero_le_one fun _ _ => by
    rw [d.norm_chi_sub hq, one_mul]

theorem chi_alpha {q} (hq : q ∈ qBand.dom) (x) : d.chi q (d.alpha q x) = x :=
  Function.rightInverse_invFun (d.nonsingular hq).1.surjective x

theorem alpha_chi {q} (hq : q ∈ qBand.dom) (α) : d.alpha q (d.chi q α) = α :=
  Function.leftInverse_invFun (d.nonsingular hq).1.injective α

theorem alpha_period {q} (hq : q ∈ qBand.dom) (x) :
    d.alpha q (x + d.period) = d.alpha q x + d.period := by
  apply (d.nonsingular hq).1.injective
  rw [chi_alpha _ hq, chi_period, chi_alpha _ hq]

theorem norm_alpha_sub {q} (hq : q ∈ qBand.dom) (x y) :
    ‖d.alpha q x - d.alpha q y‖ = ‖x - y‖ := by
  rw [← d.norm_chi_sub hq, d.chi_alpha hq, d.chi_alpha hq]

theorem reg_alpha : RegularOn (Function.uncurry d.alpha) shiftDom := by
  have ni : NearlyInternalOn (Function.uncurry d.alpha) shiftDom :=
    d.reg_chi.ni.invFun_bounded (fun _ hq => (d.nonsingular hq).1) fun _ hq α => by
      rw [chi, add_sub_cancel_left]
      exact (d.jet_shift hq).norm
  refine d.reg_chi.implicit RegularOn.id.fst ni shift_open.uniqueDiffOn
    shift_open.uniqueDiffOn (RegularOn.id.snd.congr fun _ h => d.chi_alpha h.1 _) ?_
  intro p hp
  exact ⟨Eventually.of_forall fun _ => shift_mem hp.1 _, (d.nonsingular hp.1).2 _⟩

/-- Inverse-angle rule. The q radius can be larger than the
phase radius, since varying q affects only the small shift. -/
theorem map_alpha (hq : q ∈ qBand.dom) (x) {r s : ℝ} (hs : 0 < s)
    (hr' : 0 ≤ r) (hr : r ≤ 1) (h : stretch * r ≤ s)
    (hi : s ≤ max stretch (d.rate q (d.alpha q x))⁻¹) :
    PositiveOrderJetBound (box(r) ×ˢ box(s)) (Function.uncurry d.alpha) (q, x) box(s) := by
  let a := d.alpha q x
  let P : Set (𝓡 × 𝓡) := box(r) ×ˢ box(s)
  have hn := shift_open.mem_nhds (shift_mem hq x)
  have hz := (norm_zero (E := 𝓡)).trans_le hs.le
  have j (p) : PositiveOrderJetBound P id p P :=
    PositiveOrderJetBound.id ⟨norm_zero.trans_le hr', hz⟩ Subset.rfl
  refine PositiveOrderJetBound.implicit_vertical (F := Function.uncurry d.chi)
    (d.reg_alpha.regAt hn) (j _).fst ?_ ((j _).snd.congr ?_) hz
    (fun _ hy _ hz => um_sub hy hz) hz ?_
  · have w : PositiveOrderJetBound P d.shift (q, a) box(s) := by
      obtain ⟨c, hc⟩ := exists_norm_col_eq (div_pos stretch_pos hs)
      refine (((d.jet_shift hq).toOffset.shrink (r := c)
        (norm_ne_zero_iff.mp (by trop [hc, hs]))
        (fun _ hv => ⟨le_trans hv.1 hr, le_trans hv.2 hi⟩)
        ?_).mono (by trop [hc, hs])).toMap
      intro v hv
      obtain ⟨v₁, v₂⟩ : ‖v.1‖ ≤ r ∧ ‖v.2‖ ≤ s := hv
      change ‖c * v.1‖ ≤ _ ∧ ‖c * v.2‖ ≤ _
      exact ⟨by trop [hc, hs, h, v₁], le_max_of_le_left (by trop [hc, hs, v₂])⟩
    exact (j _).snd.add w fun _ u _ v => um_add u v
  · filter_upwards [hn] with p h
    exact d.chi_alpha h.1 _
  · intro v hv
    change ‖dirDerivWithin _ _ _ (q, a)‖ ≤ _ at hv
    rw [d.dirDerivWithin_chi hq, norm_mul, d.norm_jac hq, mul_one] at hv
    exact hv

end

private theorem small_alpha (hq : q ∈ qBand.dom) (x) :
    PositiveOrderJetBound (box(r₀) ×ˢ box(r₀)) (Function.uncurry d.alpha) (q, x) box(r₀) := by
  exact d.map_alpha hq x (by trop []) (by trop []) (by trop []) (by trop [])
    (le_max_of_le_left (by trop []))

end Dial

/-! ## Smaller caps -/

private abbrev down : Plain →L[𝓒] TrigonometricField mike :=
  TrigonometricField.restrict (fun _ h => h) mike_cap

private theorem audible_def (f : Plain) : audible f = Pack.single 0 (down f) := by
  rw [audible, sealImpl_eq, ContinuousLinearMap.comp_apply, Pack.singleL_apply]

private theorem down_apply (f : Plain) {x} (hx : x ∈ plain.dom) : down f x = f x :=
  TrigonometricField.restrict_apply _ _ _ (to_mike hx)

theorem audible_apply (f : Plain) {x} (hx : x ∈ plain.dom) :
    Packet.ev x (audible f) = Pack.embed (f x) := by
  rw [audible_def, Packet.ev_single, down_apply _ hx, Pack.embed_eq]

theorem audible_one : audible 1 = 1 := by
  erw [audible_def, down, TrigonometricField.restrict,
    TrigonometricField.pull_one, Pack.single_zero_one]

set_option backward.isDefEq.respectTransparency false in
theorem audible_mul (f g) : audible (f * g) = audible f * audible g := by
  rw [audible_def, audible_def, audible_def, Pack.single_mul_single, add_zero,
    down, TrigonometricField.restrict, TrigonometricField.pull_mul]

theorem norm_audible (f) : ‖audible f‖ = ‖f‖ := by
  rw [audible_def, Pack.norm_single]
  exact le_antisymm (TrigonometricField.norm_restrict_le ..)
    (TrigonometricField.norm_le (fun x hx => by
    nth_rw 1 [← down_apply f hx]
    exact TrigonometricField.norm_apply_le ..))

theorem pd_audible (v) (f) : Packet.pd v (audible f) = audible (TrigonometricField.pd v f) := by
  erw [audible_def, audible_def, Packet.pd_single, down, TrigonometricField.pd_restrict]

theorem dt_audible (f) : Packet.dt (audible f) = audible (TrigonometricField.dt f) := pd_audible ..

theorem dz_audible (f) : Packet.dz (audible f) = audible (TrigonometricField.dz f) := pd_audible ..

theorem dqS_audible (f) : dqS (audible f) = audible (dqP f) := pd_audible ..

section
variable [MovingLoop]

theorem strideS_audible (f) : strideS (audible f) = audible (stride f) := by
  rw [strideS_eq, stride_apply, dz_audible, audible_mul]

end

namespace Dial
variable (d : Dial) {h : Plain}

theorem chi_angle (h) {x} (hx : x ∈ plain.dom) :
    d.chi x.2 (d.angle h x) = d.phase h x := d.chi_alpha hx.2 _

theorem angle_period (hp : Function.Periodic h Frame.ez) {x} (hx : x ∈ plain.dom) :
    d.angle h (x + Frame.ez) = d.angle h x + d.period := by
  have he : (x + Frame.ez).2 = x.2 := add_zero _
  have he' : Frame.z (x + Frame.ez) = Frame.z x + 1 := rfl
  rw [angle, he, phase, hp x, he', mul_add, mul_one, add_right_comm _ d.period, d.alpha_period hx.2]
  rfl

theorem reg_phase (h : Plain) : RegularOn (d.phase h) plain.dom :=
  ((RegularOn.const d.period).mul (RegularOn.id.clm Frame.z)).add h.reg.cre

theorem reg_angle (h : Plain) : RegularOn (d.angle h) plain.dom :=
  d.reg_alpha.comp (RegularOn.id.snd.prod (d.reg_phase h)) fun _ hx => ⟨hx.2, trivial⟩

private theorem cap₀ : box(scalePowerNorm (-10)) ⊆ plain.cap := by
  intro v hv
  change ‖v‖ ≤ _ at hv
  simp only [Prod.norm_def, max_le_iff] at hv
  have he : scalePowerNorm (-10) ≤ yBand.radius :=
    Real.exp_le_exp.mpr (by norm_num [Ex.N])
  exact ⟨⟨hv.1.1, hv.1.2.trans he⟩, hv.2.trans he⟩

theorem sample_maps (hh : ‖h‖ ≤ scalePowerNorm 3) :
    mike.Maps drum (fun x => (x, d.angle h x)) := by
  refine .of_cjetMap (fun _ hx => echo_mem (to_plain hx) _)
    (RegularOn.id.prod (d.reg_angle h)) (fun x hx =>
      (PositiveOrderJetBound.id plain.zero_mem_cap mike_cap).prod ?_)
  have mc : mike.cap ⊆ box(scalePowerNorm (-100)) := by
    intro v hv
    change ‖v‖ ≤ _
    simp only [Prod.norm_def, max_le_iff]
    exact hv
  have hz : (0 : 𝓡) ∈ box(r₀) := norm_zero.trans_le (Real.exp_pos _).le
  have hrad : scalePowerNorm (-100) ≤ r₀ := by trop []
  have q : PositiveOrderJetBound mike.cap Prod.snd x box(r₀) :=
    positiveOrderJetBound_snd hz fun _ hv => le_trans hv.2 hrad
  refine (d.small_alpha (to_plain hx).2 (d.phase h x)).comp
    (f := fun y => (y.2, d.phase h y)) (x := x) (q.prod ?_) (fun _ ha _ hb => um_add ha hb)
  have j := ((h.jet (to_plain hx)).cre.mono hh).map.mono_set cap₀
  have j' : PositiveOrderJetBound mike.cap (fun y => cre (h y)) x box(r₀) :=
    (j.narrow (by trop []) (by trop []) (by trop [])).mono_set mc
  refine (PositiveOrderJetBound.of_clm (d.period • Frame.z) hz ?_).add j' (fun _ a _ b => um_add a b)
  intro v hv
  change ‖d.period * v.1.1.2‖ ≤ _
  rw [norm_mul, d.norm_period, one_mul]
  exact le_trans hv.1.1.2 hrad

theorem sample_apply_label (hh : ‖h‖ ≤ scalePowerNorm 3) (f) (i) :
    d.sample h f i = TrigonometricField.pull (d.sample_maps hh) (f i) := by
  rw [sample, sealImpl_eq, dite_eq_left (d.sample_maps hh), Pack.map_apply]

theorem sample_apply (hh : ‖h‖ ≤ scalePowerNorm 3) (f) {x} (hx : x ∈ plain.dom) :
    Packet.ev x (d.sample h f) = Packet.ev (x, d.angle h x) f := by
  apply Pack.ext
  intro i
  rw [Packet.ev_apply, sample_apply_label _ hh,
    TrigonometricField.pull_apply _ _ (to_mike hx), Packet.ev_apply]

theorem norm_sample (hh : ‖h‖ ≤ scalePowerNorm 3) (f) : ‖d.sample h f‖ ≤ ‖f‖ := by
  apply Pack.norm_le
  intro i
  rw [sample_apply_label _ hh]
  exact (TrigonometricField.norm_pull_le ..).trans (Pack.norm_apply_le ..)

theorem sample_one (hh : ‖h‖ ≤ scalePowerNorm 3) : d.sample h 1 = 1 := by
  apply Packet.ext_ev
  intro x hx
  have hx' : x ∈ plain.dom := to_plain hx
  rw [sample_apply _ hh _ hx', map_one, map_one]

theorem sample_mul (hh : ‖h‖ ≤ scalePowerNorm 3) (f g) :
    d.sample h (f * g) = d.sample h f * d.sample h g := by
  apply Packet.ext_ev
  intro x hx
  have hx' : x ∈ plain.dom := to_plain hx
  rw [sample_apply _ hh _ hx', map_mul, map_mul, sample_apply _ hh _ hx', sample_apply _ hh _ hx']

theorem sample_star (hh : ‖h‖ ≤ scalePowerNorm 3) (f) :
    d.sample h (star f) = star (d.sample h f) := by
  apply Packet.ext_ev
  intro x hx
  have hx' : x ∈ plain.dom := to_plain hx
  rw [sample_apply _ hh _ hx', Packet.ev_star, Packet.ev_star, sample_apply _ hh _ hx']

theorem sample_call (hh : ‖h‖ ≤ scalePowerNorm 3) (f) :
    d.sample h (call f) = audible f := by
  apply Packet.ext_ev
  intro x hx
  have hx' : x ∈ plain.dom := to_plain hx
  rw [sample_apply _ hh _ hx', audible_apply _ hx', call_apply _ (echo_mem hx' _)]

variable {x : PlainPt}

/-! ## Differentiating the sampled packet -/

private theorem pull_dirDerivWithin (hh : ‖h‖ ≤ scalePowerNorm 3)
    (g : TrigonometricField drum) (hx : x ∈ plain.dom)
    (v : PlainPt) :
    TrigonometricField.pd v (TrigonometricField.pull (d.sample_maps hh) g) x =
      TrigonometricField.pd (v, 0) g (x, d.angle h x) +
      cOfReal (dirDerivWithin univ v (d.angle h) x) *
        TrigonometricField.pd alphaDir g (x, d.angle h x) := by
  have ka := (d.reg_angle h).regAt (plain.isOpen.mem_nhds hx)
  rw [TrigonometricField.pd_pull_apply _ _ _ (to_mike hx),
    RegularAt.id.cdr.dirDerivWithin_prod ka.cdr,
    dirDerivWithin_id_univ]
  generalize dirDerivWithin univ v (d.angle h) x = c
  rw [show (v, c) = ((v, 0) : EchoPt) + c • alphaDir by simp [alphaDir],
    TrigonometricField.pd_add_dir, TrigonometricField.pd_smul_dir,
      TrigonometricField.add_apply, TrigonometricField.smul_apply, Algebra.smul_def]

private theorem angle_dirDerivWithin (hh : ‖h‖ ≤ scalePowerNorm 3)
    (hr : star h = h) (hx : x ∈ plain.dom)
    (v : PlainPt) :
    cOfReal (dirDerivWithin univ v (d.angle h) x) * d.fac (x, d.angle h x) =
      (cOfReal (d.period * Frame.z v) + TrigonometricField.pd v h x) -
      TrigonometricField.pd (v, 0) d.offset (x, d.angle h x) := by
  let g := TrigonometricField.pull (d.sample_maps hh) d.offset
  let L : PlainPt →L[𝓡] 𝓡 := d.period • Frame.z
  have he : (fun y => (d.angle h y : 𝓒) + g y) =ᶠ[𝓝 x]
      fun y => (L y : 𝓒) + h y := by
    filter_upwards [plain.isOpen.mem_nhds hx] with y hy
    unfold g
    rw [TrigonometricField.pull_apply _ _ (to_mike hy), d.offset_apply (echo_mem hy _), ← map_add]
    change (d.chi y.2 (d.angle h y) : 𝓒) = _
    rw [chi_angle _ _ hy, phase, map_add, TrigonometricField.ofReal_cre_apply hr]
    rfl
  have ka := (d.reg_angle h).regAt (plain.isOpen.mem_nhds hx)
  have kg := g.reg.regAt (mike.isOpen.mem_nhds (to_mike hx))
  have kl : RegularAt (fun y => L y) x := RegularAt.id.clm _
  have kh := h.reg.regAt (plain.isOpen.mem_nhds hx)
  have e := dirDerivWithin_congr_near he v
  rw [ka.ofReal.cdr.dirDerivWithin_add kg.cdr,
    kl.ofReal.cdr.dirDerivWithin_add kh.cdr, ka.cdr.dirDerivWithin_ofReal,
    kl.cdr.dirDerivWithin_ofReal, ← TrigonometricField.pd_apply _ _
      (to_mike hx), ← TrigonometricField.pd_apply _ _ hx,
    d.pull_dirDerivWithin hh _ hx, dirDerivWithin_univ (f := ⇑L), L.fderiv] at e
  rw [d.fac_eq, TrigonometricField.add_apply, TrigonometricField.one_apply]
  rw [eq_sub_iff_add_eq, mul_add, mul_one, add_assoc, add_comm (_ * _)]
  exact e

private theorem sample_pd (hh : ‖h‖ ≤ scalePowerNorm 3) (hr : star h = h) (v : PlainPt) (f) :
    Packet.pd v (d.sample h f) = d.sample h (
      Packet.pd (v, 0) f - Pack.single 0 (TrigonometricField.pd (v, 0) d.offset) * d.rot f +
      call ((d.period * Frame.z v) • 1 + TrigonometricField.pd v h) * d.rot f) := by
  refine Pack.ext (fun i => TrigonometricField.ext (fun x hx => ?_))
  have hx' : x ∈ plain.dom := to_plain hx
  rw [Packet.pd_apply, d.sample_apply_label hh,
    d.sample_apply_label hh, d.pull_dirDerivWithin hh _ hx',
    TrigonometricField.pull_apply _ _ hx, ← d.fac_rot,
      TrigonometricField.mul_apply, ← mul_assoc, d.angle_dirDerivWithin hh hr hx',
    call_def, Pack.add_apply, Pack.sub_apply, Pack.single_mul_apply, Pack.single_mul_apply,
    sub_zero, TrigonometricField.add_apply, TrigonometricField.sub_apply,
      TrigonometricField.mul_apply, TrigonometricField.mul_apply, Packet.pd_apply,
    TrigonometricField.fst_apply _ (echo_mem hx' _), TrigonometricField.add_apply,
      TrigonometricField.smul_apply, TrigonometricField.one_apply,
    Algebra.smul_def, mul_one, ← cOfReal_apply]
  rw [sub_mul, ← add_sub_assoc, add_sub_right_comm]

theorem dt_sample (hh : ‖h‖ ≤ scalePowerNorm 3) (hr : star h = h) (f) :
    Packet.dt (d.sample h f) = d.sample h
      (Packet.dt f + call (TrigonometricField.dt h) * d.rot f) := by
  rw [Packet.dt, d.sample_pd hh hr, Frame.z_et, mul_zero, zero_smul, zero_add,
    d.pd_hor_offset rfl rfl, Pack.single_zero, zero_mul, sub_zero]
  rfl

theorem dz_sample (hh : ‖h‖ ≤ scalePowerNorm 3) (hr : star h = h) (f) :
    Packet.dz (d.sample h f) =
      d.sample h (Packet.dz f + call
        (d.period • (1 : Plain) + TrigonometricField.dz h) * d.rot f) := by
  rw [Packet.dz, d.sample_pd hh hr, Frame.z_ez, mul_one,
    d.pd_hor_offset rfl rfl, Pack.single_zero, zero_mul, sub_zero]
  rfl

theorem dqS_sample (hh : ‖h‖ ≤ scalePowerNorm 3) (hr : star h = h) (f) :
    dqS (d.sample h f) = d.sample h (d.turn f + call (dqP h) * d.rot f) := by
  rw [dqS, d.sample_pd hh hr, show Frame.z ((0, 1) : PlainPt) = 0 from rfl, mul_zero,
    zero_smul, zero_add, turn_eq]
  rfl

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem strideS_sample (hh : ‖h‖ ≤ scalePowerNorm 3) (hr : star h = h) (f) :
    strideS (d.sample h f) =
      d.sample h (strideE f + call (d.period • (invG : Plain) + stride h) * d.rot f) := by
  rw [strideS_eq, ← d.sample_call hh, d.dz_sample hh hr, ← d.sample_mul hh, strideE_eq, mul_add,
    ← mul_assoc, ← call_mul, mul_add, mul_smul_comm, mul_one, stride_apply]

end Dial

section
variable [MovingLoop]
variable {d : Dial} {h : Plain} {f : Echo} {slow : Bool}

theorem ClearAux.period_sample (hf : ClearAux slow d f) (hh : ‖h‖ ≤ scalePowerNorm 3)
    (hp : Function.Periodic h Frame.ez) (i) :
    Function.Periodic (d.sample h f i) Frame.ez := by
  rw [d.sample_apply_label hh]
  refine periodic_of_mem ez_mem_iff (fun x hx => ?_)
  rw [TrigonometricField.pull_apply _ _ ((ez_mem_iff _).mpr hx), TrigonometricField.pull_apply _ _ hx,
    d.angle_period hp (to_plain hx)]
  rw [show (x + Frame.ez, d.angle h x + d.period) =
    ((x, d.angle h x) + (Frame.ez : EchoPt)) + (0, d.period) by simp [Frame.ez]]
  exact ((hf.tone i).cyclic _).trans ((hf.tone i).period _)

theorem ClearAux.da_sample (hf : ClearAux slow d f) (hh : ‖h‖ ≤ scalePowerNorm 3) :
    Packet.da (d.sample h f) = 0 := by
  refine Pack.ext (fun i => TrigonometricField.ext (fun x hx => ?_))
  rw [Packet.da_apply, d.sample_apply_label hh, TrigonometricField.smul_apply,
    TrigonometricField.pull_apply _ _ hx, Pack.zero_apply, TrigonometricField.zero_apply]
  by_cases he : f i (x, d.angle h x) = 0
  · rw [he, smul_zero]
  have hm := d.axis ((hf.tone i).license (echo_mem (to_plain hx) _) he)
  simp [Label.im, hm]

end

namespace Dial
variable (d : Dial)

/-! ## Dependence on analytic discs -/

private theorem rig (g : TrigonometricField drum) {x} (hx : x ∈ plain.dom) (c) :
    RigOn (fun t => g (x, d.alpha x.2 t)) (Metric.ball c r₀) := by
  refine rigOn_ball_of_cjet (A := ‖g‖) (Real.exp_pos _) ?_ (fun y _ => ?_)
  · refine g.reg.comp ((RegularOn.const _).prod ?_) (fun _ _ => echo_mem hx _)
    exact d.reg_alpha.comp ((RegularOn.const _).prod RegularOn.id) (fun _ _ => ⟨hx.2, trivial⟩)
  have hz : (0 : 𝓡) ∈ box(r₀) := norm_zero.trans_le (Real.exp_pos _).le
  refine (g.jet (echo_mem hx _)).comp (f := fun t => (x, d.alpha x.2 t)) (x := y)
    ((PositiveOrderJetBound.const _ plain.zero_mem_cap).prod ?_)
  exact (d.small_alpha hx.2 y).comp
    ((PositiveOrderJetBound.const _ hz).prod (.id hz Subset.rfl))
    (fun _ a _ b => um_add a b)

/-- Analytic dependence along a disc varying both displacement and packet.

The displacement variation must already be controlled by the tiny scale
`r₀`; then it actually stays strictly inside that analytic radius.
Apply angular Taylor control first with a *fixed* packet ingredient
to get analyticity of point evaluation along the varying phase,
then combine with the varying input. -/
theorem disc_sample {h : 𝓡 → Plain} {f : 𝓡 → Echo} (dh : Disc h) (df : Disc f)
    (bh : ∀ z, ‖z‖ < 1 → ‖h z‖ ≤ scalePowerNorm 3)
    (ch : ∀ z, ‖z‖ < 1 → ‖h z - h 0‖ ≤ scalePowerNorm (-10)) :
    Disc (fun z => d.sample (h z) (f z)) := by
  refine Pack.disc_iff.mpr fun i => TrigonometricField.disc_iff.mpr fun x hx => ?_
  have hx' := to_plain hx
  have dp : Disc (fun z => d.phase (h z) x) :=
    (Disc.const _).add ((TrigonometricField.disc_iff.mp dh x hx').map cre)
  have bd := (dh.sub (Disc.const (h 0))).bdisc ch
  have mb : ∀ z, ‖z‖ < 1 → d.phase (h z) x ∈ Metric.ball (d.phase (h 0) x) r₀ := by
    intro z hz
    have e : ‖h z - h 0‖ ≤ ‖z‖ * r₀ := by
      simpa only [sub_self, sub_zero] using bd.norm_sub_le hz (y := 0) (by simp)
    rw [Metric.mem_ball, dist_eq_norm, phase, phase, add_sub_add_left_eq_sub, ← map_sub,
      ← TrigonometricField.sub_apply]
    exact ((norm_cre_le _).trans ((TrigonometricField.norm_apply_le ..).trans e)).trans_lt
      (mul_lt_of_lt_one_left (Real.exp_pos _) hz)
  have L : Disc
    (fun z => ((TrigonometricField.evL (b := drum) (x, d.angle (h z) x)).restrictScalars 𝓡)) :=
    Disc.clm_of_apply fun g => d.rig g hx' _ dp mb
  refine (L.clm_apply (Pack.disc_iff.mp df i)).congr fun z hz => ?_
  rw [sample_apply_label _ (bh z hz), TrigonometricField.pull_apply _ _ hx]
  rfl

end Dial

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes

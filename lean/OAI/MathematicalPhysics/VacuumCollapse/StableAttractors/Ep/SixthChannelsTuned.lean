module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTunedDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketHumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsPanelBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReadAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsUncut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal

-- internal

/-!
# Establish the tuned FIR estimates
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Set Filter Topology Cyl

-- begin internal

/-! ## Exact identities -/

open scoped Accelerate FastAdditive

namespace Center

variable [Epoch]

section
variable [Cur]

local notation "S" => (station.law Side.inner)
local notation "s₀" => (station.par Side.inner)
local notation "c⋆" => (scaleCoeff gStar)

abbrev pickup : Channel IdS (Aux ℝ) := scaleCh.onAct Settings.scaleAct

-- Per-realization assumptions

structure Fit (d : ℝ) : Prop where
  over : station.L = Δ
  periodic : (s₀).Periodic Δ
  no_scale : (s₀).scale = []
  cap : (s₀).cap = []
  f : (s₀).f = 0
  ell : (s₀).ell = fun x => -x 0
  reg : (s₀).RegBase ⊤ (tube 1)
  block : (s₀).Seamed ⊤ readWindow d 0 Δ
  sensor : tsupport ampSensor ⊆ readWindow
  star : shift Δ gStar = gStar

namespace Fit

variable {d : ℝ} (h : Fit d)
include h

theorem gauge_eq : gaugeMap = (S).ia := by rw [Background.law, h.over]; rfl

theorem ic_eq : law.ic = (S).ic := by rw [Background.law, h.over]; rfl

theorem gauge_z (g x) : Raw.z (gaugeMap g x) = 0 := by
  change Raw.z (((s₀).repeated 0 Δ).ia g x) = _
  rw [h.block.channels.rep_ia h.no_scale]; rfl

theorem cap_zero : law.cap = 0 := cap_empty (s := settings) h.cap _ _

theorem per : settings.Periodic Δ := by
  refine ⟨h.periodic.Lambda, ?_, h.periodic.conn, h.periodic.T, h.periodic.b, h.periodic.f⟩
  obtain ⟨a, ha⟩ := h.periodic.ell
  refine ⟨a + c⋆ 0, fun x => ?_⟩
  have bias := scaleBias_shift (c⋆ 0) 1 (x 0)
  simp only [mark, Int.cast_one, one_mul, mul_one] at bias
  unfold shift at ha ⊢
  simp only [settings, ha, tick_time, bias]
  abel

omit h in
theorem bias_reg (x : X 4) : CAt ⊤ (fun y => scaleBias (c⋆ 0) (y 0)) x :=
  ((scaleBias_smooth _).comp (show ContDiff ℝ _ (fun y : X 4 => y 0) by fun_prop)).contDiffAt

theorem regBase : settings.RegBase ⊤ (tube 1) := by
  refine ⟨fun x hx => (h.reg.ell x hx).add ?_, h.reg.conn, h.reg.T, h.reg.b, h.reg.f⟩
  rw [top_add]
  exact bias_reg x

theorem seam [ScaleOK] : settings.Seamed ⊤ readWindow (min d 0.5) 0 Δ := by
  have k := h.block.channels
  refine ⟨Δ_pos, h.block.window, ⟨fun c hc => (k.gauge c hc).shorten (min_le_left ..),
    fun c hc => (k.constraint c hc).shorten (min_le_left ..),
    fun c hc => (k.cap c hc).shorten (min_le_left ..), ?_⟩, ?_⟩
  · simp only [settings, List.mem_singleton, forall_eq]
    exact scaleCh_good h.sensor (min_le_right ..)
  · simp only [Settings.ScaleEnds, settings, List.mem_singleton, forall_eq]
    exact ⟨0.4, by norm_num, fun _ _ => scaleCh_act_left (by linarith [one_le_Δ]),
      -1, fun _ _ => scaleCh_act_right (by linarith)⟩

theorem const_coeff : c⋆ = fun _ => c⋆ 0 := by
  funext i
  simp [scaleCoeff, mark, shift_periods h.star, shift_zero]

/-- Base auxiliary fields changed by precisely the negative scale response at gStar. -/
theorem base : law.base.a = (S).base.a - scaleAux c⋆ := by
  funext x
  have ha : CAt 1 (s₀).ell x := by rw [h.ell]; unfold CAt; fun_prop
  have he : grad4 settings.ell x = grad4 (s₀).ell x + X.cons (- scaleZ c⋆ (x 0)) 0 :=
    (grad4_add ha ((bias_reg x).lower le_top)).trans (by rw [scaleBias_grad, ← h.const_coeff])
  change Raw.aux (grad4 settings.ell x) _ _ _ = Raw.aux (grad4 (s₀).ell x) _ _ _ -
    Raw.aux (X.cons (scaleZ c⋆ (x 0)) 0) 0 0 0
  rw [he]
  funext i
  cases i with
  | z j =>
    change _ + X.cons (-_) 0 j = grad4 (s₀).ell x j - X.cons _ 0 j
    refine Fin.cases ?_ (fun k => ?_) j
    all_goals simp [sub_eq_add_neg]
  | _ => exact (sub_zero _).symm

theorem list : settings.auxCh = (s₀).auxCh ++ [pickup] := by
  rw [Settings.auxCh_def, Settings.auxCh_def, h.no_scale]
  simp only [List.map_nil, List.append_nil]; rfl

omit h in
theorem pickup_act (x : X 4) :
    pickup.act x = Raw.aux (X.cons (deriv scaleNegStep (x 0)) 0) 0 0 0 :=
  congrArg (Raw.aux · 0 0 0) (scaleNegStep_grad x)

/-- The new channel sends exactly the scale response. -/
theorem ia (g) : law.ia g = varA g (scaleCoeff g) := by
  funext x
  let i := ⌊x 0 / Δ⌋
  have e : shiftBlock 0 Δ x = mark i := by rw [shiftBlock, sub_zero]; rfl
  simp only [law, Settings.repeated, h.list, varA, gaugeMap, Pi.add_apply, responseRep, e,
    response_append, response_cons, response_nil, add_zero, shift]
  rw [Pi.smul_apply, pickup_act, tick_time, ← sub_eq_add_neg]
  congr 1
  change (scaleCoeff g i) • Raw.aux (X.cons _ 0) 0 0 0 =
    Raw.aux (X.cons (scaleCoeff g i * deriv scaleNegStep (x 0 - mark i)) 0) 0 0 0
  funext j
  cases j with
  | z k => exact Fin.cases (by rfl) (fun _ => mul_zero _) k
  | _ => exact mul_zero _

theorem freeze_a (g) : (law.freeze g).a =
    (S).base.a + gaugeMap g + scaleAux (scaleCoeff g - c⋆) := by
  have e := scaleAux_add (scaleCoeff g - c⋆) c⋆
  rw [sub_add_cancel] at e
  simp only [Law.freeze, Law.pre, h.base, h.ia, varA, e]
  abel

theorem freeze_lam (g) : (law.freeze g).lam = 0 := h.per.rep_lam _

theorem freeze_f (g) : (law.freeze g).f = - law.ic (law.C g) := by
  have f : law.base.f = 0 := h.f
  simp [Law.freeze, Law.pre, h.cap_zero, f]

theorem freeze (g) : law.freeze g = (lawPlus (S) (scaleCoeff g - c⋆)).freeze g := by
  suffices hp : law.pre g = (lawPlus (S) (scaleCoeff g - c⋆)).pre g by
    unfold Law.freeze Law.C
    rw [hp, h.ic_eq]; rfl
  have plam : ((S).pre g).lam = 0 := by rw [Background.law, h.over]; exact h.periodic.rep_lam g
  refine (Frozen.mk.injEq ..).mpr ⟨?_, (h.freeze_lam g).trans plam.symm, ?_⟩
  · exact (h.freeze_a g).trans (by rw [h.gauge_eq, add_right_comm]; rfl)
  · rw [Background.law, h.over]; rfl

theorem star_eq : frozenStar = (S).freeze gStar := by
  simp [frozenStar, h.freeze, lawPlus, scaleAux_zero]

theorem freeze_z (g x) : Raw.z ((law.freeze g).a x) =
    X.cons (-1 + scaleZ (scaleCoeff g - c⋆) (x 0)) 0 := by
  have hz : grad4 (s₀).ell x = X.cons (-1) 0 := by
    rw [h.ell]
    exact scaleTime_grad (hasDerivAt_id' _).neg
  rw [h.freeze_a]
  change grad4 (s₀).ell x + Raw.z (gaugeMap g x) +
    X.cons (scaleZ (scaleCoeff g - c⋆) (x 0)) 0 = _
  rw [hz, h.gauge_z, add_zero]
  funext i; exact Fin.cases (by rfl) (fun _ => add_zero _) i

theorem z (x) : Raw.z (frozenStar.a x) = -dtCov := by
  rw [frozenStar, h.freeze_z, sub_self, scaleZ_zero, Pi.zero_apply, add_zero]
  funext i
  exact Fin.cases (by rfl) (fun _ => (neg_zero).symm) i

/-! ### Variations for both tuned and station laws -/

structure Variation (L : Law) (v : TenF) (M : ℤ → ℝ) : Prop where
  C : L.linC gStar v = varC v M
  ds : L.varFreeze gStar v = varFreeze v M
  F : L.linF gStar v = varF v M

omit h in
theorem variation (L : Law) (v : TenF) (M : ℤ → ℝ)
    (ha : L.ia v = varA v M) (hi : L.ic = law.ic)
    (hc : L.cap = 0) (hl : L.ilog = 0) (hs : frozenStar = L.freeze gStar) :
    Variation L v M := by
  have hv : L.varPre gStar v = ⟨varA v M, 0, 0⟩ := by
    simp [Law.varPre, ha, hc, hl]; rfl
  have C : L.linC gStar v = varC v M := by
    rw [Law.linC, hv, varC, hs]
    rfl
  have ds : L.varFreeze gStar v = varFreeze v M := by
    simp [Law.varFreeze, hv, varFreeze, C, hc, hi]
  exact ⟨C, ds, by rw [Law.linF, varF, ds, hs]⟩

theorem tuned (v) : Variation law v (scaleCoeff v) :=
  variation _ _ _ (h.ia v) rfl h.cap_zero rfl rfl

theorem station_var (v) : Variation (S) v 0 :=
  variation _ _ _ (by rw [varA, h.gauge_eq, scaleAux_zero, add_zero])
    h.ic_eq.symm (cap_empty h.cap _ _) rfl h.star_eq

end Fit
end

/-- Exact identities under the per-realization assembly assumptions. -/
theorem sound [ScaleOK] {d : ℝ} (h : Ev (Fit d)) (pos : 0 < min d 0.5)
    (win : repeatSet Δ readWindow ⊆ readPatch) (st : StationFIR) :
    Ev TunedAt := by
  evt [h, st.off] with a off
  have m := Match.of_eq (D := univ) a.star
  have link := (a.per.rep_link 0 Δ_pos).freeze m
  have areg := a.seam.a_reg a.regBase
  have freg (v) : ContDiff ℝ (↑(⊤ : ℕ∞)) (law.freeze v).f := by
    rw [a.freeze_f]
    exact (a.seam.constraint.cd _).neg
  refine
    { periodic := a.per
      reg := a.regBase
      seamed := ⟨_, pos, a.seam⟩
      f := a.f
      cap := a.cap
      cap_zero := a.cap_zero
      ic := a.ic_eq
      gaugeMap_eq := a.gauge_eq
      gaugeMap_z := a.gauge_z
      gaugeMap_off := ?_
      ic_off := ?_
      base_a := a.base
      base_lam := Settings.lam_zero a.per.Lambda
      base_f := a.f
      ia := a.ia
      freeze_a := a.freeze_a
      freeze_lam := a.freeze_lam
      freeze_f := a.freeze_f
      freeze_z := a.freeze_z
      freeze := a.freeze
      freeze_congr := a.seam.freeze_congr_global win
      frozen := a.star_eq
      z := a.z
      periodic_a := congrFun link.a.shift_eq
      periodic_f := congrFun link.f.shift_eq
      periodic_data := congrFun link.data.shift_eq
      periodic_jet := congrFun (link.input m).shift_eq
      a_reg := areg
      f_reg := freg
      data_reg := ?_
      linC := fun v => (a.tuned v).C
      var_freeze := fun v => (a.tuned v).ds
      linF := fun v => (a.tuned v).F
      station_linF := fun v => (a.station_var v).F
      station_cF := ?_
      var_a_reg := fun v M => (a.block.aux.cd v).add (scaleAux_smooth M)
      var_f_reg := fun _ _ => (a.seam.constraint.cd _).neg }
  · intro v
    rw [a.gauge_eq]
    exact closure_minimal (fun x hx => by_contra fun k => hx ((off x k).1 v)) st.patch
  · intro v
    rw [a.ic_eq]
    exact closure_minimal (fun x hx => by_contra fun k => hx ((off x k).2 v)) st.patch
  · intro v x hx
    refine Frozen.data_cAt ((areg v x hx).lower le_top) ?_ (freg v).contDiffAt
    rw [a.freeze_lam]; exact contDiffAt_const
  · intro v; funext x
    rw [Law.cF, Law.cF, a.ic_eq, ← a.star_eq]; rfl

/-! ## Gentleness of the augmented channel list -/

open Gauge MeasureTheory

theorem pickup_sym (x : ℋ (X 4)) : K.g.Sym ⊤ pickup.act x 1 1 := by
  let M : ℤ → ℝ := fun i => if i = 0 then 1 else 0
  refine (scaleAux_sym (M := M) (fun i _ => Dom.of_le (Ev.all ?_))).congr (Ev.all ?_)
  · intro; dsimp [M]; split <;> simp
  · intro
    refine .of_eq (funext fun y => ?_)
    rw [Fit.pickup_act, scaleAux]
    congr 2
    generalize y 0 = t
    dsimp [scaleZ, M]
    split
    · rename_i eq
      simp [eq]
    · rename_i ne
      rw [zero_mul]
      by_contra b
      have hs := scaleNegStep_act (subset_tsupport _ b)
      apply ne
      rw [Int.floor_eq_zero_iff]
      constructor
      · exact div_nonneg (by linarith [hs.1, one_le_Δ]) Δ_pos.le
      · rw [div_lt_one Δ_pos]
        linarith [hs.2]

omit [Epoch] in
theorem fee : K.g.Dom (-scaleFee) 1 := by
  refine Dom.of_le (Ev.all ?_)
  intro
  rw [abs_one, norm_neg, scaleFee, Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (by norm_num)

theorem pickup_mass : K.g.Dom pickup.mass 1 :=
  (fee.norm.const_mul ((∫ x, ‖ampSensor x‖) * Fintype.card IdS)).congr (Ev.all (by
    intro
    change _ = (∫ x, ‖(-scaleFee) • ampSensor x‖) * _
    simp only [norm_smul, integral_const_mul]; ring))

theorem gentle [ScaleOK] {d : ℝ} (h : Ev (Fit d))
    (hf : ∃ s₀ : Settings, Ev (station.par .inner = s₀)) :
    Gentle K settings.auxCh := by
  obtain ⟨_, hf⟩ := hf
  have st : Gentle K (station.par .inner).auxCh :=
    Gentle.of_fixed ⟨_, hf.mono fun e => congrArg Settings.auxCh e⟩
      (h.mono fun h => h.block.aux.toChannelsOn)
      (h.mono fun h => h.block.channels.compact_aux h.no_scale)
  have mem {c : ℋ (Channel IdS (Aux ℝ))} (m : Ev (c ∈ settings.auxCh)) :
      Ev (c ∈ (station.par .inner).auxCh) ∨ Ev (pickup = c) := by
    apply Ev.or_iff.mp
    evt [m, h] with z g
    rw [g.list] at z
    simpa only [List.mem_append, List.mem_singleton, eq_comm] using z
  refine ⟨⟨?_, fun m => ?_, fun m x => ?_, fun m x => ?_⟩, fun m => ?_⟩
  · refine (st.length.add (Dom.const 1)).congr ?_
    evt [h] with g
    simp [g.list]
  · exact (mem m).elim st.mass (fun e => pickup_mass.congr (e.mono fun e => by rw [e]))
  · refine (mem m).elim (fun z => st.sensor z x) (fun e => ?_)
    have z : K.g.Sym ⊤ pickup.sensor x 1 1 := by
      change K.g.Sym ⊤ (fun y => (-scaleFee) • ampSensor y) x 1 1
      simpa only [mul_one] using! (Sym.const fee).smul
        (K.g.sym_of_compactSupport ScaleOK.compact ScaleOK.smooth x)
    exact z.congr (e.mono fun e => by rw [e])
  · exact (mem m).elim (fun z => st.act z x) (fun e =>
      (pickup_sym x).congr (e.mono fun e => by rw [e]))
  · refine (mem m).elim st.tight (fun e => ?_)
    evt [compact_tight K ScaleOK.compact, e] with b eq
    rw [← eq]
    exact fun y hy => b y (scaleCh_sensor hy)

end Center

-- end internal

/-- After filling and tuning, the effective settings at the nominal metric
and all sensor components of the law. -/
public theorem tunedFIR : Usually TunedFIR := /-impl-/ by
  filter_upwards [stationFIR, station_good, station_period, station_settings,
      uncutFIR, Fill.nominal, flatStation_safePatch, scaleOK] with _ st g p setting u n hp ok
  obtain ⟨d, hd, block⟩ := st.seamed
  have h : Ev (Center.Fit d) := by
    evt [g, p, block, n.actual.periodic] with a b c e
    have i := a.bg.setup.inner
    refine ⟨b, b ▸ i.periodic, i.scale, i.cap, i.f, a.bg.setup.ell _, a.smooth _, c, ?_,
      funext e.time⟩
    intro x hx
    have hw := ScaleOK.interval _ hx
    exact ⟨hp.sensor hx, hw.1, by linarith only [hw.2]⟩
  have win : repeatSet Δ readWindow ⊆ readPatch :=
    window_repeats (fun _ hy => interior_subset hy.1) st.patch_periodic
  have pos : 0 < min d 0.5 := lt_min hd (by norm_num)
  have now := Center.sound h pos win st
  have ge := Center.gentle h ⟨_, setting.mono fun e => congrFun e _⟩
  have rr := h.mono (fun a => a.seam.aux)
  -- Centering and patch locality: completely unchanged effective data.
  have eq : Ev (frozenStar = (station.law .inner).freeze (gUNiceOn tuned)) := by
    evt [now, st.freeze_congr, n.patch_exact] with a b c
    exact a.frozen.trans (b _ _ c)
  have ha (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) : ordinary.Sym ⊤ frozenStar.a x 1 1 :=
    (u.a x hx).congr (eq.mono fun e => by rw [e])
  have hf : (View.all K (X 4)).Null frozenStar.f :=
    fun j b x hx => (u.f j b x hx).congr (eq.mono fun e => .of_eq (congrArg Frozen.f e))
  refine
    { now := now
      station := st
      gauge := st.ia.congr (now.mono fun a => a.gaugeMap_eq.symm)
      ic := st.ic.congr (now.mono fun a => a.ic.symm)
      ia := ge.reader rr (Ev.const_iff.mpr win) pos
      quiet := ?_
      a := unit_band (fun x hx => (ha x hx).of_ordinary)
      a_ord := fun x hx => (ha x hx).val
      f := hf
      data := unit_band ?_ }
  · exact fun q i => ge.quiet (c := Center.pickup) rr (Ev.const_iff.mpr win) q
      (h.mono fun a => by simp [a.list]) i
  · intro x hx
    refine Frozen.data_sym ((ha x hx).of_ordinary.lower le_top)
      (.congr .zero (now.mono fun a => .of_eq (a.freeze_lam _)))
      (.of_fin (fun j _ => ?_))
    simpa [View.all] using! hf j 0 x trivial

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

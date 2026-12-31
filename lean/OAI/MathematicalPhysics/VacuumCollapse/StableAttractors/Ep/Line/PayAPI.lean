module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInj
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.InjOne
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.SealDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Post
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlanGain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInjAPI

-- internal

/-!
# Compatibility of the linear injection

Local mail estimates for individual shots. Two Taylor comparisons
(`PayKit.small_step` and `PayKit.sharp`) from linearization and input normalization; sharp version also switches
to the true LF variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false
noncomputable section

open scoped Tactic.Generic

open Packet ER Fourth.I

section
variable [Epoch]

public class PayKit : Prop where
  assemble : Ev (∀ u : XState, inject u.h u.F u.M = chorus (injOne u))
  support : Ev (∀ (u : XState) (i : BID) x, injOne u i x ≠ 0 →
    x 0 ∈ Set.Icc (birth i).slot ((birth i).slot + 1))
  slot {γ : ℋ ℝ} (hg : Weight γ)
      {u : ℋ XState} {c : ℝ} (hu : (wedS 20 γ).Band 0 2 c u)
      {i : ℋ BID} (hi : Born i) :
    CPAt (birth i) (Source.m rates - 1) (slotWeight γ (c + 0.000001)) (injOne u i)
  /-- For geometric cancellation, Taylor accuracy with a small
  normalized step and locally controlled inputs. -/
  small_step {γ : ℋ ℝ} (hg : Weight γ)
      {u : ℋ XState} (hu : (wedS 20 γ).Cap 2 u)
      {i : ℋ BID} (hi : Born i) :
    let W : ℋ ℝ := (weight γ i)⁻¹
    let l : ℋ Fifth.LF := W • listen u
    let F : ℋ FVec := W • u.F i.1
    SetUp (birth i) l F →
      Charge i (-1.1*b)
        (stamp i (tiny • l) (tiny • F) - (spark i + tiny • W • injOne u i))
  /-- For delivery, matching the low prescription on sharp inputs. -/
  sharp {h : ℋ TenF} {F : ℋ (ℤ → FVec)}
      (hh : Clean (K.val ^ (uBudget - 0.061) • h))
      (hf : ∀ j : ℋ ℤ, K.Bd (-uBudget + 0.061) (F j))
      {i : ℋ BID} (hi : Born i) :
    let u : ℋ XState := (h, F, scaleCoeff h)
    Mail i 1 (injOne u i) ∧
      Charge i (-uBudget - 1)
        (stamp i (linLowLF h) (F i.1) - (spark i + injOne u i))
  bill_range {i : ℋ BID} {y : ℋ (X 4)} (hi : Born i) (hy : Ev (y 0 ∈ window (birth i))) :
    K.Lo (0.5*s*p) (bill i y) ∧ K.Modt (bill i y)

end

-- begin internal

namespace Stamp
open scoped Dominance Price

open Filter Set Topology Fifth

attribute [local instance] Kit.ear Kit.post Kit.chorale

variable [Epoch] [Kit]
variable {i : ℋ BID} {u : ℋ XState}

theorem charge (hi : Born i) {γ r : ℋ ℝ} {a c e : ℝ}
    (ha : Balanced γ a u i) (hr : K.Bd c (r * coin γ i a)) (hc : c ≤ 0)
    (he : 30*p + 2*c ≤ e) (hn : -9*theta ≤ e) :
    Paid i (r • listen u) (r • u.F i.1) ∧
      Charge i e (stamp i (r • listen u) (r • u.F i.1) - (spark i + r • injOne u i)) := by
  have eq [Cur] : r * coin γ i a * (coin γ i a)⁻¹ = r := mul_inv_cancel_right₀ (coin_pos ..).ne' _
  constructor
  · change Disk i (r • input u i)
    simpa only [small, smul_smul, eq] using disk.smul (hr.mono hc) ha.paid
  intro y
  have ht := (taylor hi ha.paid hr hc y).mono he
  have hg := ((PostKit.each hi).stamp_nom y).mono hn
  have hd : K.Bd e (bill i y • (r * coin γ i a) •
      ((coin γ i a)⁻¹ • injOne u i y - delta i (small u i (coin γ i a)) y)) := by
    by_cases hy : Ev (y 0 ∈ window (birth i))
    · dominance only [hr, bill_range hi hy, ha.convert y]
    · apply Scale.Bd.zero.congr
      evt [inj_out, delta_out, Ev.not_iff.mpr hy] with h d hy
      simp [h u i y hy, d i y hy]
  apply ((ht.add hg).sub hd).congr
  evt []
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_sub, smul_add,
    small, input, Prod.smul_fst, Prod.smul_snd, smul_smul, eq]
  abel

variable {h : ℋ TenF} {F : ℋ (ℤ → FVec)}

theorem sharp_band (hv : VariationBounds 1)
    (hh : SharpTest h)
    (hf : ∀ j : ℋ ℤ, K.Bd (-uBudget + 0.061) (F j)) :
    (wedS 20 0).Band 0 2 (-uBudget + 0.061) (h, F, scaleCoeff h) := by
  have hs : (wed 20 0).Sub (workV 20) := by
    rw [← full.zero]
    exact Kit.wedges.wed_subset (.all ⟨by norm_num, by norm_num⟩)
  have hb := (hh.coarse.restrict hs).widen (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨hb.grow (by price only), ?_, (hv.coeff Weight.zero hb.bd).mono (by price only)⟩
  intro j _
  change K.g.Dom (F j) (Real.exp (0 * mark j) * _)
  simpa only [zero_mul, Real.exp_zero, one_mul] using (hf j).dom

def PatchClear : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ readPatch) → ClearIn x

variable {x : ℋ (X 4)}

theorem off (hc : PatchClear) (hx : Ev (x ∈ readZone)) : Ev (x ∉ readPatch) := by
  have : Ladder := Kit.lad
  refine Ev.not_iff.mpr fun hr => ?_
  obtain ⟨δ, hp, hl, hb⟩ := (hc x hr).2
  have ho := Kit.wedges.off_of_ball (a := 20) (.all ⟨by norm_num, by norm_num⟩) hp hl hb
  change Ev (‖_ - _‖ ≤ _) at hx
  dominance only [hx, (Kit.wedges.off_actual x).mp ho]

theorem lf_low [ExtLFKit] (hc : PatchClear) (ht : TunedFIR)
    (hh : SharpTest h)
    (hu : (wedS 20 0).Cap 2 (h, F, scaleCoeff h))
    (hx : Ev (x ∈ readZone)) :
    K.Sym z (-uBudget - 8) (listen (h, F, scaleCoeff h) - linLowLF h) x := by
  let r : ℋ ℝ := planGain
  have hs : K.Sym z (-9) (packetRead (r • h) - low (r • h)) x :=
    packetRead_low_compare hx (Clean.band hh).low
  have hs' : K.Sym z (-uBudget - 8) (r⁻¹ • (packetRead (r • h) - low (r • h))) x :=
    scale_sym hs (by unfold r planGain; dominance only)

  refine (hs'.prodMk .zero).congr ?_
  have hhcont : Ev (ContinuousOn h (readSamples (x 0))) := cont hu (x 0)
  evt [ExtLFKit.low_smul hh.actualBand.cap r, hx, off hc hx, ht.now,
    packetRead_smul (E := Ten ℝ), hhcont] with hl hx ho ht hs hc
  have h₁ : gaugeMap h =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hn => ho (ht.gaugeMap_off _ hn))
  have h₂ : law.ic (varC h (scaleCoeff h)) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hn => ho (ht.ic_off _ hn))
  rw [hl]
  have hr : r ≠ 0 := planGain_ne
  filter_upwards [h₁, h₂, hs hx hc r] with y h₁ h₂ hs
  simp [listen, linLowLF, varFreeze, varA, State.h, State.M, h₁, h₂, hs,
    smul_sub, inv_smul_smul₀ hr]

theorem sharp_listen (hi : Born i)
    (hu : (wedS 20 0).Band 0 2 (-uBudget + 0.061) u) :
    Mail i 1 (injOne u i) ∧ Paid i (listen u) (u.F i.1) ∧
      Charge i (-uBudget - 1) (stamp i (listen u) (u.F i.1) - (spark i + injOne u i)) := by
  have : Ladder := Kit.lad
  let c := -uBudget + 0.061 + 100*p
  have hc : c ≤ 0 := by price! only
  have hl := loaded Weight.zero hu hi
  refine ⟨hl.slot.relax hi ?_, ?_⟩
  · intro t _
    simp only [slotWeight, zero_mul, Real.exp_zero, one_mul]
    dominance only
  · have hr : K.Bd c (1 * coin 0 i c) := by
      simpa only [one_mul, coin_zero] using (K.pow_mag c).bd
    simpa only [one_smul] using
      charge (e := -uBudget - 1) hi (hl.balanced le_rfl) hr hc (by price! only) (by price only)

theorem spec_pay [ExtLFKit] (hc : PatchClear) (ht : TunedFIR) (hv : VariationBounds 1) :
    PayKit where
  assemble := .all (fun _ => rfl)
  support := by
    evt [inj_out] with h
    exact fun u i x hx => Classical.byContradiction fun he => hx (h u i x he)
  slot := by intro γ hg u c hu i hi; exact (loaded hg hu hi).slot
  small_step := by
    have : Ladder := Kit.lad
    intro γ hg u hu i hi W l F hs
    let d := 200*p
    have hq [Cur] : (coin γ i d)⁻¹ = (K.val ^ d)⁻¹ * W := by
      rw [coin, mul_inv_rev]
    have hp : Disk i (small u i (coin γ i d)) := by
      simp only [small, hq, ←smul_smul]
      constructor
      · intro t ht x hx
        exact scale_sym (hs.smooth ht x hx) (by dominance! only)
      · change K.Bd _ ((K.val ^ d)⁻¹ • F)
        dominance! only [hs.frame]
    obtain ⟨_, hu⟩ := hu
    have ha := (loaded hg hu hi).custom hp
    have hr : K.Bd (-b+d) (tiny*W * coin γ i d) := by
      unfold W tiny coin
      dominance only [show Ev (0 < weight γ i) from .all (Real.exp_pos _)]
    simpa only [l, F, smul_smul] using
      (charge (e := -1.1*b) hi ha hr (by price! only) (by price! only) (by price only)).2
  sharp := by
    have : Ladder := Kit.lad
    intro h F hh hf i hi u
    have hu := sharp_band hv hh hf
    obtain ⟨hm, hp, hch⟩ := sharp_listen (u := u) hi hu
    have hd : RangeLF i (-uBudget-8) (listen u - linLowLF h) :=
      fun _ _ _ hx => lf_low hc ht hh hu.cap (axis_zone hx)
    have hp' : Paid i (linLowLF h) (F i.1) := by
      refine ⟨fun t he x hx => ?_, hp.frame⟩
      have hz : K.Sym z (-100*p) (listen u - linLowLF h) (chart x) :=
        (hd t he x hx).mono (by dominance only)
      simpa using (hp.quiet t he x hx).sub hz
    refine ⟨hm, fun y => ?_⟩
    have hb := (PostKit.each hi).stamp_lip hp hp' y (fun t he _ => hd t he)
      (Scale.Bd.zero.congr (.all (sub_self (F i.1)).symm))
    apply ((hch y).sub (hb.mono (by price only))).congr
    evt []; rw [←smul_sub, Pi.sub_apply, Pi.sub_apply]
    rw [sub_sub_sub_cancel_left]
  bill_range := bill_range

end Stamp

-- end internal

public theorem payKit : Usually PayKit := /-impl-/ by
  generic e =>
    have : Stamp.Kit := demand% Stamp.Kit.usually
    have : LFKit := demand% lfKit
    exact Stamp.spec_pay (demand% clear_readPatch) (demand% tunedFIR)
      (demand% variationBounds 1 one_pos)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

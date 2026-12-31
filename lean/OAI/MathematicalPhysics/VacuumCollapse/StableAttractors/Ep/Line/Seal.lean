module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.SealDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineInj
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.InjOne
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.PayAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Lathe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Cue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Helm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling

-- internal

/-!
# Geometric cancellation for the resolver

Matching to a tangent uncut beam and its flash, EResolver.3.
The certificate `Printed` in SealDefs is formulated without the
prescription: a secant beam and its matching data. We prove:

* The launch data read from that beam agree with the ticket in
  constraint and physical blocks to better than step size, and
  the gauge mismatch can be damped (`early`).
* So its specified flash agrees with the stamp (`sent`).
* Compare with another sufficiently precise approximation to
  the stamp to gain agreement on tangent data (`received`). In
  particular this applies to the injection (`seal_ok`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false

noncomputable section

open Packet ER Fifth Fourth.I
open scoped Matrix.Norms.Elementwise

@[expose] section
variable [Epoch]

/-- Soundness for the geometric cancellation test.
Includes assembly and profile estimates from PayKit,
without exposing the stamp. -/
public class Seal : Prop where
  assemble : Ev (∀ u : XState, inject u.h u.F u.M = chorus (injOne u))
  support : Ev (∀ (u : XState) (i : BID) x, injOne u i x ≠ 0 →
    x 0 ∈ Set.Icc (birth i).slot ((birth i).slot + 1))
  slot {γ : ℋ ℝ} (hg : Weight γ)
      {u : ℋ XState} {c : ℝ} (hu : (wedS 20 γ).Band 0 2 c u)
      {i : ℋ BID} (hi : Born i) :
    CPAt (birth i) (Source.m rates - 1) (slotWeight γ (c + 0.000001)) (injOne u i)
  /-- After the indicated slot normalization, a marked flash agrees
  with the one-shot injection in value with a positive gain in the box. -/
  cancel {γ : ℋ ℝ} (hg : Weight γ)
      {u : ℋ XState} (hu : (wedS 20 γ).Cap 2 u)
      {i : ℋ BID} (hi : Born i) (f : ℋ CLight)
      (y : ℋ (X 4)) (hy : Ev (X.tail y ∈ (birth i).parcel.box))
      (ht : Ev (y 0 ∈ Set.Icc (birth i).slot ((birth i).slot + 1))) :
    let W : ℋ ℝ := (weight γ i)⁻¹
    let l : ℋ LF := W • listen u
    let F : ℋ FVec := W • u.F i.1
    SetUp (birth i) l F → Printed i l F f →
      K.g.Dom (f y - W • injOne u i y)
        ((birth i).d (y 0) ^ (Source.m rates - 1) * K.val ^ (-10*nine))

end

-- begin internal

/-! ## Comparison flight -/

namespace Flight
open scoped Dominance Price
open PS Gauge Scale

variable [Epoch]

theorem cp_frame [Cur] (b : Birth) (t c : ℝ) (F : FVec) (f : CMsg) :
    cpOp b t (frame (c • F)) f = c • cpOp b t (frame F) f := by
  have he : frame (c • F) = fun z => (c : ℂ) • frame F z := by
    funext z; simp [frame, FVec.lo_smul]
  funext x
  rewrite [he, cpOp_smul_left, Complex.coe_smul]
  rfl

omit [Epoch] in
theorem block_bd {u v : ℋ (Matrix BIndex BIndex ℂ)} {r : ℝ}
    {ι ρ : Type} [Fintype ι] [Fintype ρ] {a : ι → BIndex} {b : ρ → BIndex}
    (h : K.Bd r (u - v)) (hv : K.Bd r (v.submatrix a b)) :
    K.Bd r (u.submatrix a b) := by
  apply ((Bd.of_dom (h.dom.clm (cutCLM ℂ a b))).add hv).congr
  exact .all (sub_add_cancel (u.submatrix a b) (v.submatrix a b))

variable {i : ℋ BID} (hi : Born i) {l : ℋ LF} {F : ℋ FVec}
    (hs : SetUp (birth i) l F) (hc : Calm)

include hs

theorem scaled {m : ℝ} (hm : -b + nine ≤ m) :
    RangeLF i m (tiny • l) ∧ K.Bd m (tiny • F) := by
  have hε : K.Bd (-b) tiny := (K.pow_mag _).bd
  refine ⟨fun t ht x hx => ?_, by dominance only [hs.frame, hε, hm]⟩
  exact ((Sym.const hε.dom).smul (hs.smooth ht x hx)).mono (by dominance only [hm])

variable [Lathe]

theorem paid : Paid i (tiny • l) (tiny • F) := by
  have : Ladder := inferInstance
  obtain ⟨h, h'⟩ := scaled hs (m := -100*p) (by price only)
  exact ⟨h, h'⟩

include hi hc

/-- Leakage by comparison with the clean zero input along the flight. -/
theorem small_baffles :
    Baffles (birth i) (stage (birth i) (birth i).early) (tiny • l) (-0.5*b) := by
  have : Ladder := inferInstance
  have h := sea_seg hi
  intro t ht x hx k hk
  have ht : Ev (t ∈ seg (birth i)) := by
    evt [ht, stage_seg hi (start hi)] with ht h
    exact h ht
  have hp := paid hs
  have sm := scaled hs le_rfl
  have hl := bearing_seg (quiet_zero i)
  have diff := input_lip (r := -b + nine) (fun l _ => tailSym l (mode (birth i) t x k))
    (fun _ _ hL _ => (h.sail ht).tail_mode (hL ht) hx hk)
    (fun _ _ trade _ _ => trade.tail_plot h ht hx hk)
    (bearing_seg hp.quiet) hp.frame hl Bd.zero
    (by simpa only [sub_zero] using! sm.1) (by simpa only [sub_zero] using sm.2)
  have diff := diff.mono (b := -0.5*b) (by price only)
  obtain ⟨cy, cx, yx⟩ := clean_baffles h hl hc t ht x hx k hk
  have le : -50*theta + 100*p ≤ -0.5*b := by price only
  exact ⟨block_bd diff (cy.mono le), block_bd diff (cx.mono le), block_bd diff (yx.mono le)⟩

/-- The launch mismatch is covered: in particular, the physical
leading terms agree. Gauge agreement is only needed less precisely. -/
theorem early
    {du : ℋ CLight} (hu : OnBoard (birth i) du (5*p))
    {s ds : ℋ Face.Slots} {a : ℋ ℝ} {msg : ℋ CMsg}
    (hm : Face.Marked i l F du s ds a msg) :
    let A : ℋ Script := ticket i (tiny • l) (tiny • F)
    let B : ℋ Script := berth (birth i).early
      (record (birth i) (tiny • l) (baseBeam i + tiny • du))
    Covered i (birth i).early (tiny • l) (-b - 20*nine) (A - B) := by
  have : Ladder := inferInstance
  intro A B
  obtain ⟨hb, hbc, hbp⟩ :=
    principal hi hs hu hm (home_sharp hi) (home_c hi hc)
  have d := scaled hs le_rfl
  obtain ⟨ha, hac, hap⟩ := ticket_sharp hi (by price only) (d.1 _ (early_in i)) d.2
  simp only [cp_frame] at hap
  -- Compare the two changes from home.
  suffices Covered i (birth i).early (tiny • l) (-b - 20*nine)
      ((A - home i) - (B - home i)) by simpa only [sub_sub_sub_cancel_right] using this
  refine .damping (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ((ha x hx).mono (by price only)).sub (hb x hx))
    (small_baffles hi hs hc) (by price only) (by price only) (by price only)
  · apply (hbc x hx).neg.congr
    evt [hac]
    change -test (B - home i) x = test (A - home i) x - test (B - home i) x
    rw [show test (A - home i) = 0 from hac, Pi.zero_apply, zero_sub]
  · have v := ((hap x hx).mono (by price only)).sub (hbp x hx)
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at v
    exact v

theorem sent {f : ℋ CLight} (hf : Printed i l F f)
    {y : ℋ (X 4)} (hy : AtSlot i y) :
    K.Bd (-b - 15*nine) (bill i y •
      (stamp i (tiny • l) (tiny • F) y - (spark i + tiny • f) y)) := by
  have : Ladder := inferInstance
  obtain ⟨du, hu, hk, s, ds, a, msg, hm⟩ := hf
  have board : OnBoard (birth i) (baseBeam i + tiny • du) nine := by
    intro t ht
    have hp := (sea_seg hi).shape
    have h := (hu t ht).smul hp (a := fun _ => tiny) (Sym.const Dom.refl)
    exact (Dock.beam hi t ht).add (h.mono (by unfold tiny; dominance only)) hp
  have hp := paid hs
  exact (against hi (start hi) hp.quiet (ticket_init hi hp) board hk
    (by price only) (early hi hs hc hu hm) hy).mono (by price only)

theorem received {f g : ℋ CLight} (hf : Printed i l F f)
    (hg : Charge i (-1.1*b)
      (stamp i (tiny • l) (tiny • F) - (spark i + tiny • g)))
    {y : ℋ (X 4)} (hy : AtSlot i y) :
    K.g.Dom (f y - g y)
      ((birth i).d (y 0) ^ (Source.m rates - 1) * K.val ^ (-10*nine)) := by
  have : Ladder := inferInstance
  have h : K.Bd (-b - 15*nine) (bill i y • tiny • (f y - g y)) := by
    simpa only [← smul_sub, Pi.sub_apply, sub_sub_sub_cancel_left,
      Pi.add_apply, add_sub_add_left_eq_sub, Pi.smul_apply] using
      ((hg y).mono (by price only)).sub (sent hi hs hc hf hy)
  unfold bill tiny at h
  have hd : Ev (0 < (birth i).d (y 0)) := .all (Birth.d_positive ..)
  dominance! only [h, hd]

end Flight

-- end internal

public theorem seal_ok : Usually Seal := /-impl-/ by
  refine (Flight.lathe.and (payKit.and cleanKit)).mono ?_
  rintro _ ⟨lathe, pay, clean⟩
  refine ⟨PayKit.assemble, PayKit.support, PayKit.slot, ?_⟩
  intro γ hg u hu i hi f y hy ht W l F hs hf
  exact Flight.received hi hs clean.nominal20.toEulerClean hf
    (PayKit.small_step hg hu hi hs) ⟨ht, hy⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

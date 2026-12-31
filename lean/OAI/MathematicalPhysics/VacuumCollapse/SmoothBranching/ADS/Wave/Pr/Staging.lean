module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.StageLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Bells
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBoard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeColumns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayMint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineLoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.ExteriorRHarborLighthouse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDivide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven

/-!
# Actual fixed-increment system

Part of the reflecting construction (ADS `iprice`).

Now use the true packet field with geometric controls in the adjusted
chart. Define the equation map `act`. Show it has the estimates
needed for the inverse in `Stage.Ledger`, in particular comparing its
linearization at the lit station to the model operator.

Also justify closure: bringing the augmented residual to zero really
gives stationarity in divided variables. And if aiming for a target
load we have error control via the Ward tests.

Solve for a rounded schedule and then again with a load.
See `Rounded`.

Finally return to physical waves and build the family for prepayment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Staging

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
section
open Screen ZoomCalc Engine

variable [Request] [Design] [Block] [Loom]
variable {e : Bool} {r p : ℝ}

theorem near_mono {v w : Boat} (h : v.Near w p) {q} (hl : q ≤ p) :
    v.Near w q :=
  ⟨h.q.mono hl, h.u.mono hl, h.speed.mono hl, h.x.mono hl⟩

theorem near_trans {u v w : Boat} (h : u.Near v p) (g : v.Near w p) :
    u.Near w p :=
  ⟨h.q.sub_trans g.q, h.u.sub_trans g.u, h.speed.sub_trans g.speed, h.x.sub_trans g.x⟩

variable [Loft] [Lit] [Vapor] [Through]
variable {d d' : Adjust} {x x' : Ticket}

section
variable [Turn] [Wish] [OptNorm] [SecNorm] [Tidy] [Portal] [Cleared] [Beacon] [LitSuccess]

theorem lit_eq : Lit.x.Success (some Beacon.pilot) :=
  LitSuccess.profile.success

theorem makeClockNear [HullLaw] [LoftLaws] : ClockNear :=
  ⟨lit_eq.toSettled.coast.safe.fits, lit_eq.regular.price⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Staging.makeClockNear

end

/-! ## The state on the patches -/

section

variable [HullLaw] [ClockNear] [GradeLaw] [RawAD]

namespace Macro

variable (hx : Macro e r d x)
include hx

theorem near : Sh.Near e r (chart d x) :=
  hx.safe.near

theorem stays : Loft.tray.Stays r x.lam :=
  hx.near.stays

theorem occ : x.lam ∈ occPool :=
  hx.near.occ

theorem ridge : (hold d x).Ridge :=
  hx.safe.ridge hx.spin_price

theorem deck [LoftLaws] : (hold d x).Deck Loft.tray e r :=
  hx.near.deck hx.spin_price

end Macro

theorem hold_move {d : K → Adjust} {x : K → Ticket}
    (hx : ∀ t ∈ delta, Macro e r (d t) (x t)) (hd : Arc d) (ha : Arc x) :
    Boat.Move (fun t => hold (d t) (x t)) :=
  Sh.sloop_move (chart_coated.arc hx hd ha) (fun _ ht => (hx _ ht).near)
    (spin_coated.arc hx hd ha)

variable [ArcTheory]

theorem Macro.hold_near (hx : Macro e r d x) (hx' : Macro e r d' x')
    (hd : Price p (d - d')) (hp : Price p (x - x')) :
    (hold d x).Near (hold d' x') (p - c 116) := by
  have hc : Coated span (-(c 111 : ℝ)) (fun d x =>
      let v := hold d x
      (v.grid.q, v.grid.u, v.speed.d0, v.speed.Ω, v.speed.ν.val)) := {
    bound hm :=
      have h := Macro.near hm
      ⟨h.ledger.grid.q_price.mono (by price []), h.ledger.scales.mono (by price []),
        Speed.price_iff.mp (h.speed (Macro.spin_price hm))⟩
    arc hm hd ha :=
      have h := hold_move hm hd ha
      ⟨h.grid.arc.1, h.grid.arc.2, Speed.arc_iff.mp h.speed⟩
  }
  obtain ⟨hq,hu,hs⟩ := (hc.lip hx hx' hd hp).mono (show p - c 116 ≤ _ by price [])
  exact ⟨hq, hu, Speed.price_iff.mpr hs, (Ticket.eye_X.price hp).mono (by price [])⟩

theorem Patch.day_near (hx : Patch p e r d x) (hp : span ≤ p) :
    (hold d x).Near Lit.x.day (p - c 116) := by
  rw [← hold_zero]
  exact Macro.hold_near (hx.mono hp) (.center hx.tier) (by rw [sub_zero]; exact hx.schedule.price)
    hx.ticket.price

variable [LoftLaws] [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon] [Bells] [Keys] [Tide] [BellsOK]

omit [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon] [Bells] [Keys] [Tide] [BellsOK] in
theorem Micro.can_play (hx : Micro e r d x) :
    Bells.CanPlay (hold d x) e r x.ctrl :=
  ⟨hx.macro_patch.deck, hx.tier.acre.1, near_mono (hx.day_near (by price [])) (by price []),
    hx.fits.ctrl, hx.ctrl⟩

theorem Micro.rung (hx : Micro e r d x) : Bells.Rung (hold d x) e r x.ctrl :=
  BellsOK.chime hx.can_play

end

/-! ## The actual residual

The control settings `ctrl` enter the packet equation two ways:
through the fill (`power`: packet gradient with satellite division),
and through the compensating columns (`latch`).

The angular correction `addCol` is here only to facilitate comparison
with the leading model. It's zero as soon as the moment row is zero.
So too we'll get rid of the `cols` and `latch` on solving for zero
residual. Throughout the solve we're using the actual controls.

We also define the bare equation, where no controls are played.
-/

variable [Turn]

@[expose] def settle (d : Adjust) (x : Ticket) (b : Bank) (a : Axis) : Loss where
  pack := b + (chart d x).addCol Lit.x.g + (chart d x).cols
  scalar := drift x
  moment := (chart d x).moment.trig - Lit.x.moment.trig
  axis := a

section
variable [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon]

@[expose] def bare (x : Ticket) : Loss :=
  settle 0 x ((hold 0 x).divG (.plain Beacon.pilot) x.lam) 0

variable [Bells]

@[expose] def power (d : Adjust) (x : Ticket) : Bank :=
  (hold d x).divG (Bells.helm x.ctrl) x.lam

@[expose] def act (d : Adjust) (x : Ticket) : Loss :=
  settle d x (power d x + Bells.latch x.ctrl x.X) (Bells.sway x.ctrl)

end

/-! ## Insertion at the base -/

variable [Wish] [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon]

section
variable [Bells] [Tide] [Keys] [BellsOK]

omit [Through] [Turn] [Wish] in
private theorem sway_zero : Bells.sway 0 = 0 := by
  simpa only [zero_smul] using BellsOK.sway_smul 0 0 (.const _)

omit [Through] [Turn] [Wish] in
private theorem sway_price {v : Ticket} (hl : Lifts v.ctrl) (hp : Price p v.ctrl) :
    Price (p + 0.0001 * Jj) (Bells.sway v.ctrl - (toll v).axis) := by
  have hm := ExactPrice.mon p
  have hw : Price 0 ((mon p)⁻¹ • v.ctrl) :=
    (hm.inv.price.smul hp).mono (by price [])
  have he := hm.price.smul (BellsOK.axis (x := (mon p)⁻¹ • v)
    (LiftsOn.smul (.const (mon p)⁻¹) hl) hw)
  change Price _ (_ • (Bells.sway _ - (toll _).axis)) at he
  rwa [Ticket.smul_ctrl, toll_smul, Loss.smul_axis, BellsOK.sway_smul _ _ hl, ← smul_sub,
    smul_inv_smul₀ hm.ne_zero] at he

end

variable [HullLaw] [ClockNear] [RawAD] [HullBridge]

section
variable [Cleared] [LitSuccess]

private theorem clean (b a) :
    settle 0 base b a = ⟨b,0,0,a⟩ := by
  rw [settle, chart_zero, HullBridge.addCol_zero lit_eq.U lit_eq.U',
    Sh.cols_zero_of _ lit_eq.t lit_eq.k lit_eq.ph, drift_base, add_zero, add_zero, sub_self]

private theorem bare_zero : bare base = 0 := by
  rw [bare, hold_zero, clean]
  exact Loss.ext lit_eq.G rfl rfl rfl

variable [Bells] [Tide] [Keys] [BellsOK]

private theorem insertion {w : Tabs} {y}
    (hl : Lifts w) (hp : Price charge w) (hy : HasDifZ (act 0) base (onlyToll w) y) :
    Price (charge + 0.0001 * Jj) (y - toll (onlyToll w)) := by
  let F (t : K) :=
    Lit.x.day.divG (Bells.helm (t • w)) Lit.x.lam + Bells.latch (t • w) Lit.x.X
  have h : HasDifZ (fun t => Loss.mk (F t) 0 0 (t • Bells.sway w)) 0 1 y := by
    apply hy.congr_line
    refine Filter.Eventually.of_forall fun t => ?_
    have he : base + t • onlyToll w = { base with ctrl := t • w } := by
      simp only [onlyToll]
      refine Ticket.ext ?_ ?_ ?_ (zero_add _)
      · simp only [Ticket.add_X, Ticket.smul_X, smul_zero, add_zero]
      · simp only [Ticket.add_lam, Ticket.smul_lam, smul_zero, add_zero]
      · simp only [Ticket.add_ph, Ticket.smul_ph, smul_zero, add_zero]
    rw [zero_add, smul_eq_mul, mul_one, he, ← clean, ← BellsOK.sway_smul _ _ hl]
    dsimp only [F]
    rw [← hold_zero]
    rfl
  have h₁ : y.pack = Bells.insertion w := (Loss.eye_pack.hasDifZ h).difZ.symm
  have h₂ : y.scalar = 0 := (Loss.eye_scalar.hasDifZ h).uniq (.const 0)
  have h₃ : y.moment = 0 := (Loss.eye_moment.hasDifZ h).uniq (.const 0)
  have h₄ : y.axis = Bells.sway w := by
    apply (Loss.eye_axis.hasDifZ h).uniq
    change HasDifZ (fun t => t • Bells.sway w) (0:K) _ _
    intro q
    refine ⟨0, fun t _ ht => ?_⟩
    dsimp only
    rw [zero_add, smul_eq_mul, mul_one, zero_smul, sub_zero, inv_smul_smul₀ ht, sub_self]
    exact .zero
  rw [Loss.price_iff, Loss.sub_pack, Loss.sub_scalar, Loss.sub_moment, Loss.sub_axis, h₁,h₂,h₃,h₄]
  exact ⟨BellsOK.compare hl hp, Price.zero.sub Price.zero, Price.zero.sub Price.zero,
    sway_price (v := onlyToll w) hl hp⟩

end

/-! ## Comparison to leading order off controls -/

variable [TurnLaw]

omit [Wish] [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon] [HullBridge] in
private theorem field (hr : TierOK r) :
    EvenZ r Lit.x.g ∧ Price (0.9 * Ar) Lit.x.g :=
  ⟨(Lit.x.evenZ_g.weaken hr.acre.1).toEvenZ,
    (lit_safe (e := false) hr).near.price_g⟩

variable [GradeLaw] [SiteTheory]

private theorem compare [BeaconOK] :
    ∃ k : Loss, ∀ {e r x}, Macro e r 0 x →
      Price (0.0003 * Jj) (bare x + k - raw (chart 0 x)) := by
  refine ⟨⟨0, average Lit.x.σ, Lit.x.moment.trig, 0⟩, fun {e r x} hx => ?_⟩
  have hz := hx.near.ledger
  rw [Loss.price_iff]
  simp only [bare, settle, raw, Loss.sub_pack, Loss.add_pack, add_zero,
    Loss.sub_scalar, Loss.add_scalar, Loss.sub_moment, Loss.add_moment, sub_add_cancel,
    Loss.sub_axis, Loss.add_axis, sub_self]
  refine ⟨?_, ?_, ?_, Price.zero⟩
  · obtain ⟨hg,hp⟩ := field hx.tier
    have h := HullBridge.raw hx.safe (.some BeaconOK.worthy) hx.spin_price hg hp
    have hw : Price Jj (spin 0 x - 1) := by
      rw [spin, Prod.fst_zero, add_zero, mul_one]
      exact hx.factor_shift
    intro i
    rw [Pi.sub_apply, Pi.add_apply, Sh.packet, add_sub_add_right_eq_sub]
    exact ((h i).mono (by price [])).sub_trans ((hz.rate_shift i hw).mono (by price []))
  · rw [← sub_sub_eq_add_sub]
    exact hx.drift_close.mono (by price [])
  · rw [← MomentVec.trig_sub]
    exact MomentVec.price_trig (hz.moment_calm.mono (by price []))

/-! ## Regularity -/

omit [Beacon] in
private theorem settle_arc {d : K → Adjust} {x : K → Ticket} {a b}
    (hx : ∀ t ∈ delta, Macro e r (d t) (x t)) (hd : Arc d) (ht : Arc x)
    (hb : Arc b) (ha : Arc a) :
    Arc (fun t => settle (d t) (x t) (b t) (a t)) := by
  obtain ⟨hg,hp⟩ := field (hx _ zero_mem_delta).tier
  have hz := chart_coated.arc hx hd ht
  have hw := RawAD.travel hz (fun _ h => (hx _ h).near)
  have hc := HullBridge.arc_addCol (fun _ h => (hx _ h).safe)
    (fun _ _ => hg) (fun _ _ => hp) hz (.const _)
  exact Loss.arc_iff.mpr ⟨(hb.gadd hc).gadd (Sh.arc_cols hz), drift_coated.arc hx hd ht,
    (MomentVec.arc_trig hw.moment).gsub (.const _), ha⟩

variable [LoftLaws] [Degree.DivisionTheory]

private theorem bare_arc [BeaconOK] {x : K → Ticket}
    (hx : ∀ t ∈ delta, Macro e r 0 (x t)) (ha : Arc x) :
    Arc (fun t => bare (x t)) :=
  settle_arc hx (.const _) ha
    ((hold_move hx (.const _) ha).divG
      (fun _ h =>
        have m := hx _ h
        HullBridge.divide m.deck m.ridge (.some BeaconOK.worthy))
      (fun g => (g rfl).elim) (Ticket.eye_lam.arc ha)
      (fun _ h => (hx _ h).occ))
    (.const _)

variable [Bells] [Tide] [Keys] [BellsOK] [ArcTheory]

private theorem act_arc {d : K → Adjust} {x : K → Ticket}
    (hx : ∀ t ∈ delta, Micro e r (d t) (x t)) (hd : Arc d) (ha : Arc x) :
    Arc (fun t => act (d t) (x t)) := by
  have hz := fun t h => (hx t h).macro_patch
  have hv := hold_move hz hd ha
  obtain ⟨hg,hs,hl⟩ := BellsOK.arc (fun _ h => (hx _ h).can_play) hv (Ticket.eye_ctrl.arc ha)
  refine settle_arc hz hd ha (Arc.gadd ?_ hl) hs
  exact hv.divG_ctrl (fun _ h => (hx _ h).rung.divide)
    (fun _ _ h => (((hx _ h).can_play.near.q).sub_trans
      (hx _ zero_mem_delta).can_play.near.q.sub_symm).mono (by price []))
    hg (Ticket.eye_lam.arc ha) (fun _ h => (hz _ h).occ)

private theorem act_price [Tuned] (hx : Micro e r d x) :
    Price (-(c 140 : ℝ)) (act d x) := by
  have m := hx.macro_patch
  have hz := m.near.ledger
  rw [act, settle, Loss.price_iff]
  refine ⟨?_, (drift_coated.bound m).mono (by price []), ?_, ?_⟩
  · obtain ⟨hg,hp⟩ := field hx.tier
    exact ((((hx.rung.divide.price m.occ).mono (by price [])).add
      (hx.rung.price.mono (by price []))).add
      ((HullBridge.price_addCol m.safe hg hp).mono (by price []))).add
      ((Sh.price_cols hz.price).mono (by price []))
  · dsimp only
    rw [← MomentVec.trig_sub]
    exact (MomentVec.price_trig (hz.moment_price.sub lit_ledger.moment_price)).mono (by price [])
  · have ht := Loss.eye_axis.price (price_toll hx.fits.ctrl hx.ctrl)
    exact sub_add_cancel (Bells.sway x.ctrl) (toll x).axis ▸
      ((sway_price hx.fits.ctrl hx.ctrl).mono (by price [])).add (ht.mono (by price []))

omit [SiteTheory] in
private theorem act_fits [FitTheory] (hx : Micro e r d x) :
    Loss.Fits e r (act d x) := by
  have m := hx.macro_patch
  have hz := m.near.ledger
  obtain ⟨hg,hp⟩ := field hx.tier
  exact ⟨(((hx.rung.divide.fits_divG m.occ m.stays).add hx.rung.fits).add
      (HullBridge.fits_addCol m.safe hg hp)).add hz.columns,
    hz.moments.trig.sub ((lit_ledger.moments.mono hx.tier.1).trig),
    (MomentVec.trig_noCot _).sub (MomentVec.trig_noCot _)⟩

omit [Wish] [SiteTheory] [TurnLaw] [HullBridge] in
private theorem off (hx : Micro e r 0 x) (hc : x.ctrl = 0) :
    act 0 x = bare x := by
  have he := hx.rung.divide.divG_plain rfl (by rw [hc]; exact BellsOK.signal_zero)
    hx.macro_patch.occ
  rw [act, power, he, hc, BellsOK.latch_zero, add_zero, sway_zero]
  rfl

/-- Estimates for transferring the nonlinear inverse. -/
theorem stable [BeaconOK] [FitTheory] [Tuned] [Cleared] [LitSuccess] :
    Stable act bare where
  coated := ⟨act_price, act_arc⟩
  fits := act_fits
  zero := (off (e := false) (.center .top) rfl).trans bare_zero
  off := off
  hol := bare_arc
  compare := compare
  insertion := insertion

end

section
open Screen ZoomCalc Engine

/-! ## Testing a load -/

variable [Request] [Design] [Block] [Loom]
variable [Loft]
variable {e : Bool} {r p q : ℝ} {b : Bank}

theorem plain [LoftLaws] [FitTheory] (hr : TierOK r) (hb : Bank.Fits Loft.tray e r b) :
    b.Plain :=
  hb.plain (fun i =>
    let hv := LoftLaws.valid i
    ⟨acres_tier hr.acre, ⟨_, hv.basic, by cases e <;> simp⟩,
      hv.fits.mono (acres_tier top_mem_acres).2, (LoftLaws.drop i).mono hr.acre.1⟩)

variable [Lit] [Vapor]

@[expose] def test (d : Adjust) (x : Ticket) (b : Bank) : (Site → Word) × K × K :=
  ((fun i => phaseTap (x.lam i) (b i) (x.X i)),
   Bank.costPair x.lam b (Bank.rTime (hold d x).grid x.X),
   Bank.costPair x.lam b (Bank.rTurn axisZ x.X))

variable {d : Adjust} {x x' : Ticket}

private theorem test_add (b c) :
    test d x (b+c) = test d x b + test d x c :=
  Prod.ext (funext fun _ => funext fun _ => phaseTap_bilinear.add_left ..)
    (Prod.ext (Bank.costPair_bilinear.add_left ..) (Bank.costPair_bilinear.add_left ..))

private theorem test_covers {Ω} (hc : Bank.Covers (hold d x).grid Ω x.lam b x.X)
    (he : cross3 axisZ Ω = 0) :
    test d x b = 0 :=
  Prod.ext (funext fun i => funext (hc.phaseTap i)) (Prod.ext hc.time (hc.turn _ he))

private theorem axial (d x) : cross3 axisZ (hold d x).speed.Ω = 0 := by
  change cross3 axisZ (_ • axisZ) = _
  rw [kcross3_smul, kcross3_self, smul_zero]

theorem test_actual (hc : Bank.Covers (hold d x).grid (hold d x).actual.Ω x.lam b x.X) :
    test d x b = 0 := by
  apply test_covers hc
  change cross3 axisZ (_ • (hold d x).speed.Ω) = _
  rw [kcross3_smul, axial, smul_zero]

variable [Through] [HullLaw] [ClockNear] [GradeLaw] [RawAD] [LoftLaws]
variable [FitTheory] [Degree.PairTheory]

private theorem test_coated (hb : b.Plain) (hp : Price p b) :
    Coated span (p - c 115) (fun d x => test d x b) where
  bound {e r d x} hx := by
    change Macro e r d x at hx
    have h := hx.near.ledger
    have hf : Bank.Plain x.X := hx.deck.plain
    have hg : (hold d x).grid.Reg (c 111) := h.grid
    have hl := hx.fits.lam
    have hs : Price 0 x.lam := h.lam.mono (by price [])
    have hw : Price (-c 40) x.X := (Sh.price_iff.mp h.price).1
    have ha : Price 0 axisZ := by
      intro i
      rw [axisZ, Pi.single_apply]
      split
      · exact .one
      · exact .zero
    exact ⟨fun i j => (price_phaseTap (hb.site i) (hf.site i) (hp i) (hw i) (hs i) j).mono (by price []),
      (Bank.price_costPair hb (hf.retain.time hg) hp ((hf.actions hw).time hg) hl hs).mono (by price []),
      (Bank.price_costPair hb (hf.retain.spin _) hp ((hf.actions hw).spin ha) hl hs).mono (by price [])⟩
  arc {_ _ d x} hx hd ha := by
    have hf : ∀ t ∈ delta, Bank.Plain (x t).X := fun _ ht => (Macro.deck (hx _ ht)).plain
    have hl := fun t ht => (hx t ht).fits.lam
    have hs := Ticket.eye_lam.arc ha
    have hw := Ticket.eye_X.arc ha
    have hc := Bank.arc_actions hw hf
    exact ⟨fun i j => arc_phaseTap (fun _ _ => hb.site i) (fun _ h => (hf _ h).site i)
        (.const _) (hw i) (hs i) j,
      Bank.arc_costPair (fun _ _ => hb)
        (fun _ h => (hf _ h).retain.time (Macro.deck (hx _ h)).reg)
        (.const _) (hc.time (hold_move hx hd ha).grid) hl hs,
      Bank.arc_costPair (fun _ _ => hb) (fun _ h => (hf _ h).retain.spin _)
        (.const _) (hc.spin (.const _)) hl hs⟩

variable [ArcTheory]

/-- Ward tests were met, but after moving the state we incur an error. -/
theorem test_after (hx : Macro e r d x) (hx' : Macro e r d x') (hq : Price q (x' - x))
    (hb : Bank.Fits Loft.tray e r b) (hp : Price p b) (hc : test d x b = 0) :
    Price (p + q - c 117) (test d x' b) := by
  have h := (test_coated (plain hx.tier hb) hp).lip hx' hx (by rw [sub_self]; exact .zero) hq
  rw [hc, sub_zero] at h
  exact h.mono (by price [])

/-! ## Closure -/

@[expose] def load (b : Bank) : Loss := ⟨b,0,0,0⟩

variable [Turn] [Wish] [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon] [Bells]

omit [LoftLaws] [Wish] [FitTheory] [Degree.PairTheory] [ArcTheory] in
theorem meet_speed (hx : Micro e r d x) (he : act d x = load b) :
    (hold d x).speed = goal d :=
  hx.macro_patch.speed_eq (congrArg Loss.scalar he)

variable [TurnLaw] [MomentLaw] [HullBridge] [Cleared] [LitSuccess]
variable [Keys] [Tide] [BellsOK] [ColumnLaw] [Degree.DivisionTheory]

/-- The augmented solution meets the requested load up to cost
controlled by the Ward tests at the solution. -/
theorem meet (hx : Micro e r d x) (he : act d x = load b) (hp : Price p (test d x b)) :
    Price (p - c 123) (power d x - b) := by
  let z := chart d x
  have m := hx.macro_patch
  -- Matched moments remove the correction field.
  have hm : z.moment.trig = Lit.x.moment.trig :=
    sub_eq_zero.mp (congrArg Loss.moment he)
  rw [lit_eq.moment] at hm
  obtain ⟨hu,hu'⟩ := m.near.vanish (lit_safe (e := e) hx.tier).near hm
  let k := Bells.latch x.ctrl x.X
  have hf : power d x + k + z.cols = b := by
    have g : _ + (chart d x).addCol Lit.x.g + z.cols = b := congrArg Loss.pack he
    rwa [HullBridge.addCol_zero hu hu', add_zero] at g

  -- Testing kills the gradient term.
  have hr := hx.rung
  have hg : test d x (power d x) = 0 :=
    test_covers (hr.divide.covers m.occ) (axial d x)
  rw [← hf, test_add, test_add, hg, zero_add] at hp

  -- Phase tests control the phase columns.
  have hc : Price (p - c 49) z.cols := by
    apply ColumnLaw.phase m.safe lit_eq.t lit_eq.k
    intro i j
    have g : Price p (phaseTap (x.lam i) (k i) (x.X i) j +
        phaseTap (x.lam i) (z.cols i) (x.X i) j) := hp.1 i j
    have ht : phaseTap (x.lam i) (k i) (x.X i) j = 0 := hr.tap i j _
    rwa [ht, zero_add] at g

  -- Time and axial rotation tests control the compensating columns.
  have ht : Price (p - c 117) (test d x k) := by
    have h := (test_coated (plain hx.tier m.near.ledger.columns) hc).bound m
    rw [← add_sub_cancel_right (test d x k) (test d x z.cols)]
    exact (hp.mono (by price [])).sub (h.mono (by price []))
  have hk : Price (p - c 117 - c 120) k :=
    hr.closes m.occ (congrArg Loss.axis he) ht.2.1 ht.2.2
  apply Price.sub_symm
  rw [← hf, add_assoc, add_sub_cancel_left]
  exact (hk.mono (by price [])).add (hc.mono (by price []))

/-- In particular, exact closure. -/
theorem meet_zero (hx : Micro e r d x) (he : act d x = 0) :
    power d x = 0 :=
  eq_of_price fun p => by
    have h : test d x 0 = 0 := test_actual .zero
    exact (meet (b := 0) (p := p + c 123) hx he (by rw [h]; exact .zero)).mono (by price [])

end

section
open ZoomCalc Ultra

/-! ## Arithmetic of rounding

We want exact rational screw increments, both for the rotation
and for the phase motion. The phases have to be rounded coherently
enough to preserve internal liftability across the sites. We'll
use floor on representatives, after applying an internal
representative of the phase to a snapped site index. The price
of the error is sufficient, even though taking floor after taking
the value in K might differ by one.
-/

private theorem rep_floor [Zoom] {a : K} {x : Hy ℝ} (hx : Reads a x) :
    ∃ z : K, Reads z (↑⌊x⌋) ∧ IntK z ∧ Price 0 (z - a) := by
  have h₀ : Ev (0 ≤ x - ↑⌊x⌋) :=
    .of_forall (sub_nonneg.mpr (Int.floor_le _))
  have h₁ : Ev (x - ↑⌊x⌋ ≤ 1) :=
    .of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)
  obtain ⟨r, hr⟩ := ((Moderate.const 1).of_bound (.of_le h₀ h₁)).exists_value
  have hz : Reads (a - r) (↑⌊x⌋) := by
    simpa only [sub_sub_cancel] using hx.sub hr
  exact ⟨_, hz, ⟨_,hz⟩, by
    rw [sub_sub_cancel_left]
    exact (Price.one.of_le (Reads.zero.le hr h₀) (hr.le .one h₁)).neg⟩

private theorem price_floor [Zoom] {a : K} : Price 0 (a.floor - a) :=
  Price.sub_symm (Price.one.of_le (sub_nonneg.mpr a.floor_le)
    (sub_le_iff_le_add'.mpr a.lt_floor_add_one.le))

private theorem mk_denominator [Zoom] {b : ℝ} (hb : b < 0) :
    ∃ d : K, IntK d ∧ 0 < d ∧ ExactPrice b d := by
  let a := -mon b
  have ha : ExactPrice b a.floor := by
    have h : ExactPrice b (a + (a.floor - a)) :=
      (ExactPrice.mon b).neg.add (price_floor.high hb)
    simpa only [add_sub_cancel] using h
  have hn : a.floor < 0 := a.floor_le.trans_lt (neg_lt_zero.mpr (mon_pos _))
  exact ⟨-a.floor, (IntK.floor a).neg, neg_pos.mpr hn, ha.neg⟩

variable [Request] [Design] [Block] [Loom]

private theorem phase_floor (p : Phase) :
    ∃ q : Phase, (∀ i j, IntK (q i j)) ∧ Price 0 (q - p) := by
  have H (i : Site) (j : Clr) :
      Reads (p i j) (rep p (↑(round (rep i))) j) :=
    Reads.rep p (round_reads i.int (Reads.rep i)) j
  choose q hread hint hprice using fun i j => rep_floor (H i j)
  refine ⟨⟨q, ?_⟩, hint, hprice⟩
  refine ⟨fun x j => ↑⌊rep p (↑(round x)) j⌋, fun _i _ _x hx j => ?_⟩
  apply (hread _i j).congr
  exact ((Site.eq_ev (Reads.rep _i) hx).mp rfl).mono fun h =>
    congrArg (fun n : ℤ => (↑⌊rep p (↑n) j⌋ : ℝ)) h

/-- Round the actual speed; keep `d0`. -/
private theorem round_actual
    (σ : Speed) (hz : ∀ j, j ≠ 2 → σ.Ω j = 0)
    (hb : 0 < (s 800 : ℝ) * (s 220 : ℝ)) :
    ∃ D τ, Timing τ D ∧ τ.d0 = σ.d0 ∧
      Price ((s 800 : ℝ) * (s 220 : ℝ)) (τ - σ) := by
  let b := (s 800 : ℝ) * (s 220 : ℝ)
  obtain ⟨d, hd, hpos, hprice⟩ := mk_denominator (b := -b) (neg_lt_zero.mpr hb)
  have hhalf : 2 * d / 2 = d := mul_div_cancel_left₀ d (by norm_num)
  obtain ⟨q, hq, hqp⟩ := phase_floor (d • σ.ν)
  let u j := (d * σ.Ω j).floor
  have huo (j) (hj : j ≠ 2) : u j = 0 := by
    dsimp only [u]
    rw [hz j hj, mul_zero]
    exact le_antisymm (K.floor_le _) (IntK.zero.le_floor_iff.mpr le_rfl)
  let τ : Speed := ⟨σ.d0, d⁻¹ • u, d⁻¹ • q⟩
  have htwo : ExactPrice 0 (2 : K) :=
    ⟨.ofNat 2, ExactPrice.one.low.of_abs_le (by norm_num)⟩
  have hn := hprice.ne_zero
  have hu : Price 0 (u - d • σ.Ω) := fun _ => price_floor
  refine ⟨2 * d, τ, ⟨hhalf.symm ▸ hd, mul_pos (by norm_num) hpos, ?_, ?_, ?_, ?_⟩,
    rfl, Speed.price_iff.mpr ⟨by simp only [Speed.d0_sub, τ, sub_self, Price.zero], ?_, ?_⟩⟩
  · simpa only [zero_add] using htwo.mul hprice
  · intro i j
    rw [hhalf]
    change IntK (d * (d⁻¹ * q i j))
    rw [mul_inv_cancel_left₀ hn]
    exact hq i j
  · intro j hj
    exact mul_eq_zero_of_right _ (huo j hj)
  · rw [hhalf]
    change IntK (d * (d⁻¹ * u 2))
    rw [mul_inv_cancel_left₀ hn]
    exact IntK.floor _
  · simpa only [neg_neg, add_zero, smul_sub, inv_smul_smul₀ hn]
      using! hprice.inv.price.smul hu
  · simpa only [neg_neg, add_zero, smul_sub, inv_smul_smul₀ hn]
      using! hprice.inv.price.smul hqp

/-! ## Retuning exactly -/

section
variable [Loft] [Lit] [Vapor] [Through]
variable [GradeLaw] [ClockNear] [LoftLaws] [HullLaw] [RawAD]

private theorem schedule_shift (δ : Speed)
    (hd : δ.d0 = 0) (hz : ∀ j, j ≠ 2 → δ.Ω j = 0)
    (hp : Price schedulePrice δ) :
    ∃ d, schedule schedulePrice d ∧ goal d = goal 0 + δ := by
  let a := δ.Ω 2 / Lit.x.rate
  let b (i) := Lit.x.u i • δ.ν i
  let d : Adjust := (a,b)
  have hu : Lifts Lit.x.u :=
    LiftsOn.mul (.const (Lit.x.Δ * mon Vv)) LoftLaws.beta_lifts
  obtain ⟨-,pΩ,pν⟩ := Speed.price_iff.mp hp
  have h := lit_ledger
  have hpay : schedule schedulePrice d :=
    ⟨⟨((pΩ 2).div h.rate.low).mono (by price []),
      fun i => ((h.scales i).smul (pν i)).mono (by price [])⟩, hu.smul δ.ν.lifts⟩
  refine ⟨d, hpay, Speed.ext ?_ ?_ (Phase.ext fun i => ?_)⟩
  · rw [Speed.d0_add, hd, add_zero, goal_d0, goal_d0]
  · rw [Speed.Ω_add, goal_Ω, goal_Ω, Prod.fst_zero, add_zero, add_mul, add_smul]
    congr 1
    change (a * Lit.x.rate) • axisZ = _
    rw [show a * Lit.x.rate = _ from div_mul_cancel₀ _ h.rate.ne_zero]
    funext j
    rw [Pi.smul_apply, smul_eq_mul, axisZ]
    by_cases hj : j = 2
    · rw [hj, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hj, mul_zero, hz j hj]
  · have hd' := hpay.mono (show span ≤ schedulePrice by price [])
    rw [Speed.ν_add, Phase.add_apply, goal_ν hd', goal_ν .zero, Prod.snd_zero, Pi.zero_apply,
      add_zero, smul_add]
    exact congrArg (_ + ·) (inv_smul_smul₀ (h.u_pos i).ne' _)

private theorem retune :
    ∃ d D, schedule schedulePrice d ∧ Timing (goal d).actual D := by
  let a := mon (s 600) / K.pi
  have ha : ExactPrice (s 600) a := by
    simpa only [sub_zero] using (ExactPrice.mon _).div ExactPrice.pi_const
  let σ := a • goal 0
  have hz (j) (hj : j ≠ 2) : σ.Ω j = 0 := by
    rw [show σ = a • goal 0 from rfl, Speed.Ω_smul, goal_Ω, Pi.smul_apply, Pi.smul_apply,
      axisZ, Pi.single_eq_of_ne hj, smul_zero, smul_zero]
  obtain ⟨D, τ, t, hd, hp⟩ := round_actual σ hz (by price [])
  let δ := a⁻¹ • (τ - σ)
  have hd' : δ.d0 = 0 := by simp only [δ, Speed.d0_smul, Speed.d0_sub, hd, sub_self, smul_zero]
  have hz' (j) (hj : j ≠ 2) : δ.Ω j = 0 := by
    simp only [δ, Speed.Ω_smul, Speed.Ω_sub, Pi.smul_apply, Pi.sub_apply, t.axial j hj, hz j hj,
      sub_self, smul_zero]
  obtain ⟨d, h, e⟩ := schedule_shift δ hd' hz' ((ha.inv.price.smul hp).mono (by price []))
  have e' : (goal d).actual = τ := by
    rw [e]
    change a • (_ + a⁻¹ • _) = _
    rw [smul_add, smul_inv_smul₀ ha.ne_zero]
    exact add_sub_cancel _ _
  exact ⟨_,_,h,e' ▸ t⟩

end

/-! ## Solves at rounded increments -/

open Screen

omit [Block] [Loom] in
theorem progression : Room.round.hi ≤ Room.pay.lo := by
  simp only [Room.hi, Room.lo]
  price []

variable [Loft] [Lit] [Vapor]
  [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon] [Bells]

/-- Result at the rounded station, including ability to pay a load at
the fixed speeds. In divided variables. -/
class Rounded where
  d : Adjust
  x : Ticket
  D : K
  patch : TightPatch false Room.round.hi d x
  cone : x - base ∈ Ticket.Cone .round
  station : power d x = 0
  timing : Timing (hold d x).actual D
  pay {p b} : startPrice ≤ p →
    Bank.Fits Loft.tray true Room.pay.lo b → Price p b →
    Bank.Covers (hold d x).grid (hold d x).actual.Ω x.lam b x.X →
    ∃ y, TightPatch true Room.pay.hi d y ∧ y - x ∈ Ticket.Cone .pay ∧
      Price (p - c 70) (y - x) ∧
      (hold d y).actual = (hold d x).actual ∧
      Price (2*p - c 126) (power d y - b)

variable [Through] [Turn] [Wish] [Tide] [Keys] [Cleared]
variable [ClockNear] [ModelLaw] [LocalRank] [MomentSolve] [BellsOK] [GradeLaw] [Tuned]
variable [BeaconOK] [LitSuccess] [LoftLaws] [TurnLaw] [MomentLaw] [RawAD] [HullLaw]
  [HullBridge] [ColumnLaw] [FitTheory] [Degree.DivisionTheory] [Degree.PairTheory]
  [ArcTheory] [SiteTheory] [IntegrationTheory]

theorem exists_rounded : Nonempty Rounded := by
  obtain ⟨d,D,hd,ht⟩ := retune
  have hs := stable

  -- Solve once to lock in the speed.
  have hz : TightPatch false Room.round.lo d base :=
    patch_base useRoom.round.lo (hd.mono (by price []))
  obtain ⟨x,hx,he,hk,_⟩ := hs.solve .round hd hz le_rfl (y := 0)
    (by rw [sub_zero]; exact hs.initial hz.tier hd)
  have ha : (hold d x).actual = (goal d).actual :=
    congrArg Speed.actual (meet_speed (b := 0) hx.micro he)

  refine ⟨d, x, D, hx, hk, meet_zero hx.micro he, ha.symm ▸ ht, ?_⟩
  intro p b hs' hb hp hc

  -- Start the pay solve from x.
  have hx₁ : TightPatch true Room.pay.lo d x :=
    hx.extend useRoom.pay.lo bot_le progression
  have hw : Loss.wallet true Room.pay.lo p (load b) :=
    (Loss.wallet_iff hx₁.tier.acre).mpr ⟨⟨hb,.zero,.zero⟩, Loss.price_iff.mpr ⟨hp,.zero,.zero,.zero⟩⟩
  obtain ⟨y,hy,hf,hk',hq⟩ := hs.solve .pay hd hx₁ hs' (y := load b)
    (by rw [he, zero_sub]; exact hw.neg)

  -- Meet the load to doubled precision.
  have hle := Room.pay.space.2.1.le
  have hx₂ := hx₁.micro.macro_patch.extend hy.tier le_rfl hle
  have hi := test_after hx₂ hy.micro.macro_patch hq (hb.mono hle) hp (test_actual hc)
  exact ⟨y,hy,hk',hq,
    (congrArg Speed.actual (meet_speed hy.micro hf)).trans ha.symm,
    (meet hy.micro hf hi).mono (by price [])⟩

@[instance_reducible, expose] def makeRounded : Rounded :=
  Classical.choice exists_rounded

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Staging.makeRounded

end

/-!
# Returning to physical waves

Reflecting proof. Cf. ADS `iprice`, `pumps`.

We have solved the divided system. Start with `Rounded`:
station and ability to pay, with the speed locked. Here:

* Package the prepayment family (`Dress`, `Draw`). In particular
  provide the width book and the launch cut.
* `Mint`: pay a divided bill, but finish in the physical system.
  The activation can show up at square-root order; on the payment
  reserves. Also supply the twist (phase shift) for reversing that
  amplitude.

The cone correction means that as far as amplitudes are concerned,
we have *only* to turn some dormant satellites on, with no
modification of occupied amplitudes at all.
-/

section
open Screen ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-! ## Sign changes

To reverse amplitude on new satellites, select an internal
binary mask containing their support and disjoint from that of
the old amplitudes. No need for an internal test for "nonzero in K".
-/

section
open Ultra

omit [Loom] in
private theorem pick_mask {a b : K} {x y : Hy ℝ} (hx : Reads a x) (hy : Reads b y)
    (hd : a = 0 ∨ b = 0) :
    ∃ t : K, Reads t (if |y| ≤ |x| then 0 else Real.pi) ∧
      ((t = 0 ∧ b = 0) ∨ (t = K.pi ∧ a = 0)) := by
  by_cases h : Ev (|y| ≤ |x|)
  · refine ⟨0, Reads.zero.congr (h.mono fun g => (ite_eq_left g).symm), .inl ⟨rfl, ?_⟩⟩
    rcases hd with g | g
    · simpa only [g, abs_zero, abs_nonpos_iff] using hy.abs.le hx.abs h
    · exact g
  · have hn := ev_not.mpr h
    refine ⟨K.pi, Reads.pi_const.congr (hn.mono fun g => (ite_eq_right g).symm), .inr ⟨rfl, ?_⟩⟩
    rcases hd with g | g
    · exact g
    · simpa only [g, abs_zero, abs_nonpos_iff] using
        hx.abs.le hy.abs (hn.mono fun f => (not_le.mp f).le)

private theorem twist_mask {a b : Dial} (ha : Lifts a) (hb : Lifts b)
    (hd : ∀ i, a i = 0 ∨ b i = 0) :
    ∃ φ : Phase, ∀ t : K, Twist φ (a + t • b) (a - t • b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hr (i : Site) : Reads i (↑(round (rep i))) :=
    round_reads i.int (Reads.rep i)
  choose m hm hg using fun i => pick_mask
    (hx (Set.mem_univ i) (hr i)) (hy (Set.mem_univ i) (hr i)) (hd i)
  have hl : Lifts m := by
    refine ⟨fun u => if |y (round u)| ≤ |x (round u)| then 0 else Real.pi, fun i _ u hu => ?_⟩
    apply (hm i).congr
    exact ((Site.eq_ev (Reads.rep i) hu).mp rfl).mono fun h =>
      congrArg (fun n : ℤ => if |y n| ≤ |x n| then 0 else Real.pi) h

  have hp : Lifts (fun i j => if j = (0 : Clr) then m i else 0) := by
    refine .pi fun j => ?_
    by_cases h : j = 0
    · simpa only [ite_eq_left h] using hl
    · simp only [ite_eq_right h]
      exact .const _
  refine ⟨⟨_,hp⟩, fun t => ⟨fun _ _ h => ite_eq_right h, fun i => .inr ?_⟩⟩
  simp only [↓reduceIte]
  rcases hg i with ⟨e,h⟩ | ⟨e,h⟩
  · exact .inl ⟨e, by simp [h]⟩
  · exact .inr ⟨e, by simp [h]⟩

end

private theorem twist_inflate {φ : Phase} {z z'} (ht : Twist φ z z')
    {v : Boat} (hv : Bank.Plain v.x) :
    (v.inflate z).phase φ = v.inflate z' := by
  refine Boat.ext rfl rfl ?_
  funext i w
  change KC.phase (φ i ⬝ᵥ w) • ((z i ^ satDeg w) • v.x i w) = _ • v.x i w
  by_cases h : v.x i w = 0
  · rw [h, smul_zero, smul_zero, smul_zero]
  have hw := ((hv.site i).short h).int
  funext x j
  change KC.phase _ * ((z i ^ satDeg w) • v.x i w x j) = (z' i ^ satDeg w) • v.x i w x j
  rw [KC.smul_def, KC.smul_def, ← mul_assoc, ht.phase_pow i hw]

/-! ## Widths -/

variable [Loft]

@[expose] def width (i : Site) : ℝ :=
  sInf {p | Room.pay.lo ≤ p ∧ (Loft.tray i).Fits p}

section
variable [LoftLaws]

private theorem width_spec (i : Site) (p) (hp : Room.pay.lo ≤ p) :
    (Loft.tray i).Fits p ↔ width i ≤ p := by
  let S := {p | Room.pay.lo ≤ p ∧ (Loft.tray i).Fits p}
  have hu := (LoftLaws.valid i).fits
  have hs : S.Nonempty := ⟨_,useRoom.pay.lo.2,hu⟩
  constructor
  · intro h
    exact csInf_le (s := S) ⟨_,fun _ g => g.1⟩ ⟨hp,h⟩
  · intro h
    refine ⟨fun hi => Price.close fun r hr => ?_,hu.lower⟩
    have hr' : sInf S < -r / 2 := lt_of_le_of_lt h (by linarith only [hr])
    obtain ⟨q,hq,hl⟩ := exists_lt_of_csInf_lt hs hr'
    exact (hq.2.upper hi).mono (by linarith only [hl])

private theorem width_le (i) : width i ≤ 1 + a₁ :=
  (width_spec _ _ useRoom.pay.lo.2).mp (LoftLaws.valid i).fits

private theorem trim_top : Loft.tray.trim (1 + a₁) = Loft.tray := by
  funext i
  simp only [Tray.trim, Canopy.trim, ite_eq_left (LoftLaws.valid i).fits]

end

/-! ## Occupation after a cone correction -/

open Degree (root sq_root)

omit [Loft] in
private theorem amp_price {z} (hz : z ∈ ampPool) : Price 0 z :=
  hz.price.mono (by price [])

section
variable {x y : Ticket} {room : Room}

private theorem cone_eq (hk : y - x ∈ Ticket.Cone room)
    (i) (hi : Loft.room i ≠ some room) :
    y.lam i = x.lam i :=
  sub_eq_zero.mp ((hk i).2 hi)

private theorem cone_nonneg (hk : y - x ∈ Ticket.Cone room)
    (hx : 0 ≤ x.lam) : 0 ≤ y.lam :=
  fun i => (hx i).trans (sub_nonneg.mp (hk i).1)

private theorem cone_amp (hk : y - x ∈ Ticket.Cone room)
    (hx : ∀ i, Loft.room i = some room → x.lam i = 0)
    {p} (hp : Price p (y - x)) :
    Price (p / 2) (root y.lam - root x.lam) ∧
    ∀ i, (root x.lam) i = 0 ∨ (root y.lam - root x.lam) i = 0 := by
  constructor
  · intro i
    change Price _ ((y.lam i).sqrt - (x.lam i).sqrt)
    have h : Price p (y.lam i - x.lam i) := Ticket.eye_lam.price hp i
    by_cases hi : Loft.room i = some room
    · rw [hx i hi, sub_zero] at h
      rw [hx i hi, K.sqrt_zero, sub_zero]
      exact h.sqrt
    · rw [cone_eq hk _ hi, sub_self]
      exact .zero
  · intro i
    by_cases hi : Loft.room i = some room
    · left; simp only [Degree.root, hx i hi, K.sqrt_zero]
    · right; simp only [Pi.sub_apply, Degree.root, cone_eq hk _ hi, sub_self]

end

/-! ## The family -/

variable [Lit] [Vapor] [OptNorm] [SecNorm] [Tidy] [Portal] [Beacon] [Bells]
variable [Rounded]

open Rounded (x)

@[expose] def post : Boat := hold Rounded.d x
@[expose] def command : Helm := Bells.helm x.ctrl
@[expose] def beaconGlass : WGeo.Glass :=
  WGeo.glass Lit.x.boat.actual.ν Lit.x.boat.reg

/-- Data for the family, including fixed cut from the lit station. -/
@[instance_reducible, expose] def makeDraw : Draw where
  plan p := post.grid.plan (Loft.tray.trim p) false p (.base post.grid)
  target z := (post.inflate z).target
  marks := Bells.marks
  χ := command.effective
  cut := beaconGlass.cut .plus

attribute [local instance] makeDraw

/-- Family: inflate with the indicated dial, then screened filling. -/
@[instance_reducible, expose] def makeDress : Dress where
  z₀ := root x.lam
  width := width
  g z := grow Beacon.pilot Draw.topPlan.s post.actual
    (Draw.target z) (some Draw.marks) Draw.χ
  speed := post.actual
  D := Rounded.D

attribute [local instance] makeDress

section
omit [Rounded] [Bells]
variable [Through] [Turn] [Wish] [Cleared] [LitSuccess]

private theorem lit_port {r} (hr : TierOK r) :
    Lit.x.boat.Port (Loft.tray.trim r) false r :=
  (LitSuccess.profile.admit _ hr.1 (acres_tier hr.acre).2).toPort

/-- The sensor condition at the lit station: we can use one cut. -/
private theorem beacon_cut (σ n) :
    beaconGlass.cut σ n = beaconGlass.cut .plus n := by
  have he : (beaconGlass.cut .plus n - beaconGlass.cut .minus n) / mon (s 600) = 0 :=
    congrFun LitSuccess.profile.sensor n
  have h := sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (mon_pos _).ne')
  cases σ
  · exact rfl
  · exact h.symm

end

variable {z : Dial}

private theorem dial_nonneg : 0 ≤ Dress.z₀ := fun _ => K.sqrt_nonneg _

variable [HullLaw] [Through] [RawAD] [ClockNear] [GradeLaw]

private theorem dial_amp : Dress.z₀ ∈ ampPool :=
  Rounded.patch.micro.macro_patch.occ.root

private theorem vol_amp (hz : Vol z) : z ∈ ampPool :=
  ⟨hz.lifts, sub_add_cancel z Dress.z₀ ▸ (hz.near.high (by price [])).add dial_amp.high⟩

variable [LoftLaws]

theorem makeDressBasic : DressBasic where
  timing := Rounded.timing
  vol := ⟨dial_amp.lifts, by rw [sub_self]; exact .zero⟩
  tier :=
    ⟨le_rfl, useRoom.pay.lo.2, fun i h => by
      have e : x.lam i = 0 := by
        by_contra hn
        exact h.not_ge ((width_spec i _ le_rfl).mp
          ((Rounded.patch.micro.macro_patch.stays i hn).mono progression))
      change (x.lam i).sqrt = 0
      rw [e, K.sqrt_zero]⟩
  width := width_le

attribute [local instance] makeDressBasic

private theorem deck : post.Deck Loft.tray false Room.round.hi :=
  Rounded.patch.micro.macro_patch.deck

omit [LoftLaws] in
private theorem present (i) : post.grid.u i ≠ 0 :=
  (Rounded.patch.micro.macro_patch.near.ledger.u_pos i).ne'

private theorem port [FitTheory] (hz : Vol z) :
    (post.inflate z).Port (Loft.tray.trim (1 + a₁)) false (1 + a₁) :=
  deck.port (vol_amp hz) useRoom.round.hi.2 (acres_tier top_mem_acres).2
    (fun i _ => (LoftLaws.valid i).fits)

/-! ## The family of wall targets -/

section
variable [FitTheory] [LoadTheory] [Echo.Box.MotionTheory]

private theorem target_arc {z} (hz : FullLine z) :
    Arc (fun t => Draw.target (z t)) :=
  (Arc.const amp).gsmul
    ((port (hz.vol _ zero_mem_delta)).base.valid.load.arc_send
      (fun t h => (port (hz.vol t h)).toMatchGrid)
      (Bank.arc_inflate hz.arc (.const _)))

private theorem target_near (hz : Vol z) :
    Price (s 830) (Draw.target z - Draw.target Dress.z₀) := by
  have hv := port hz
  have hw := port DressBasic.vol
  have h := hv.base.valid.load
  have hp := Bank.price_inflate_sub (amp_price (vol_amp hz)) (amp_price dial_amp)
    hz.near deck.x_price
  have hd := exact_amp.price.smul (h.send_price (hv.toMatchGrid.sub hw.toMatchGrid) hp)
  rw [h.send_sub hv.toMatchGrid hw.toMatchGrid, smul_sub] at hd
  exact hd.mono (by price [])

end

private theorem target_twist [FitTheory] [HubTheory] {z' φ}
    (hz : Vol z) (ht : Twist φ z z') (θ) :
    Draw.target z' θ = Draw.target z (θ + φ) := by
  change (post.inflate z').target _ = _
  rw [← twist_inflate ht deck.plain]
  exact ((HubTheory.phase (port hz) φ).target rfl).symm

/-! ## Closeness to the lit station -/

variable [Turn] [Wish] [Cleared] [LitSuccess]

section
omit [HullLaw] [RawAD] [ClockNear] [GradeLaw] [LoftLaws]

omit [Bells] [Rounded] in
private theorem base_vacant {room} (hr : useRoom room) (i)
    (hi : Loft.room i = some room) : base.lam i = 0 := by
  by_contra hn
  have h := lit_eq.support i hn
  rw [hi] at h
  rcases hr with rfl | rfl <;> rcases h with h | h <;> contradiction

private theorem vacant (i) (hi : Loft.room i = some .pay) :
    x.lam i = 0 :=
  (cone_eq Rounded.cone i (by rw [hi]; nofun)).trans (base_vacant .pay i hi)

private theorem lam_nonneg : 0 ≤ x.lam :=
  cone_nonneg Rounded.cone lit_eq.lam

private theorem dial_sq : Dress.z₀ ^ 2 = x.lam :=
  sq_root lam_nonneg

private theorem dial_near : Price (tightPrice / 2) (Dress.z₀ - Lit.x.z) :=
  (cone_amp Rounded.cone (base_vacant .round) Rounded.patch.ticket.price).1

end

variable [ArcTheory]

private theorem near (hz : Vol z) : (post.inflate z).Near Lit.x.boat (30 * life) := by
  have hd : post.Near Lit.x.day (30 * life) :=
    near_mono (Rounded.patch.day_near (by price [])) (by price [])
  have h : Price 0 Lit.x.z :=
    amp_price (lit_safe (e := false) .second).near.amp
  have hp : Price (tightPrice / 2) (z - Lit.x.z) :=
    (hz.near.mono (by price [])).sub_trans dial_near
  have h₁ := Bank.price_inflate_sub (amp_price (vol_amp hz)) h hp deck.x_price
  exact ⟨hd.q, hd.u, hd.speed,
    (h₁.mono (by price [])).sub_trans (hd.inflate h).x⟩

theorem makeDrawNear [FitTheory] : DrawNear where
  boat :=
    ⟨post.inflate Dress.z₀, rfl, rfl, port DressBasic.vol, near_mono (near DressBasic.vol) (by price [])⟩

private theorem glass_near [FitTheory] [HubTheory] [Wave.LensTheory] [WGeo.SensorTheory]
    (hz : Vol z) :
    WGeo.Sensor.Near (30 * life - c 137 - c 160) (Draw.glass z) beaconGlass := by
  have h := near hz
  have hp := port hz
  have hq := lit_port .top
  refine WGeo.SensorTheory.lip hp.chord.good hq.chord.good ?_ (HubTheory.reg_close hp hq (by price []) h)
  change Price _ ((post.inflate z).actual - Lit.x.boat.actual)
  rw [Boat.actual, Boat.actual, Speed.actual, Speed.actual, ← smul_sub]
  exact (((ExactPrice.mon _).div ExactPrice.pi_const).price.smul h.speed).mono (by price [])

/-! ## Permission and properties -/

variable [Tide] [Keys] [BellsOK]

section
omit [Turn] [Wish] [Cleared] [LitSuccess]

private theorem divide : post.Divide command Loft.tray false Room.round.hi :=
  Rounded.patch.micro.rung.divide

private theorem stock {p} (hz : Vol z) (ht : DialTier p z) :
    (post.inflate z).Admit command (Loft.tray.trim p) false p :=
  divide.admit (vol_amp hz) (progression.trans ht.lo)
    (ht.hi.trans (acres_tier top_mem_acres).2)
    (fun i hi => (width_spec i p ht.lo).mpr (not_lt.mp (fun h => hi (ht.zero i h))))

end

private theorem packet_zero [Degree.DivisionTheory] :
    (post.inflate Dress.z₀).G command = 0 := by
  have he : post.divG command x.lam = 0 := Rounded.station
  rw [divide.inflate dial_amp, dial_sq, he]
  exact Bank.inflate_zero _

variable [FitTheory]

private theorem shine (hz : Vol z) :
    Bells.Shine (post.inflate z) :=
  BellsOK.shine (port hz) (near_mono (near hz) (by price []))

theorem makeDrawOK [HubTheory] [LoadTheory] [Echo.Box.MotionTheory]
    [Degree.DivisionTheory] [Wave.LensTheory] [WGeo.SensorTheory] :
    DrawOK where
  eq_grow _ := rfl
  enabled hz ht :=
    have h := stock hz ht
    h.enable h.toPort.base rfl
  stationary :=
    have h := stock DressBasic.vol DressBasic.tier
    HubTheory.drive_zero h h.toPort.base packet_zero
  plan_ext _ := rfl
  plan_s _ := rfl
  plan_p _ := rfl
  plan_u _ := present 0
  plan_q _ := deck.start
  twist hz _ := target_twist hz
  near := target_near
  arc := target_arc
  Q_near hz := (shine hz).pose_near
  electric := (shine DressBasic.vol).electric
  cut_even :=
    (WGeo.SensorTheory.nice (lit_port useRoom.pay.lo).chord).cut_even .plus
  cut_reg :=
    (WGeo.SensorTheory.nice (lit_port useRoom.pay.lo).chord).cut .plus
  cut_near hz σ n := by
    change Price _ (_ - beaconGlass.cut .plus n)
    rw [← beacon_cut σ n]
    exact ((glass_near hz).cut σ n).mono (by price [])
  face_near hz σ θ χ n hχ :=
    have ht : χ ∈ WGeo.Sensor.tube := subset_kThick hχ
    (((glass_near hz).face σ θ χ n ht).sub_trans
      ((glass_near DressBasic.vol).face σ θ χ n ht).sub_symm).mono (by price [])

/-! ## Paying the divided bill -/

omit [Turn] [Wish] [Cleared] [LitSuccess] in
private theorem coin : Coin Loft.tray post where
  fits := width_spec
  nonneg := dial_nonneg
  price := amp_price dial_amp
  present := present
  plain := deck.plain
  plan _ := rfl
  speed := rfl
  target _ := rfl
  stock := ⟨Bells.signal x.ctrl, rfl, fun _ _ => stock⟩

theorem makeMint [Degree.DivisionTheory] : Mint := by
  refine ⟨Loft.tray, post, coin, fun T hT b hb hp hc => ?_⟩

  -- Pay in divided variables.
  rw [dial_sq] at hc
  obtain ⟨y,hy,hk,hq,he,hr⟩ := Rounded.pay (by price [hT]) hb.neg hp.neg hc.neg

  -- Go back to amplitudes.
  let z := root y.lam
  have hs : z^2 = y.lam := sq_root (cone_nonneg hk lam_nonneg)
  have m := hy.micro.macro_patch
  have hz : z ∈ ampPool := m.occ.root
  obtain ⟨hd,ha⟩ := cone_amp hk vacant hq
  refine ⟨z,hz.lifts,hd.mono (by price []),
    twist_mask dial_amp.lifts (hz.lifts.sub dial_amp.lifts) ha, ?_⟩

  -- Paid state. After inflation and comparison to the dial setting
  -- the state correction is again at the load scale.
  have g := hy.micro.rung.divide
  refine ⟨Bells.signal y.ctrl, (hold Rounded.d y).inflate z, ?_, he, ?_, ?_, ?_⟩
  · have hw := g.admit hz hy.tier.2 (acres_tier top_mem_acres).2
      (fun i _ => (LoftLaws.valid i).fits)
    rw [trim_top] at hw
    exact hw
  · have hx := Rounded.patch.micro.macro_patch.extend (e' := true) m.tier bot_le
      (progression.trans Room.pay.space.2.1.le)
    exact (near_mono (m.hold_near hx (by rw [sub_self]; exact .zero) hq)
      (by price [])).inflate (amp_price hz)
  · change Price _ (controlFactor • Bells.signal y.ctrl - controlFactor • Bells.signal x.ctrl)
    rw [← smul_sub]
    have hl := BellsOK.signal_lip hy.fits.ctrl Rounded.patch.fits.ctrl (Ticket.price_iff.mp hq).2.2.2
    exact (exact_controlFactor.price.smul hl).mono (by price [])
  · change Price _ (Boat.G _ (Bells.helm y.ctrl) + _)
    rw [g.inflate hz, hs, ← Bank.inflate_add]
    rw [sub_neg_eq_add] at hr
    exact (Bank.price_inflate (amp_price hz) hr).mono (by price [])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Pr.Staging.makeDraw SmoothBranching.ADS.Wave.Pr.Staging.makeDress
  SmoothBranching.ADS.Wave.Pr.Staging.makeDressBasic SmoothBranching.ADS.Wave.Pr.Staging.makeDrawNear
  SmoothBranching.ADS.Wave.Pr.Staging.makeDrawOK SmoothBranching.ADS.Wave.Pr.Staging.makeMint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Staging

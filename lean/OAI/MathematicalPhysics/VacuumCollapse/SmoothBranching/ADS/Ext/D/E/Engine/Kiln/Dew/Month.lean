module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.DewAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dew.Clearing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnChef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnCollierAPI

/-!
# Clearing each Star reserve at cutting age

F.D8–10. We compare a macro solve (with the primary inputs
at pilot) and a wall solve (with raw reserve seeds). These
are calibrated through proper squarefree slots; at top order
we predict agreement on the pertinent outputs via mixed response
transfer (`Dew.Clearing`). Namely:

* the optical effect of the Star packet agrees with the macro prediction;
* its E-zero density cancels.

No harmonic assumptions on other top-order outputs; these can
actually change in the re-solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dew

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Raw Place Aurora Butterfly Finset
open scoped ArrayFast

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom] {b : Book}

section Single

variable (o : Office b) (s : Show o.toJar) (t : Ret)

local notation "h" => o.house s Season.warm

/-- The one-solve interface we use. -/
structure Leg : Prop where
  heat : Thermal o s .warm t
  sound : o.rig.Sound
  place : o.rig.Place .bare o.ether (o.space s .warm) t

namespace Leg

variable {o s t} (L : Leg o s t)
  {σ : Type} [Fintype σ] {u : Packet b.page} {v : σ → Packet b.page}

theorem split_eq (hu : (h).Wave u) :
    u.split = (0, u) :=
  Prod.ext (funext hu.mean)
    (funext fun _ => Clock.osc_of_mean_zero (hu.mean _))

theorem spill_eq (hu : (h).Wave u) :
    u.spill o.oracle.venue = (o.oracle.venue, u) := by
  simp only [Packet.spill, split_eq hu, add_zero]

omit [Socket] in
theorem spill_zero :
    Packet.spill o.oracle.venue (0 : Packet b.page) = (o.oracle.venue, 0) := by
  simp [Packet.spill, Packet.split_zero]

theorem dial (hv : ∀ i, (h).Wave (v i)) (t : Ret)
    (g : Output (Fin (G.dim b.page)) → KC) (I) :
    measure o.rig t v g I =
      variation (g ∘ o.rig.solve t .bare)
        ((0 : Packet b.page).spill o.oracle.venue) (fun i => (v i).split) I := by
  rw [measure, variation_eq_mixed, variation_eq_mixed, spill_zero]
  congr 1
  funext z
  simp only [Function.comp_apply, shot]
  apply congrArg (g ∘ o.rig.solve t .bare)
  apply Prod.ext <;> simp [affine_eq, split_eq (hv _), Prod.fst_sum, Prod.snd_sum]

theorem dial_F (hv : ∀ i, (h).Wave (v i)) (t : Ret) (I a z j k) :
    measure o.rig t v (fun Y => Y.F a z j k) I =
      (mold o.rig t 0 v I).F a z j k :=
  dial hv t _ I

theorem dial_arrow (hv : ∀ i, (h).Wave (v i)) (t : Ret) (I x p i) :
    measure o.rig t v (fun Y => arrow b Y.J x p i) I =
      ticketRet o t 0 v I x p i :=
  dial hv t _ I

include L

theorem work : Work o.rig o.ether (o.space s .warm) t where
  sound := L.sound
  place := L.place
  lit := L.heat.lit
  venue := by
    have e := L.heat.paid L.heat.zero
    rw [spill_zero] at e
    exact e.metric

theorem met {p} (hw : (h).Wave u) (hp : Price p u) : MetB h u :=
  ⟨L.heat.wave_met hw, p, hp⟩

variable [Axis.Theory]

theorem paid (hu : (L.work.shop b.f).Small u) : Kindling b h u :=
  ⟨L.heat.wave_met hu.1, hu.2⟩

theorem pours (hu : (L.work.shop b.f).Small u) :
    shot o.rig t u = pour o.rig t u := by
  have hw : (h).Wave u := hu.1
  rw [pour, spill_eq hw]
  rfl

theorem steady {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Module KC A]
    {spec : TabSpec A} {f : Output (Fin (G.dim b.page)) → A} {j}
    (C : Calorie b h spec (fun u => f (pour o.rig t u)) j) :
    (L.work.shop b.f).Steady (fun u => f (shot o.rig t u)) where
  arc ha hm :=
    (C.arc (fun x hx => L.paid (hm x hx)) ha).congr
      (fun x hx => congrArg f (L.pours (hm x hx)).symm)
  lip hx hy hp := by
    rw [L.pours hx, L.pours hy]
    exact C.lip (L.paid hx) (L.paid hy) hp
  bd hx := by
    rw [L.pours hx]
    exact C.price (L.paid hx)

theorem reads
    {f : Output (Fin (G.dim b.page)) → Packet b.page} {j}
    (C : Calorie b h packetSpec (fun u => f (pour o.rig t u)) j) (a z l k) :
    Reads L.work b.f (fun Y => f Y a z l k) :=
  let e := L.steady C
  ⟨fun ha hm => e.arc ha hm a z l k,
    fun hx hy hp => e.lip hx hy hp a z l k, fun hx => e.bd hx a z l k⟩

theorem reads_arrow (x) {p} (hp : Walk b p) (i) :
    Reads L.work b.f (fun Y => arrow b Y.J x p i) :=
  L.steady (f := fun Y => arrow b Y.J x p i) (L.heat.arrow x hp i)

theorem console : Console L.work b.f where
  paid hu := by
    have e := L.heat.paid (L.paid hu)
    rw [spill_eq (show (h).Wave _ from hu.1)] at e
    exact e
  y := L.reads L.heat.y
  F := L.reads L.heat.F

theorem sampled {p} (hw : ∀ i, (h).Wave (v i)) (hp : Price p v) :
    Sampled L.work b.f p v
      (fun I => (mold o.rig t 0 v I).y) (fun I => (mold o.rig t 0 v I).F) :=
  let ok I := L.heat.mold L.heat.zero (fun i => L.met (hw i) (hp i)) I
  { mem := hw
    price := hp
    yAt := fun I a z j k => (dial hw t (fun Y => Y.y a z j k) I).symm
    FAt := fun I a z j k => (dial_F hw t I a z j k).symm
    wave := fun I => (ok I).graded.y
    has := fun I => (ok I).graded.F }

omit L [Socket] [Axis.Theory] in
theorem tap (o : Office b) (t : Ret) (g : Output (Fin (G.dim b.page)) → KC)
    (u : Packet b.page) :
    difZ (g ∘ shot o.rig t) 0 u =
      measure o.rig t (fun _ : Unit => u) g univ := by
  rw [measure, show (univ : Finset Unit) = {()} from rfl, variation_singleton]

theorem quiet_arrow [ArcTheory] [BoilerTheory] [Avg.PassageTheory]
    {p} (hw : (h).Wave u) (hp : Price p u)
    {z} (hz : Walk b z) (x i) :
    difZ ((fun Y => arrow b Y.J x z i) ∘ shot o.rig t) 0 u = 0 := by
  let d := fun _ : Unit => u
  have hv i : (h).Wave (d i) := hw
  rw [tap, dial_arrow hv]
  rw [L.heat.ticket_zero (v := d) (fun _ => L.met hw hp) x hz]
  · rfl
  intro S _ hS v hvv _
  have : S = univ := by ext ⟨⟩; obtain ⟨⟨⟩, hm⟩ := hS; simp [hm]
  subst S
  have e := L.console.quiet hw hp (Sky.rest x) hvv
    (L.steady (f := fun Y => Y.J (Sky.rest x) v) (L.heat.J (Sky.rest x) hvv))
  change difZ ((fun Y => Y.J (Sky.rest x) v) ∘ shot o.rig t) 0 u = 0 at e
  rw [tap, dial hv] at e
  exact e

theorem quiet_mode [ClockTheory] [GraftTheory] [RawTheory] [AfterTheory]
    {p} (hw : (h).Wave u) (hp : Price p u)
    (a) {k} (hk : CartInt k) (hm : Clock.mode (u a) k = 0) :
    Clock.mode ((mold o.rig t 0 (fun _ : Unit => u) univ).F a) k = 0 := by
  have hf := L.heat.frozen L.heat.zero (L.met hw hp)
  obtain ⟨_, py⟩ := hf.bd
  have hz : center u = 0 := by
    funext a
    rw [center, hw.mean]
    rfl
  have eq := L.heat.frozen_zero hf
  rw [hz, zero_add] at eq
  exact L.work.mode_linearF hf.feedback eq py a hk (by rw [split_eq hw]; exact hm)

end Leg
end Single

/-! ## Comparing two transactions -/

omit [Size] [Socket] in
theorem lift {w} {F} (h : Fletch b w F) :
    LiftsOn (Function.uncurry (restJet F)) {z | Walk b z.2} :=
  h.lift.comp ((LiftsOn.id.fst.post lift_rest).pair LiftsOn.id.snd) (fun _ => id)

variable [ArcTheory] [Axis.Theory] [RawTheory] [ClockTheory] [GraftTheory]
  [AfterTheory] [BoilerTheory] [Avg.PassageTheory]

section Pair

variable {o : Office b} {s : Show o.toJar} {t t' : Ret}

theorem exchange {σ : Type} [Fintype σ] (hc : 1 < (univ : Finset σ).card)
    (M : Leg o s t) (W : Leg o s t')
    {v v' : σ → Packet b.page} {p}
    (hw : ∀ i, (o.house s .warm).Wave (v i)) (hp : Price p v)
    (hw' : ∀ i, (o.house s .warm).Wave (v' i)) (hp' : Price p v')
    (proper : ∀ I ≠ univ, I.Nonempty →
      let Y := mold o.rig t 0 v I
      (o.house s .warm).Feedback (o.rig.furnace t') (slot 0 v' I) Y.y Y.F)
    (top : ∀ a, ∀ ⦃k⦄, CartInt k → eh k = 0 →
      let Y := mold o.rig t 0 v univ
      Clock.mode (Y.y a) k = 0 ∧ Clock.mode (Y.F a) k = 0) :
    (∀ a, ∀ ⦃k⦄, CartInt k → eh k = 0 → Clock.mode ((mold o.rig t' 0 v' univ).F a) k = 0) ∧
    (∀ ⦃x⦄, Walk b x → ∀ z, ticketRet o t' 0 v' univ z x = ticketRet o t 0 v univ z x) ∧
    LiftsOn (Function.uncurry (ticketRet o t' 0 v' univ)) {z | Walk b z.2} := by
  let Y := mold o.rig t 0 v

  -- Identify calibration on proper slots, including the pilot.
  have ha : ∀ I ≠ univ, back o.rig t' (Y I).y (Y I).F = slot 0 v' I := by
    intro I hi
    apply back_eq_iff.mpr
    rcases I.eq_empty_or_nonempty with rfl | hI
    · have cal := (W.heat.pour W.heat.zero).feedback.fixed
      simpa only [Y, mold_empty, M.heat.nominal.y, W.heat.nominal.y, M.heat.nominal.F,
        W.heat.nominal.F, Packet.split_zero, slot_empty] using! cal
    exact (proper I hi hI).fixed

  -- Measurement transfer gives a linear defect at the top.
  have S := M.sampled hw hp
  have hy := S.wave univ
  have hf := S.has univ
  obtain ⟨py, pf⟩ := S.bound M.console univ
  let d := back o.rig t' (Y univ).y (Y univ).F
  have hd : (o.house s .warm).Wave d := W.work.wave_back hy hf
  have pd := W.work.price_back hy hf py pf
  have compare := fun {g} => S.transfer M.console W.console hc ha (g := g)
  refine ⟨?_, ?_, ?_⟩
  · -- Its E-zero sector is absent, so no response in these density modes.
    let Yd := mold o.rig t' 0 (fun _ : Unit => d) univ
    have e : (mold o.rig t' 0 v' univ).F = (Y univ).F - Yd.F := by
      rw [eq_sub_iff_add_eq]
      funext a z j k
      have tr := compare (M.console.F a z j k) (W.console.F a z j k)
      rw [Leg.dial_F hw, Leg.dial_F hw', Leg.tap, Leg.dial_F (fun _ => hd)] at tr
      exact tr.symm
    intro a k hk he
    obtain ⟨ey, ef⟩ := top a hk he
    have ed : Clock.mode (Yd.F a) k = 0 :=
      W.quiet_mode hd pd a hk (W.work.mode_back_zero hy hf hk a ey ef (top a .zero eh_zero).2)
    rw [e, Pi.sub_apply, Clock.mode_sub, Pi.sub_apply, ed, sub_zero]
    exact ef
  · -- No linear optical charge for an oscillatory injection.
    intro x hx z
    funext i
    have tr := compare (M.reads_arrow z hx i) (W.reads_arrow z hx i)
    rw [Leg.dial_arrow hw, Leg.dial_arrow hw', W.quiet_arrow hd pd hx, add_zero] at tr
    exact tr.symm
  · -- Restrict regularity on sky bills.
    have hy' := W.heat.mold W.heat.zero (fun i => W.met (hw' i) (hp' i)) univ
    rw [← rest_eyeRet]
    exact lift hy'.fletch

end Pair

/-! ## Star -/

theorem month_core {o : Office b} (L : Licence o) (H : o.Hot)
    (K : ∀ {s : Show o.toJar}, s.Valid → s.program.stage ≠ .idle → Kettle o s)
    (T : Truck o) (C : Coal o) :
    Dew o where
  star {F t d p} he hg hn hh hp := by
    let s := (Age.cut t).showing o.toJar
    have hb : 0 < b.f := mul_pos b.yr.pos (Nat.cast_pos.mpr
      (zero_lt_one.trans b.page.one_lt_ratio))
    have hs : s.Valid := he.showing hb _
    have leg {r} (hr : r ≠ Ret.full) : Leg o s r :=
      ⟨L.thermal hs Season.warm_valid hr, H.sound, H.place hs Season.warm_valid
        (fun e => (hr e).elim)⟩
    have M : Leg o s (.mac none) := leg (by simp)
    have W : Leg o s .wall := leg (by simp)

    have fire := K hs (by intro h; cases h)
    have fm := fire.foam M.heat.zero 0
    have fw := fire.seed

    have th := T.wall he rfl hg hn
    have adv := fun {I : Finset Part} (hI : 2 ≤ I.card) => th.next hI
      (C.dew he rfl hg hn ⟨_, hp⟩ hh hI)
    have hc : 1 < (univ : Finset Part).card := by
      rw [card_univ, ZMod.card]; exact lt_of_lt_of_le (by decide) dims.big

    refine exchange hc M W (v := F.HP o 0 0) (v' := fun i => o.seed (F i))
      (p := p - 6 * b.f)
      (fun i => fm.wave (hg i)) (fun i => fm.price (hg i) (hp i))
      (fun i => fw.wave (hg i)) (fun i => fw.price (hg i) (hp i))
      ?_ (adv hc).1
    intro I proper hi
    rcases (Nat.succ_le_of_lt hi.card_pos).eq_or_lt with hI | hI
    · obtain ⟨j, rfl⟩ := card_eq_one.mp hI.symm
      rw [slot_singleton]; exact th.one j
    · rw [slot_large _ _ hI]; exact (adv hI).2 proper

public theorem month [Charter] [World] [Archery] [KettleTheory] [HourTheory]
    {i z o} (h : Office.Honest i z o) :
    Dew o :=
  month_core h.licence h.hot (KettleTheory.kettle h)
    (KettleTheory.truck h) (HourTheory.coal h)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dew

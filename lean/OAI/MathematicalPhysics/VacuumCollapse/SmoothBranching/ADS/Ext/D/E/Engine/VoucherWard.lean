module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.EEngineVoucherChest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignEraseLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw

/-!
# Axial solves at the annulus

ADS D; F D.

Raw receipts for the joint axial solve, at idle age, also after
inserting markers. This will license:

* charging for the step and recovering divergence;
* comparing with the same solver with different markers;
* migrating horizontally, in particular between restricted joint
  elimination and the earlier transition-only elimination on overlap.

For the last point there are *two* changes of setup:

* changing the treatment of a sector, but so as to agree on the overlap;
* including that sector in a joint solve, with other sectors.

These migrations work not because the answers are computed in a shared
grammar — the solves may need their own — but because each solve has
a receipt that can be taken to the comparison.

Here are the general criteria for the receipt and for the migration,
and the API for receipts in the actual iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Place G Lookup
open Raw
open Score (Receipt)

variable [Request] [Design] [Forecast] [Zoom] [Size] [Socket]

/-! ## Joint receipts

At one era we first state what we get without any reference
to earlier solvers.
-/

open Register

abbrev seatWidth (i : Issue) : ℝ := 2.15 * (roll i).d

namespace Office

variable [Head.Flute]

/-- Receipt for a single season on the joint scale.
Comparison knows the seed (in particular the inserted markers).
Clearance uses wide windows in developed regions.
-/
structure Credits (i : Issue) (z : Slip) (o : Office (roll i)) : Prop where
  ok : (desk i z o.oracle).OK

  pass {τ : Season} {g y} : τ.Valid →
    (o.idle τ).Paid (o.rig.furnace .full) .full (g, y) → Price (entry i) y → ∀ a,
      let u := o.receipt y a
      let v := o.run g y
      Pass (u.step (desk i z o.oracle)) (fun _ => o.oracle.layer .full a)
        (g a) (v.eff a) (v.J a) (v.y a) (v.F a) (v.H a) ∧
      v.Realizes a (desk i z o.oracle) u (g a) ∧
      v.Close o.oracle.Ω (cushion i) (Output.base o.oracle.Λ g)

  clean {s a U} : o.Clear s → Avg.Wide (seatWidth i) U → (roll i).PocketWide U →
    (∀ x ∈ U, (roll i).Developed x) →
      ∀ e, ((desk i z o.oracle).changeE e).OK →
        (o.receipt s a).Clean ((desk i z o.oracle).changeE e) U

  matching {s s' : Seed (roll i)} {a a' U} : Avg.Wide (seatWidth i) U → (roll i).PocketWide U →
    (i.alter o.eChi).Holds U →
    (∀ ⦃x y⦄, x ∈ U → (roll i).Step x y → y ∈ U) →
      ∀ e, ((desk i z o.oracle).loc U e).OK →
        Above U e (s a - s' a') →
        (o.receipt s a).Match (o.receipt s' a') ((desk i z o.oracle).loc U e) U

end Office

/-! ## Passing through solves -/

section

omit [Request] [Design] [Forecast] [Size] [Socket]

variable {ι : Type} [Finite ι] {r : Rig ι} {t : Ret} {l : Load}
  {A : Ether} {P : Space (Site ι)} {k : Fuel ι} {a : Air}

theorem Realizes_pass [RawTheory] [BoilerTheory]
    (h : (r.hearth A P).Lit (r.furnace t) l)
    (hp : (r.hearth A P).Paid (r.furnace t) l k)
    {W : Score.World} {u : Receipt ι}
    (m : (r.solve t l k).Realizes a W u (k.1 a)) :
    let v := r.solve t l k
    Pass (u.step W) (fun _ => r.oracle.layer l a)
      (k.1 a) (v.eff a) (v.J a) (v.y a) (v.F a) (v.H a) := by
  have T := h.ticket hp
  dsimp only [Rig.solve]
  refine ⟨⟨_, m.vac.uniform_Y⟩, ?_, m.vac.mean_Y, rfl, m.vac, m.opt, ?_⟩
  · exact ⟨_, (uniform_matrix.mpr (fun j k => h.full.width (T.graded.F j k))).freeze a⟩
  · intro θ
    rw [Furnace.solve_F, Furnace.solve_H]
    exact ⟨T.ready a θ, rfl, rfl⟩

theorem pass_weaken [RawTheory] {W V : Score.World} {u : Receipt ι} {L g F H Y A J}
    (h : Pass (u.step W) L g F H Y A J) (k : W.Refines V) :
    Pass (u.step V) L g F H Y A J :=
  { h with vac := Receipt.Vac.weaken h.vac k, opt := Receipt.Opt.weaken h.opt k }

end

/-! ## Issuing joint receipts -/

variable [Head.Flute] [Geo.Camera] [Bank]

structure Cabinet (i : Issue) (z : Slip) (o : Office (roll i)) : Prop
    extends Office.Insured i z o where
  ledger : Register.Ledger i z o.oracle
  place {τ : Season} : τ.Valid → o.rig.Place .full o.ether (o.idle τ).space .full

namespace Cabinet

variable {i : Issue} {z : Slip} {o : Office (roll i)} {U : Set K4} (c : Cabinet i z o)
include c

theorem cleared {s} (hs : o.Clear s) (wide : Avg.Wide (seatWidth i) U)
    (pw : (roll i).PocketWide U) (hu : ∀ x ∈ U, (roll i).Developed x) (a f) :
    o.plan.Clear U o.rig.cost (s a) f where
  cost := c.sound.solid.cost
  entropy x _ := c.sound.solid.entropy x trivial
  cover x hx k hk _ := by
    obtain ⟨w, hw, z, hz, rfl⟩ := c.sound.safe.calibrated.cover k hk.1 x hk.2
    refine ⟨w, hw, (c.sound.solid.checks _ hk.1 _ hw).1, _, Set.inter_subset_left,
      fun _ h => h.2, c.equipped.wide wide pw _ hk.1 _ hw, ⟨z, ⟨hz, hx⟩, rfl⟩, ?_⟩
    exact fun _ hx _ => hs _ _ hk.1 _ hw _ hx.1 (hu _ hx.2)

theorem wide (h : Avg.Wide (seatWidth i) U) : (desk i z o.oracle).Wide U := by
  have le : seatWidth i ≤ o.oracle.w := by
    rw [c.ledger.width]
    eprice [i.y.pos]
  exact fun x hx _ hy => h x hx (disc_anti (le.trans c.ledger.width_le) hy)

theorem loc {e} (hok : ((desk i z o.oracle).loc U e).OK) :
    o.rig.Covers ((desk i z o.oracle).loc U e) :=
  ⟨hok, c.ledger.lambda, c.ledger.width_le, Set.inter_subset_left⟩

theorem price_ok : cushion i ≤ run i - 20000 * o.oracle.w := by
  rw [c.ledger.width]
  eprice [i.y.pos]

theorem credits [VentTheory] [AfterTheory] [BoilerTheory] [GraftTheory] [Axis.Theory]
    [RawTheory] [Avg.PassageTheory] [Lucid.ScopeTheory] :
    Office.Credits i z o where
  ok := c.ledger.ok
  pass ht hp price a := by
    have lit := c.idle_lit ht .full .full
    have cost := price.mono c.ledger.step
    have th := threshold c.ledger c.cap .full
    have m := c.sound.solve_realizes (c.place ht) (covers c.ledger) th hp cost (a := a)
      (filter := fun _ => True) trivial
    refine ⟨Realizes_pass lit hp m, m, ?_⟩
    have v := lit.warm.hot (lit.solve_done hp)
    rw [← Furnace.solve_finish] at v
    exact (v.close ((lit.ticket hp).y_price _ cost) th.toggle).mono c.price_ok
  clean hs hw hp hu _ hok :=
    c.sound.clean_pale ⟨hok, c.ledger.lambda, c.ledger.width_le, Set.Subset.rfl⟩
      fun _ _ _ => (c.cleared hs hw hp hu _ _).pale _
  matching hw hp hu step _ hok :=
    c.sound.matchReceipts (c.loc hok) (c.equipped.solid hw hp step hu)
      (c.glass (Score.World.loc_wide c.wide_aperture hw _) c.ledger.width_le)
      (c.wide hw) (Score.World.loc_views ..)

end Cabinet

/-! ## Migration -/

namespace Remit

variable [G.Office]

/-- Optical change of solver. It makes claims from the earlier solver
acceptable with the new one, via the same passage. Notice the absence
of direct requirements matching the multipliers. -/
structure SameView (i : Issue) (o : Office (roll i)) : Prop where
  cutoff : (G.Office.pilot i).device.χ = o.rig.beacon.χ
  matrix : (G.Office.pilot i).device.M = o.rig.beacon.device.M
  admit (Ω) {f} : ((G.Office.pilot i).guard Ω).Admit Ω f →
    (o.rig.beacon.guard Ω).Admit Ω f

open G.Mic

omit [Socket] [Geo.Camera] [Bank] in
theorem sameView [Entry] {i : Issue} {o : Office (roll i)}
    {l : Local (Fin (G.dim i.menu))}
    (hχ : o.rig.beacon.χ = i.haze.χ)
    (guard : o.rig.beacon.guard = l.guard i)
    (h : (Glocal i.base).Switch (Glocal (i.alter o.eChi)))
    (h' : (Glocal (i.alter o.eChi)).Switch l) :
    SameView i o where
  cutoff := by rw [Entry.pilot, hχ]; rfl
  matrix := by rw [Entry.pilot]; rfl
  admit Ω := by
    rw [guard, Entry.pilot]
    exact fun hf => h'.admit (h.admit hf)

/-- Full migration inputs. -/
structure Exchange (i : Issue) (z : Slip) (o : Office (roll i)) : Prop
    extends Cabinet i z o, SameView i o where
  extension {U} : U ⊆ i.cold → o.rig.Extension .full U (G.Office.pilot i)
  parade (a) : Set.EqOn (o.baton a) (i.receipt (a 0) (a 1)).seed (Prod.snd ⁻¹' i.cold)

structure Region (i : Issue) (o : Office (roll i)) (U : Set K4) : Prop where
  wide : Avg.Wide (seatWidth i) U
  pocket : (roll i).PocketWide U
  step {x y} : x ∈ U → (roll i).Step x y → y ∈ U
  holds : (i.alter o.eChi).Holds U

open Campaign.Erase (cashbox)

variable {i : Issue} {z : Slip} {o : Office (roll i)} {U : Set K4}
  {y : Office.Seed (roll i)}

namespace Region
omit [G.Office]

theorem solid (h : Region i o U) (c : Cabinet i z o) :
    o.rig.dock.Solid U o.rig.cost o.rig.gain :=
  c.equipped.solid h.wide h.pocket (fun _ _ => h.step) h.holds

theorem skip_idle [RawTheory] [Axis.Theory] [GraftTheory]
    (h : Region i o U) (c : Cabinet i z o)
    (skip : ∀ x ∈ U,
      ¬(roll i).dial.Admit i.ann 650 x ∧ ¬(roll i).dial.Admit i.ann 800 x)
    (hy : o.Identity y) (a e) (ok : ((desk i z o.oracle).loc U e).OK) :
    (o.receipt (o.base y) a).Skippable ((desk i z o.oracle).loc U e) U := by
  refine Receipt.skippable ok (c.wide h.wide)
    (c.sound.firm (c.loc ok) (h.solid c)) ?_
  rintro ⟨θ, x⟩ hx
  have hy : y a (θ, x) = 0 := of_not_not fun e => (skip x hx).1 (hy.spot e).1
  have hb : o.baton a (θ, x) = 0 := of_not_not fun e => (skip x hx).2 (c.mark_baton.spot e)

  change Price _ (y a (θ, x) + o.baton a (θ, x))
  rw [hy, hb, add_zero]
  exact .zero

end Region

namespace Exchange

variable (c : Exchange i z o)

include c

theorem agrees (cold : U ⊆ i.cold)
    (deep : ∀ x ∈ U, ¬Price (2 * (roll i).d) (i.ann.level x)) (hy : o.Identity y)
    (a p) :
    Above U p (o.base y a - (i.receipt (a 0) (a 1)).seed) := by
  rintro ⟨θ, x⟩ hx
  have h : y a (θ, x) = 0 := of_not_not fun e => deep x hx (hy.spot e).2
  have hw := c.parade a (x := (θ, x)) (cold hx)
  change Price _ (y a (θ, x) + o.baton a (θ, x) - _)
  rw [h, zero_add, hw, sub_self]
  exact .zero

omit c [Size] [Socket] [Head.Flute] [Geo.Camera] [Bank] [G.Office] in
theorem wide_fullBand (i : Issue) : Avg.Wide (seatWidth i) Plate.fullBand := by
  intro x hx y hy
  have k : High 0 (y.2 - x.2) :=
    (mem_disc.mp hy).snd.mono (by eprice [i.y.pos])
  change ExactPrice 0 y.2
  simpa using (show ExactPrice 0 x.2 from hx).add k

theorem contains : Plate.fullBand ⊆ o.oracle.Ω := by
  rw [c.ledger.aperture]
  intro x hx
  have h : ExactPrice 0 x.2 := hx
  have p : 0 < i.y.nextDialPrices.pi := Ark.pitch_pos _
  exact ⟨h.price_iff.mpr (by linarith), h.low_iff.mpr (by linarith)⟩

theorem migrate [RawTheory] [Axis.Theory] [GraftTheory] [Avg.PassageTheory] [Lucid.ScopeTheory]
    (h : Region i o U) (cold : U ⊆ i.cold)
    (deep : ∀ x ∈ U, ¬Price (2 * (roll i).d) (i.ann.level x)) (hy : o.Identity y)
    (a p) :
    let W := (cashbox i.h.lam z.year Plate.fullBand).loc U p
    W.OK →
      (o.receipt (o.base y) a).Match (i.receipt (a 0) (a 1)) W U := by
  intro W ok
  have cov : o.rig.Covers W :=
    ⟨ok, c.ledger.lambda, c.ledger.width_le, Set.inter_subset_left.trans c.contains⟩
  have glass : o.rig.Glass W :=
    c.glass (Score.World.loc_wide (wide_fullBand i) h.wide p) cov.cost

  constructor
  · exact c.sound.vacMatch cov (h.solid c.toCabinet) (c.wide h.wide)
      (c.extension cold) (c.agrees cold deep hy a p)
  · exact Receipt.optMatch_of_switch ok (Score.World.loc_views ..)
      (c.sound.toWarm.pilot_lit glass)
      (fun _ _ => congrFun c.cutoff _)
      (fun _ _ _ _ => congrFun (congrFun (congrFun c.matrix _) _) _)
      (fun _ => c.admit _)

end Exchange
end Remit

end

/-! ## Actual credentials -/

open ZoomCalc Campaign Campaign.Erase Silo Stage Place

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script] [Cast]
variable [Size] [Socket] [Radios] [Network] [G.Head.Flute] [G.Office]

/-- Voucher and idle fee warranted for the idle solver.
Includes running it in any valid season. -/
structure Dispensed [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Prop extends Office.Credits manifest sequel embassy where
  voucher {y} : embassy.Identity y → ∀ v,
    Voucher (embassy.receipt (embassy.base y) (eras v))
  fare {τ : Season} {g y} : τ.Valid → embassy.Identity y → embassy.Enters τ g →
    (∀ a x j k, star (g a x j k) = g a x j k) → ∀ v,
    let w := embassy.run g (embassy.base y)
    let a := eras v
    PaidFare (embassy.receipt (embassy.base y) a) v (g a) (w.eff a) (w.J a)

/-- The idle credentials are dispensed. -/
class Ward : Prop where
  dispensed [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Dispensed

/-! ## Criterion in the actual chambers -/

open Remit Raw

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] [Geo.Camera] [G.Bank]

/-- Migration inputs including chamber geometry and solver reality.
No agreement required between the grammars of the two solves. -/
structure Transit : Prop extends Remit.Exchange manifest sequel embassy where
  region {s U} : Here Scenario.hall.ann sequel.dial s U → Region manifest embassy U
  skip {s U} : Here Scenario.hall.ann sequel.dial s U → s.allowsIdle → s.skip →
    ∀ x ∈ U, ¬annual.dial.Admit manifest.ann 650 x ∧ ¬annual.dial.Admit manifest.ann 800 x
  shade {k U} : Here Scenario.hall.ann sequel.dial (.band .wall k) U →
    U ⊆ manifest.cold ∧ ∀ x ∈ U, ¬Price (2 * annual.d) (manifest.ann.level x)
  wedge {U} : Wedge U → Avg.Wide (seatWidth manifest) U ∧ annual.PocketWide U ∧
    ∀ x ∈ U, annual.Developed x
  real {τ : Season} {g y} : τ.Valid →
    (embassy.idle τ).Paid (embassy.rig.furnace .full) .full (g, y) →
    (∀ a x j k, star (g a x j k) = g a x j k) →
    (∀ a z j k, star (y a z j k) = y a z j k) →
    ∀ a z j k, star ((embassy.run g y).y a z j k) = (embassy.run g y).y a z j k

namespace Transit

variable [VentTheory] [AfterTheory] [BoilerTheory] [GraftTheory] [Axis.Theory]
  [RawTheory] [Avg.PassageTheory] [Lucid.ScopeTheory]
  (t : Transit) {y : Office.Seed annual}
include t

theorem voucher (hy : embassy.Identity y) (v) :
    Voucher (embassy.receipt (embassy.base y) (eras v)) where
  scout :=
    { same := by
        intro s U h _ _ _ W ok
        have r := t.region h
        refine t.credits.matching r.wide r.pocket r.holds (fun _ _ => r.step) _ ok ?_
        erw [sub_self]; exact .zero
      skip := by
        intro s U h a b _ _ W ok
        exact (t.region h).skip_idle t.toCabinet (t.skip h a b) hy (eras v) _ ok }
  migrate := by
    intro k U h _ W ok
    obtain ⟨cold, deep⟩ := t.shade h
    exact t.migrate (t.region h) cold deep hy (eras v) _ ok
  clean h :=
    let ⟨w, p, d⟩ := t.wedge h
    t.credits.clean (hy.clear.add t.mark_baton.clear) w p d _

theorem dispensed : Dispensed where
  toCredits := t.credits
  voucher := t.voucher
  fare := by
    intro τ g y ht hy hg hr v w a
    have asset := t.toVault.asset_base ht hy
    have hp := t.paid ht hg asset
    obtain ⟨pass, _, close⟩ := t.credits.pass ht hp asset.price a
    refine ⟨w.y a, ⟨t.voucher hy v, ⟨_, _, pass_weaken pass ?_⟩, ?_⟩, ?_⟩
    · exact Score.World.refines_changeE _ (Register.royal _)
    · refine ⟨?_, close.J a⟩
      have e : Price cushion (w.eff a -
          Clock.mean (i := Keys) (inert (Raw.E embassy.oracle.Λ (g a)))) :=
        close.eff a
      rw [Clock.mean_inert, t.ledger.lambda] at e
      exact e
    · intro θ x j k
      change star (g a x j k + w.y a (θ, x) j k) = _
      rw [star_add, hr]
      have real := t.real ht hp hr (fun a z => asset.real a z.1 z.2) a (θ, x) j k
      exact congrArg (g a x j k + ·) real

end Transit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

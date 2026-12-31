module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.AnnuityCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetTithe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Mail.Post
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Round
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Halo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Patching and carrying zone certificates

Closing the loop in `Post`: using
* the geometric tests (`MapTheory`, `MigrationTheory`),
* matching where selectors are clear, and
* rendering at the two ends of the renewal step,

we obtain the certificates and write the checkpoint contribution.

We also prove those geometric tests:
* For layout: a periodic current brochure (actual or special)
  gets the frame and zone guarantees from `Lock` and `Meridian`;
  spectator-plus-time symmetry yields periodic scores since
  the brochure data are now spectator-independent. The
  one-sided special brochures have rotation guarantees where
  needed (on the upper side it's enough to be clear of the zone).
* For migration: recovery using `Silver` at zone level 4
  and shrinking of zones using `Meridian`.
Compare ADS `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Mail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open Ultra ZoomCalc

open Stage Stage.Scenario Silo

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Script] [Cast] [Relay.Loom] [NomNow]
variable [MapTheory] [Forecast.Ready] [FrontTheory]

section
variable [Warden.Archive] [Brief] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]
variable [NowTheory] [Warden.Now] [check.Read] [Curtain] [Warden.OldPatch]

theorem makePrintshop : Printshop where
  colors := colors_now
  address hl := by
    refine address_now hl ?_ ?_
    · intro h u
      cases u
      · exact (Curtain.picture hl h).lo
      · exact (Curtain.picture hl h).hi
    · intro h x hx
      exact ⟨fun e => Warden.OldPatch.upper h hl _ _ hx (e.trans' (by norm_num)),
        fun e f => Warden.OldPatch.lower h hl _ _ hx (e.trans (by norm_num)) (f.trans' (by norm_num))⟩

end

variable [Shade] [NomNext] [MigrationTheory] [Postage]

theorem makeCircle [Warden.Patch] : Circle where
  next hl := ahead_return hl fun v x hx =>
    ⟨fun e => Warden.Patch.upper hl v x hx (by rw [e]; norm_num),
     fun e f => Warden.Patch.lower hl v x hx (by rw [e]; norm_num) (by rw [f]; norm_num)⟩

variable [Warden.Archive] [Brief] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset]
variable [Circle] [Written] [Station.NewStock] [ExitTheory] [Supper] [Warden.Stamp]

omit [FrontTheory] in
theorem makeWrite : check.Write where
  done := by
    intro _ _ _ _ _
    by_cases hl : lane = .main
    · refine mailed hl ExitTheory.copy.ledger ?_ ?_
      · rintro (_ | _)
        · exact (Supper.picture hl).lo
        · exact (Supper.picture hl).hi
      · rintro (_ | _)
        · exact Warden.Stamp.lower hl
        · exact Warden.Stamp.upper hl
    · exact .of_forall fun h => (hl h).elim

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Mail.makePrintshop
  SmoothBranching.ADS.Ext.Room.Mail.makeCircle
  SmoothBranching.ADS.Ext.Room.Mail.makeWrite

section
open scoped D.Geo.Shore

open Ultra ZoomCalc AxK
open Stage Relay Relay.Wallet Stage.Scenario Silo
open Zones (capped)

private def panel (u : Bool) : Panel := if u then .upper else .lower

private theorem side (u : Bool) : panel u ≠ .wide := by
  cases u <;> simp [panel]

private theorem ticket [Request] [Design] [Forecast] [Zoom]
    (u : Bool) (o : Office) : (special u o).toTicket = o.toTicket := by
  cases u <;> rfl

private theorem clip_law [Zoom] {s t : K} (e : prune s = prune t) :
    clip s = clip t ∧ ∀ a ∈ Set.Icc (-10 : ℝ) 8, (capped s a ↔ capped t a) := by
  unfold prune at e
  constructor
  · unfold clip
    kshore [e]
  intro a ha
  simp only [capped.lap_iff]
  constructor <;> intro h <;> kshore [e, ha, h]

variable [Request] [Design] [Forecast] [Loom]

section
variable [Zoom]

private theorem cost_eq (u b v) : cost u b v = gauge b v (panel u) := by
  cases u <;> rfl

private theorem zone_eq (u b v a) : zone u b v a = Wallet.zone b v (panel u) a := by
  cases u <;> rfl

private theorem mask_eq (u b v a) : mask b v (panel u) a = zone u b v a :=
  (zone_eq ..).symm

private theorem mono {u b v} {a t : ℝ} (h : a ≤ t) :
    zone u b v a ⊆ zone u b v t := fun _ hx => capped.mono hx h

end

variable [Block] [Grain] [Peaks] [Facia]

/-! ## Layout -/

section
variable [Zoom]

private theorem emits {b} (h : FrameSafe b) (u) : Emits u b := by
  intro v l a
  have t := (h.link a).atlas
  cases u
  · exact t.lo
  · exact t.hi

/-- Periodic data and frame guarantees for one brochure. -/
structure Page (b : Brochure) : Prop where
  frame : FrameSafe b
  shore (v) : Shore b v
  d_pos : 0 < b.hall.d
  s_low : Low b.slip.x b.hall.s
  frozen (v) : b.ledger v = b.ledger 0
  moves (v w t) : Round b.slip.time.inherited b.slip.time.slow (w - v) t → Tick b v w t

namespace Page

variable {b : Brochure} (p : Page b)
include p

private theorem ticks (u v) : Ticks b.slip.time.inherited (cost u b v) := by
  intro t ht x
  let w := v + -(b.slip.time.slow * t)
  have r : Round b.slip.time.inherited b.slip.time.slow (w - v) t :=
    ⟨ht, by simp [w]⟩
  have h := p.frame.echo (p.moves v w t r) x
  have e : cost u b w = cost u b v := by
    unfold cost
    rw [p.frozen w, p.frozen v]
  rw [← congrFun e (AxK.shiftT t x)]
  cases u
  · exact h.lo
  · exact h.hi

private theorem disjoint {x u v}
    (h : x ∈ zone u b v 10) (h' : x ∈ zone (!u) b v 10) : False := by
  have w := Set.disjoint_left.mp (p.shore v).apart
  cases u
  · exact w h' h
  · exact w h h'

private theorem exterior (u v) {a} (ha : a ∈ Set.Icc (-10) 7) {x} (hx : 6 < srad x) :
    x ∈ zone u b v a ↔ u := by
  have up : x ∈ zone true b v (-10) :=
    (p.shore v).above ((by norm_num : (3.1995 : K) ≤ 6).trans hx.le)
  cases u
  · refine iff_of_false (fun h => p.disjoint (mono (by norm_num) up) ?_) (by decide)
    exact mono (ha.2.trans (by norm_num)) h
  · exact iff_of_true (mono ha.1 up) rfl

private theorem empty {x : KV 4} (hx : b.hall.R x ≤ 0.112) :
    clip (cost true b 0 x) = 8 := by
  by_contra h
  unfold clip at h
  have low : x ∈ zone true b 0 10 := by
    change capped _ _
    rw [capped.lap_iff]
    kshore [h]
  have high := ((p.shore 0).wide ((p.shore 0).nest
    (a := 10) (by constructor <;> norm_num) low)).1
  kshore [hx, high]

private theorem ink [AxK.Theory] (u) (still : u = false → Still b) :
    Ink (width b) b.slip.time.inherited {x | b.hall.R x ≤ 0.111} (cost u b 0) where
  lifts := by
    have l : Lifts (fun x : KV 4 => ((0 : K),x)) := .pair (.const _) .id
    cases u
    · exact p.frame.lifts.lo.comp l (fun _ _ => trivial)
    · exact p.frame.lifts.hi.comp l (fun _ _ => trivial)
  timed := p.ticks _ _
  clear {x y} h a ha := by
    rw [cost_eq]
    exact (p.frame.width.panel (x := (0,x)) (y := (0,y)) (.inr ⟨rfl,h⟩) (panel u)).cap
      (by kshore [ha])
  rotate {x y} hx h φ := by
    change b.hall.R x ≤ _ at hx
    have δ : High 0 (b.hall.R y - b.hall.R x) := by
      rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
      apply ((price_srad_sub h).div p.s_low).high
      unfold width
      eprice [b.slip.pos]
    have hy : b.hall.R y ≤ 0.112 := by
      kshore [hx, δ.abs_lt (ExactPrice.real (by norm_num : (0.001 : ℝ) ≠ 0)).low]
    cases u
    · have w : max (-10) (cost false b 0 (rot φ y)) = max (-10) (cost false b 0 y) :=
        (p.frame.rot (still rfl) 0 φ y).lo hy
      unfold clip
      kshore [w]
    · rw [p.empty _, p.empty hy]
      have e : Hall.radius (rot φ y) = Hall.radius y := srad_rot ..
      rwa [Hall.R, e]

end Page

private theorem layout [AxK.Theory] {b : Brochure} {o : Office}
    (bt : b.toTicket = o.toTicket)
    (p : Page b) (spec : ∀ u, Page (special u o)) (still : Still (special false o)) :
    Layout b o where
  emits := emits p.frame
  prints u := emits (spec u).frame u
  timed := p.ticks
  ink u := by
    unfold width
    rw [bt, ← ticket u]
    exact (spec u).ink u (by rintro rfl; exact still)
  exterior_zone u v _ ha _ hx :=
    (p.exterior u v ha hx).trans ((spec u).exterior u v ha hx).symm
  exterior_side v _ hx h :=
    Bool.noConfusion ((p.exterior false v (by constructor <;> norm_num) hx).mp h)
  deep {u v x} hx := by
    have hi : x ∈ zone u b v 10 := mono (by norm_num) hx
    rw [zone_eq] at hi
    kshore [(p.shore v).high _ hi, pow_pos p.d_pos (s 630)]
  apart hx hy := p.disjoint (mono (by norm_num) hx) (mono (by norm_num) hy)

end

variable [Bell] [Aperture] [Vista] [Rider] [AlmanacTables] [Press] [Keel] [Lock] [Meridian]

section
variable [Zoom] [Desk] [Calendar]

private theorem page {p : Province} {s : Stagebill}
    (hp : p.OK) (h : s.OK p)
    (f : ∀ v, s.b.ledger v = s.b.ledger 0)
    (t : ∀ v w t, Round s.b.slip.time.inherited s.b.slip.time.slow (w - v) t → Tick s.b v w t) :
    Page s.b where
  frame := Lock.frame hp h
  shore := (Meridian.sealed hp h.solo).shore
  d_pos := by rw [h.hall]; exact hp.conditions.coins.d.pos
  frozen := f
  moves := t
  s_low := by
    have hi : Calendar.Run s.i := Calendar.run (by have := h.index; omega)
    rw [h.edition.slip, h.hall]
    exact (hp.conditions.margin hi).s_low

/-! ## Migration -/

variable [Silver]
variable {p : Province} {b b' : Brochure} {o o' : Office}
    {w w' : ℝ} {price price' : Bool → ℝ}

private theorem migration
    (hp : p.OK)
    (h : Ensemble.OK ⟨⟨0,b,w⟩, ⟨1,b',w'⟩, true⟩ p)
    (hs : ∀ u, Ensemble.OK
      ⟨⟨0, special u o, price u⟩, ⟨1, special u o', price' u⟩, true⟩ p)
    (bt : b.toTicket = o.toTicket)
    (bt' : b'.toTicket = o'.toTicket)
    (g : ∀ v, (b.ledger v).graze = (o.hiLedger v).graze)
    (g' : ∀ v, (b'.ledger v).graze = (o'.hiLedger v).graze) :
    Migration b o b' o' where
  emits := emits (Lock.frame hp h.z)
  prints u := emits (Lock.frame hp (hs u).z) _
  advance u v := by
    have a : zone u b' v 10 ⊆ zone u b v (-9) := by
      rw [zone_eq, zone_eq]
      exact ((Meridian.sealed hp h).patrol v).promise rfl _ (side u)
    exact Set.Subset.trans (mono (by norm_num)) (a.trans (mono (by norm_num)))
  recover address nom := by
    have e (u v x) :
        prune (cost u b' v x) = prune (cost u (special u o') v x) := by
      rw [cost_eq, cost_eq]
      refine (Silver.mirrors (v := v) (w := v) (P := panel u) (a := 4)
        hp h (hs u) ?_).score x rfl
      have curr := (address.nom u v).mono (mono (by norm_num : (4:ℝ) ≤ 7))
      refine {
        panel := side u
        level := by constructor <;> norm_num
        match_ := ?_
        pair := rfl
        ticket := ?_
        nom := ?_
        graze := ?_ }
      · rw [mask_eq, mask_eq]
        exact address.match_zone _ _ (by constructor <;> norm_num)
      · rintro (_|_)
        · exact bt.trans (ticket u o).symm
        · exact bt'.trans (ticket u o').symm
      · intro d
        rw [mask_eq]
        cases d
        · exact curr
        · exact nom u v
      · intro d h
        cases u
        · simp [panel] at h
        cases d
        · exact g v
        · exact g' v
    exact {
      nom := nom
      match_zone u v _ ha := Set.ext fun x => (clip_law (e u v x)).2 _ ha
      clip_eq u v x := (clip_law (e u v x)).1 }

end

/-! ## Applying the geometry -/

variable [T.Glide.Early] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Station.Backdrop] [Station.DawnStock] [Ell.KRespond]
variable [Script] [Cast] [NomNow] [Cordial]
variable [D.Geo.Widget] [T.Disk.Engine] [Inset]

attribute [local instance] Scenario.calendar

theorem makeMigrationTheory [Silver] [NomNext] [PairCoin] [Passport.NextDraw] :
    MigrationTheory where
  migration := by
    intro _ _ _ _ _ hl
    let bill := fun u : Bool =>
      doublePacket.stipend (if u then .high else .low) Calendar.dw
    refine migration (price := bill) (price' := bill) (Cordial.ok hl)
      (Passport.NextDraw.joint hl) ?_ rfl rfl (fun _ => rfl) (fun _ => rfl)
    rintro (_|_)
    · exact (PairCoin.cash hl (k := .low) (.inl ⟨rfl, by decide⟩)).ensemble
    · exact (PairCoin.cash hl (k := .high) (.inl ⟨rfl, by decide⟩)).ensemble

variable [Warden.Archive] [Warden.Now] [AxK.Theory] [Forecast.Ready]

theorem makeMapTheory [Passport.Draw] [SingleCoin] : MapTheory where
  layout := by
    intro _ _ _ _ _ hl
    have hp := Cordial.ok hl
    have a := Passport.Draw.today
    have l := SingleCoin.cash hl (k := .low) ⟨rfl, by decide⟩
    have h := SingleCoin.cash hl (k := .high) ⟨rfl, by decide⟩
    have still : Still (special false nowOffice) := by
      have el : ¬Case.low.upper := by decide
      have s := l.nom_still el .now
      exact ⟨s.toric, s.rev, s.const, l.blank el .now⟩
    refine layout rfl ?_ ?_ still
    · refine page hp (a.relay hl) ?_ ?_
      · intro v
        change current.ledger v = current.ledger 0
        dsimp only [current]
        rw [Warden.Now.const v]
      intro v w t r
      exact {
        nom := a.nom r
        x _ _ _ := (a.graze r ..).1
        ζ _ _ _ := (a.graze r ..).2.1
        a _ _ := (a.graze r _ 0 _).2.2 }
    rintro (_|_)
    · exact page hp l.ensemble.y (special_frozen false)
        (fun v w t _ => still.tick v w t)
    refine page hp h.ensemble.y (special_frozen true) ?_
    intro v w t r
    have strike : Era.strike singlePacket.y.age (w - v) t :=
      Round.strike r Calendar.today hl
    have n := h.nom_time rfl .now _ _ strike v
    have g := h.graze_time rfl .now _ _ strike v
    rw [add_sub_cancel] at n g
    exact {
      nom := n
      x _ _ _ := (g ..).1
      ζ _ _ _ := (g ..).2.1
      a _ _ := (g _ 0 _).2.2 }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Mail.makeMigrationTheory
  SmoothBranching.ADS.Ext.Room.Mail.makeMapTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Mail

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbExit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.WaxExit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbPB
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.Dress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.FolioRecord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Obtaining a sharp solver charter at start-up or exit

At start-up, we can use blanks on all the layers required for the
trim solve.

On exiting, we have an earlier lease of layers for the next year.
`Satchel` specifies inheritance on the ledger. Palette material for
**all non-lip** layers in our solver can be carried over, giving
`history` for the stock migration argument. Although the solve isn't
limited to blanks, the inherited ink qualifies via the same inheritance
(`garb`).

This completes the applications of `Primer`. The extra grammar for
rates and axial regularity is provided by the Pb results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Stage.Scenario Crown
open Wax
attribute [local instance] Scenario.calendar

private theorem fixed_mild [Zoom] [ArcTheory] : Stave.Mild still := by
  apply Stave.Mild.pi
  intro i
  by_cases h : i = 2
  · simp only [still, ite_eq_left h]
    exact .const _
  · simp only [still, ite_eq_right h]
    exact Stave.Mild.id.apply i

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine]

section Witness

variable [Zoom] (e : Era)

theorem Wax.Era.exists_nonLip_leaf [E.Size] : ∃ i : e.orbit.plan.Leaf, ¬ Geo.isLip i.cell := by
  obtain ⟨a, ha, r, h, _⟩ := Geo.regular_slot e.hall.lane 0 (by decide) 0 Geo.swatch_pos
  have s : sector e.hall.lane a = .inner := by
    unfold sector
    rw [r]
    rfl
  have k : a ∈ e.active := (mem_cells_inner s).mpr ⟨ha, by intro h; cases h⟩
  exact ⟨⟨.now, a, e.mem_retained.mpr ⟨k, .inl r⟩⟩, h⟩

end Witness

variable [Geo.Widget] [Relay.Head]

private theorem garb_empty [E.Size] [G.Office] [Zoom] {e : Era} {P}
    (c : e.orbit.Climate P) (h : ∀ v a, a ∈ e.retained → e.coat v a = 0) : e.Garb P := by
  have sw a (ha : a ∈ e.retained) l b t : e.swatch a l b t = 0 := by
    funext _ z
    rw [Era.swatch, h _ _ ha]
    rfl
  exact {
    flat v a ha := by rw [h _ _ ha]; intros; rfl
    solo v a ha := by rw [h _ _ ha]; intros; rfl
    wide a ha l b t := by rw [sw a ha]; exact .const _
    price a ha v l b t x := by rw [h _ _ ha]; exact .zero
    tape a ha l b t := by
      rw [sw a ha]
      exact (c.bank.stable (e.y.page.pos (by decide +kernel))).zero
    time _ _ a ha := by rw [h _ _ ha, h _ _ ha]; exact fun _ _ _ _ _ => rfl }

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Cast] [RSky.Lamp]
variable [J.Anchor.Oracle] [J.Trainer.Lease]

/-! ## At start-up -/

section
variable [T.Glide.Early] [NomNow] [Relay.Loom]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem faces_now [Passport.Current] (g p f) : (beginYear g p f).Faces :=
  fun _ ha => Passport.Current.get.facing ((beginYear g p f).retained_sub ha)

theorem Buyer.garb [E.Size] [G.Maker] [Pen.Press] [Pen.Chief] [Plate.Rules] [G.Office]
    {g p f P} (b : Buyer g p f) (c : (beginYear g p f).orbit.Climate P) :
    (beginYear g p f).Garb P := by
  apply garb_empty c
  intro v a ha
  obtain ⟨m, r⟩ := (beginYear g p f).mem_retained.mp ha
  exact b.blank _ _ m r

end

/-! ## Passing to the next year -/

section
variable [NomNext] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem faces_next [T.Glide.Early] [NomNow] [Relay.Loom] [Passport.Future]
    [Forecast.Ready] (u g p f) : (nextYear u g p f).Faces := by
  intro a ha v v' t z ht hz
  have r := Calendar.next_round Calendar.today ht.fast
  exact Passport.Future.get.facing ((nextYear u g p f).retained_sub ha)
    0 0 t z (by rwa [sub_self]) hz

variable [Pen.Press] [Pen.Chief]
local notation "s" => Calendar.slip 1
local notation "tab" => Clip.cabinet true

/-- On exiting. -/
abbrev arriving (w : Wind (tab).studio) (u g p) :=
  nextYear u g p (Coat.ofWind w 0)

/-- Earlier tape made available. -/
structure Satchel (P l : Ledger) (w : Wind (tab).studio) : Prop where
  owns : l.Owns w still (s).year.depth
  lift {d f} : d.size ≤ (s).year.depth → l d f → P d f

namespace Satchel
open scoped XPay
variable {P l : Ledger} {w : Wind (tab).studio} (h : Satchel P l w)
variable (u : K) (g : Cloth K) (p : Plate K)
local notation "era" => arriving w u g p
local notation "job" => Era.orbit era

/-! ### Palette -/

section
variable [ArcTheory]
include h

theorem reindexes : Stave.Reindexes
    (Function.curry (casePull id (fun _ => still))) (tab).A ((job).air P) := by
  intro f hf
  refine ⟨h.lift (by simp) (h.owns.sound.signal hf.2), ?_⟩
  exact fixed_mild.prodLeft.pre (mul_nonneg (by norm_num) (era).orbitToll_valid.charge_pos.le) hf.1

variable [Clip.Valid] [E.Size] [G.Office]

theorem history :
    Migration.History (job).terrain (job).m (job).t ((job).air P)
      (fun i => Geo.isLip i.cell) := by
  have f := (Clip.Valid.ready true).firm.pull _ _ (fun _ => fixed_mild) (h.reindexes u g p)
  refine Migration.history f (d' := .ahead) (era).orbit_stand rfl rfl ?_ ?_ (era).exists_nonLip_leaf
  · intro i hi
    obtain ⟨a, r⟩ := (era).mem_retained.mp ((era).orbit_mem i)
    exact Clip.mem_cabinet.mpr ⟨a, r.imp (fun r => ⟨r, hi⟩) (fun r => ⟨rfl, r⟩)⟩
  · intros; rfl

end

/-! ### Ink -/

private theorem sample_cases (a k b t) :
    (era).swatch a k b t = 0 ∨
    ∃ i, (era).swatch a k b t = fun _ z => w.program (still z.1) i z.2 := by
  change let f : Orbit.Tile := fun _ z => (tab).ink (w.f 0) a k b t (0, (Sky.turn z.1).pos z.2)
         f = 0 ∨ ∃ i, f = _
  unfold Studio.Roster.ink Studio.Roster.field
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

include h

theorem garb (wr : Clip.purse.Ready 16 .merged w)
    (co : Coat.Satin s Scenario.hall.mz (Coat.ofWind w 0)) : (era).Garb P where
  flat _ a _ k b t ux x := co.flat ..
  solo _ _ _ _ hs := co.sparse.solo hs
  price _ _ _ _ _ _ _ := (co.price ..).mono
    (mul_le_mul_of_nonneg_right (by norm_num) (era).coin_pos.le)
  time {d t} r _ _ _ := by
    rw [← show _ = AxK.shiftT t from funext (Rotate.Iso.pos_az_shift t)]
    exact co.moves _ t 0 r.fast (by simp)
  tape a _ k b t := by
    have hi : 1 ≤ (s).year.depth := (s).page.pos (by decide +kernel)
    apply h.lift (by simpa using hi)
    rcases sample_cases (w := w) u g p a k b t with m | ⟨i, m⟩ <;> rw [m]
    · exact (h.owns.stable hi).zero
    · rw [tick_one]; exact h.owns.pro i
  wide a _ k b t := by
    rcases sample_cases (w := w) u g p a k b t with m | ⟨i, m⟩ <;> rw [m]
    · exact .const _
    · apply (wr.f_joint i).mono'
      change (s).x * c 75 ≤ (s).x * c 76
      xpay (s).pos []

end Satchel

end

/-! ## Assembly -/

variable [Relay.Loom] [T.Glide.Early] [NomNow] [Plate.Rules]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [G.Office]
variable [Primer]

theorem provideFolioPB [WaxBasePB] [PbPB] [Passport.Current] [Passport.Gallery] :
    FolioPB where
  oracle hy _ _ _ h := by
    obtain ⟨P, a, f⟩ := PbPB.pb hy h
    have b := WaxBasePB.base hy h
    exact Primer.earn (P := P) b {
      weather := b.anchor.weather a.climate f Passport.Gallery.get.credible
      temp := fun _ _ => a.temp
      entry := a.entry
      skin := a.skin
      garb := h.garb a.climate
      facing := faces_now _ _ _ }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideFolioPB

theorem provideFolioExit [NomNext] [LastBed] [LastPlate]
    [WaxBaseExit] [PbExit] [ArcTheory] [Clip.Valid] [Stave.Theory]
    [Passport.Future] [Forecast.Ready] [Passport.NextGallery] [D.Coat.Dress] : FolioExit where
  oracle w p h := by
    obtain ⟨P, a, c, l, o, t⟩ := PbExit.exit w p h
    have h' : Satchel P l w := ⟨o, fun hd => t _ hd _⟩
    have b := WaxBaseExit.base w p h
    have f := c.orbitFirm b.anchor.toCalibrated a.climate (h'.history ..)
    refine ⟨a.warmExit rfl, Primer.earn (P := P) b ?_⟩
    have r := h.storm.toReady
    exact {
      weather := b.anchor.weather a.climate f Passport.NextGallery.get.credible
      temp := fun _ _ => a.temp
      entry := a.entry
      skin := a.skin
      garb := h'.garb _ _ _ r (D.Coat.Dress.satin r)
      facing := faces_next _ _ _ _ }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.provideFolioExit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

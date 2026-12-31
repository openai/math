module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TFillVintageStore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# A store modelled on the placement gear

Gear and placement (`Bridge.Gear`, `Coffer`), at a private birth
(ADS `tprivate`), and the statement that admission is available.

* `Birth.Home.placed`: the cup can be placed against the rim.
* `Birth.Home.chalice`: this geometry and weather work on the gear lamp.
* `Birth.shop` takes a camera (thus both sectors), `Home.globe` fits
  raw Ward recovery into this model.
* `Open`: there is such a camera with full admission (`Store.Admit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Stage Stage.Scenario
open Silo Glide Disk
open ZoomCalc.GenericAPI
variable [Request] [Design] [Forecast] [Block]

namespace Birth
open scoped KArith
namespace Home

variable [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]
variable [Ridge] [Loop] [Cap] [Echo]
variable [SizeTheory] [AxK.Theory] [Belt.Geometry]
variable {j : Center} (h : Home j)
include h

lemma placed : Sleeve.Placed ann (beltOf j) radius := by
  let b := beltOf j
  have k : b.Regular DVal := Belt.Geometry.base _
  have w : 0 ≤ radius := by eprice []
  have small (x : KV 2) (hx : krad x ≤ 4) : Cart.size x ≤ 20 :=
    (Sleeve.size_le x).trans (hx.trans (by karith))
  refine {
    reg := h.echoed.regular.mono (by eprice [])
    pos := h.echoed.position
    private_lane := by nofun
    find := fun x hx => k.find_send _ _ (small x hx)
    roll := fun t z x => by simpa only [zero_add, AxK.rot_shiftT] using k.send_shift t z 0 0 x
    chart := ?_
    width := ⟨_, k.w_nonneg, k.len_price.low, ?_⟩ }
  · have e : (beltOf j).send 0 0 = b.send4 ∘ stack2 0 := by
      funext x; simp only [Function.comp_apply, Belt.send4, bot2_stack2]; rfl
    have mem (x) (hx : krad x ≤ 4) : stack2 0 x ∈ Belt.patch := by
      show Cart.size _ ≤ _
      rw [bot2_stack2]; exact small x hx
    rw [e]
    refine ⟨k.send_rate.lifts.comp (lifts_stack2 (.const _) .id) mem, fun x hx =>
        (k.send_rate.hol _ (mem x hx)).comp (hol_stack2 (.const _) .id) (fun y hy => ?_)⟩
    have n := mem_disc.mp (disc_anti w hy)
    rw [mem_disc, high_pi_iff]
    intro i
    fin_cases i
    · show High 0 ((0 : K) - 0); rw [sub_self]; exact .zero
    · show High 0 ((0 : K) - 0); rw [sub_self]; exact .zero
    · exact n.apply 0
    · exact n.apply 1
  · intro x hx y hy
    have q : High 0 (krad y - krad x) := Rim.krad_sub (disc_anti w hy)
    have q := q.abs_lt (show Low 0 (1 : K) by zprice [])
    rw [abs_one, abs_lt] at q
    have sy : Cart.size y ≤ 20 := (Sleeve.size_le y).trans (by karith [q.2, hx])
    have fee : High (radius + DVal) (2 * b.len * Cart.size (y - x)) := by
      zprice [k.len_price.price, Cart.high_size.mpr (mem_disc.mp hy)]
    have l := k.send_lip 0 0 0 0 sy (small x hx)
    simp only [sub_self, abs_zero, max_self, mul_zero, zero_add] at l
    refine Cart.high_size.mp (fee.of_abs_le ?_)
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact l.trans (le_abs_self _)

end Home

open Bridge hiding venue
variable [Radii.Spec] [Ridge] [RawFamily] [Ell.KRespond]
variable [Loop] [Fleet] [Vista] [Table] [Gear]

/-- The private disk installation modelled on the gear. Only
the camera data (both sectors) remain to be chosen. -/
def shop (j : Center) (d : Camera) : Store where
  j := j
  lamp := Gear.lamp j
  key := Gear.key j
  camera := d
  frame := Gear.frame j
  chart := Gear.fire.space j Set.univ
  active := Gear.fire.active j

namespace Home
variable [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario]
variable {j : Center} (h : Home j)
include h

lemma realizes :
    Ward.Realizes (Gear.fire.space j RawVac.broad) (Gear.frame j) (Gear.fire.active j) venue := by
  rw [h.venue_eq]
  exact Gear.realizes _

variable [Loop.Layout] [Atlas.Geometry]

omit [Loop.Layout] in
lemma shows :
    Ward.Shows (Gear.fire.space j RawVac.broad) (Gear.frame j) (Gear.fire.active j)
      (Ward.weatherMetric (Gear.key j) venue) :=
  h.realizes.shows (Gear.fits _ _) (Gear.right _)

/-- The difference at weathered phases sees only the oscillatory part. -/
lemma tiny {Z} (hz : Z ∈ field j) (a a' t z) :
    let X := (Gear.lamp j).X Z t z
    Price (2 * hVal + 2 * τVal)
      (ground (Gear.key j) a X - ground (Gear.key j) a' X) := by
  have hZ := field_broad hz
  have f := Gear.fits j RawVac.broad
  have fr := f.frame.pane_frame ((Gear.ready j).mer hZ) z
  dsimp only [ground]
  rw [fr.conjugate.mp (h.shows.at_X f hZ ..), fr.conjugate.mp (h.shows.at_X f hZ ..),
    ← sub_mul, ← mul_sub]
  apply fr.inv.cost
  unfold Bridge.Fire.active RawVac.Flock.active
  rw [add_sub_add_left_eq_sub]
  exact (Gear.quality.peak _ _ _).sub (Gear.quality.peak _ _ _)

variable [AxK.Theory] [ArcTheory] [FourierTheory] [Aperture] [Entry]

lemma ground_spectrum :
    (Gear.lamp j).Spectrum (field j) stout (Function.uncurry (ground (Gear.key j))) := by
  have h := h.realizes.spectrum (Gear.fits _ _) (Gear.right _) (fun _ => (Gear.ready j).mer)
    (Gear.quality.active j).reg (by eprice []) h.broad_venue (fun x hx => h.upon.mink x (far x hx))
  exact h.restrict (fun _ => field_broad)

variable [SizeTheory] [Cap] [Echo] [Belt.Geometry] [ElemTheory] [IntegrationTheory]

theorem chalice : Chalice j (Gear.lamp j) (Gear.key j) := by
  have r : (Gear.lamp j).Ready (field j) stout :=
    { ((Gear.ready j).mono (by eprice [])) with
      mer := fun hz => (Gear.ready j).mer (field_broad hz)
      wide := fun hz => field_wide (by eprice []) hz }
  exact {
    X := Gear.X j
    ready := r
    good := ⟨r.mono stout_width, by
      show Ward.Strobe _ hall.mz; rw [h.hall_mz]; exact Gear.strobe _⟩
    key := Gear.right _
    ground := h.ground_spectrum
    tiny := h.tiny
    bottom := fun hz => (bottom h.placed hz).1
    depth := by
      rintro _ ⟨Z, hz, t, z, rfl⟩
      rw [Gear.X]
      exact (bottom h.placed hz).2 t z
    contains := fun hx => by
      obtain ⟨Z, hz, t, z, e⟩ := contains h.placed hx
      exact ⟨Z, hz, t, z, ((Gear.X ..).trans e).symm⟩ }

variable [Forecast.Ready] [Glide.Inner]

lemma roomy : Gear.Roomy j (cup j) := by
  refine ⟨h.placed.good, fun Z hz => ⟨?_, ?_⟩⟩
  · exact (Sleeve.size_le _).trans ((h.chalice.bottom hz).trans (by karith))
  · have g := Fleet.good (.disk j)
    rw [Glide.Ann.level, Glide.Ann.x, g.regular.a_one (g.position.orient.trans (ite_eq_right (by nofun))),
      one_mul, g.pdag]
    exact h.naked (h.chalice.depth ⟨_, hz, _, _, rfl⟩)

theorem globe (d : Camera) : (shop j d).globe.Ready where
  toGood := h.chalice.good
  cup := h.placed.good
  disk := rfl
  inside := h.chalice.region_field
  fits := Gear.fits j (region j)
  pos := Gear.pos j
  regular := ⟨h.ground_symm _, h.ground_spectrum.mono stout_width, h.ground_period _⟩
  shows := h.shows.restrict (fun _ hz => field_broad (h.chalice.region_field hz))
  raw := Gear.ward _ _ h.roomy

end Home
end Birth

open Birth
variable [Radii.Spec] [Ridge] [RawFamily] [Ell.KRespond] [Loop] [Fleet]
variable [Aperture] [Vista] [Table] [Bridge.Gear]
variable [Bell] [AlmanacTables] [Script] [Relay.Press] [Engine] [Early]
variable [D.Geo.Widget] [Pen.Press] [Pen.Chief]

/-- The installation including rescue credentials exists at private birth. -/
class Open : Prop where
  available [Desk] [Desk.Compact] [Scenario] (j : Center) :
    Home j → ∃ d : Camera, (shop j d).Admit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

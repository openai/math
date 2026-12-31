module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Forecasting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Validating edits: calibration

ADS dann. Here we provide the link from the G/E computing
environment to the apparatus for axial edits. We set up
from a small number of calibration fields; trip, axonometric
and seating conditions can be latched in separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine Pin

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {i : G.Issue} {z : Slip} {o : Office (volume i)}

local notation "bk" => volume i

/-- Calibration settings. -/
structure Plant (i : G.Issue) (z : Slip) (o : Office (volume i)) : Prop where
  legacy : Campaign.Legacy i z o.oracle
  page : i.y.page.Next z.page
  x : z.x = i.y.f
  width : o.wide = Campaign.width i.y
  lam : Price (-(volume i).w) i.h.lam
  vacuum (x) : Campaign.halo i x → Raw.E i.h.lam (backdrop (volume i)) x = 0
  shelter : Shelter o.a
  hot : o.Hot
  widens {e e'} : Running (volume i) e → e.Widens e' → Running (volume i) e' →
    (e.stage = .late ∨ e'.stage = .cut) → (o.hearth e).space ≤ (o.hearth e').space

namespace Plant
open scoped XPay
variable (v : Plant i z o)
include v

theorem fees : Fees o z where
  x := v.x
  next := v.page
  cost l := by rw [v.legacy.cost]; cases l <;> rfl
  width := v.legacy.width
  top := by
    unfold Book.pay Book.bill
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (Rung.le_top _ le_rfl) (f_pos bk).le).trans
    change i.y.f * (2*Rung.top i.y.page) ≤ _
    unfold Rung.top Year.P Year.p
    rw [show (1 : Year.Rank).val = 1 from rfl, show (1e49:ℝ) = 10^49 by norm_num]
    xpay i.y.pos [show i.y.page.Next z.year.menu from v.page,
      show z.year.x = i.y.f from v.x]

variable {e : Age} (run : Running (volume i) e)

theorem daily : Running bk e → Forecasting o e := fun run =>
  let val := run.1.showing (f_pos bk) o.toJar
  { running := run
    valid := val
    scalar := by
      intro f
      refine (v.hot.soft val Season.warm_valid).trans ?_
      rw [show o.scopes (e.showing _) .warm = climate bk e by
            rw [Office.scopes, ite_eq_right (show (e.showing o.toJar).program.stage ≠ Engine.Aurora.Stage.idle from run.2)]; rfl,
        v.width, v.legacy.width]
      exact and_comm
    blankDay := val.sound.x.1
    full := (v.hot.room (l := .bare) val Season.warm_valid).full
    widens := v.widens run
    cid := by rw [v.fees.width]; eprice [(bk).yr.pos] }

theorem halo {x} (hx : x ∈ (home o.a).zone) : Campaign.halo i x := by
  have h := mark_home v.shelter hx
  change Fuzzy |(bk).ann.level x| (10 * (bk).dial.Hdiam)
  rw [abs_of_pos h.pos]
  exact Fuzzy.of_le (by linarith only [h.le_H, h.pos])

theorem backdrop_eq (a) : Set.EqOn (o.oracle.venue a) (backdrop bk) (home o.a).zone :=
  fun _ hx => Matrix.ext (v.legacy.venue_exact _ _ (v.halo hx))

omit [Request] [Design] [Forecast] [E.Size] [Socket] v in
private theorem E_replace [Cal.ZoomTheory] {g g' : MF} {x}
    (h : HolAt g x) (e : g =ᶠ[nhdsZ x] g') (Λ) :
    Raw.E Λ g x = Raw.E Λ g' x := by
  have hx := mem_of_mem_nhdsZ e
  change g x = g' x at hx
  have n := Cal.niceM_zoom.mpr h
  unfold Raw.E EE.Spot.density Raw.vol
  rw [hx, EE.Spot.dm_congr n e, EE.Spot.ddm_congr n e]

include run in
theorem radial [Cal.ZoomTheory] [PinTheory] : Radial o e where
  shelter := v.shelter
  oracle := v.legacy.valid
  lesson := by
    have ⟨xt, xt'⟩ := run.1.width_time (f_pos bk)
    have ⟨xx, xx'⟩ := run.1.width_x (f_pos bk)
    apply PinTheory.lesson v.shelter _ xx
    · exact xt'.trans (by eprice [(bk).yr.pos])
    · exact xx'.trans (by eprice [(bk).yr.pos])
    · exact le_trans (by eprice [(bk).yr.pos]) xt
  dayX := (blank_pos bk).le.trans (v.daily run).blankDay
  met := (v.daily run).met
  width := v.fees.width
  lambda := by
    rw [v.legacy.lambda]
    exact v.lam.ofK.mono (by rw [v.shelter.width]; unfold Book.fare; eprice [(bk).yr.pos])
  venue := v.backdrop_eq
  vac a x hx := by
    obtain ⟨p,k⟩ := home_wide v.shelter
    rw [E_replace ⟨_, (v.legacy.valid.patch a x).hol⟩
      ⟨p, fun _ hy => v.backdrop_eq a (k x hx hy)⟩, v.legacy.lambda, v.vacuum x (v.halo hx)]
    rfl

theorem venue [RawTheory] (a l) : o.oracle.Ready l a (o.oracle.venue a) where
  symm := v.legacy.venue_symm a
  width := (v.legacy.venue_width.freeze a).mono
    (by rw [v.legacy.width]; eprice [i.y.pos])
  price := by rw [sub_self]; exact .zero

theorem terms :
    o.oracle.base ≤ budget bk ∧
    budget bk + 10^6 * o.oracle.w ≤ opening bk ∧
    opening bk + 10^6 * o.oracle.w ≤ deposit bk ∧
    ∀ l, deposit bk ≤ o.oracle.cost l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v.legacy.base]
    change _ ≤ i.y.f * i.y.page.v 224.8
    xpay i.y.pos [v.x, v.page]
  · rw [v.fees.width]
    eprice [(bk).yr.pos]
  · rw [v.fees.width]
    eprice [(bk).yr.pos]
  · intro l
    apply le_trans _ (v.fees.gift_le l)
    apply le_trans _ (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) v.legacy.valid.pos.le))
    unfold gift Book.pay Book.bill
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Rung.seed_le _ _) (f_pos bk).le) (by norm_num))
    eprice [(bk).yr.pos]

omit v [E.Size] [Socket] in
theorem earlier_depth (b : Book) {x} (hx : x ∈ earlier b) : 3*b.dial.Odiam ≤ b.ann.level x := by
  by_contra! h
  change Fuzzy (10*b.dial.Odiam) _ at hx
  have p := (ten_gap b).right.pos
  have k := (hx.trans_right h.le).two_mul (by linarith only [p])
  linarith only [p,k]

variable [AfterTheory] [Axis.Theory]
variable (g : Forge o e .wall)
include g

theorem absent {Y} (hy : Legal o e Y) :
    Same (earlier bk) (out o .second Y).F (out o .bare Y).F ∧
      ∀ a θ xp, xp ∈ o.oracle.Ω → xp.1 ∈ earlier bk →
        (out o .second Y).H a (θ,xp) = (out o .bare Y).H a (θ,xp) :=
  let w := g.hot hy .second
  ⟨fun a θ _ hx => (v.legacy.second_outside (w.ready a θ) (earlier_depth bk hx)).1,
   fun a θ _ hp hx => (v.legacy.second_outside (w.ready a θ) (earlier_depth bk hx)).2 _ hp⟩

end Plant

variable {b : Book} {a : Atlas b}

omit [Socket] [E.Size] in
theorem stable_fund (h : Shelter a) : b.PocketWide (fund a) := by
  intro p q s t hx mv eq
  simp only [fund, Set.mem_ofPred, h.shutter_level s, h.shutter_level t,
    h.shutter_admit_iff s, h.shutter_admit_iff t] at hx ⊢
  exact ⟨hx.1.perturb_right (floor_mark b).cost.low eq,
    hx.2.1.perturb h.edge_fund.right.cost.low eq,
    (ap_move (mv 3)).mp hx.2.2⟩

omit [Socket] in
theorem clean_of_clear {o : Office b} (v : Shelter o.a) {s} (clear : o.Clear s) : Clean o s := by
  intro a k hk w hw z hz hx
  exact clear a k hk w hw z hz ⟨hx.1.trans_left (by
    unfold floor
    have p := (floor_mark b).pos
    unfold floor at p
    linarith only [p]), (v.fund_zone hx).2.1⟩

namespace Plant

/-! ## From environment to edit wheel -/

variable [RawTheory] [VentTheory]
variable (v : Plant i z o) {e : Age} {t : Ret} (run : Running (volume i) e)
include v run

theorem forge (t_ok : t = .full → e.stage ≠ .late) : Forge o e t where
  sound := v.hot.sound
  place _ := v.hot.place (v.daily run).valid Season.warm_valid t_ok
  lit _ := v.hot.sound.lit (v.hot.place (v.daily run).valid Season.warm_valid t_ok)
  venue a := v.venue a _
  budget_ge := v.terms.1
  opening_ge := v.terms.2.1
  deposit_ge := v.terms.2.2.1
  cost_ge := v.terms.2.2.2

variable [Axis.Theory]

theorem both (tour : o.Tour) {e' : Age} (run' : Running bk e') {Y Y'}
    (h : Legal o e Y) (h' : Legal o e' Y') (l) :
    o.Exchange l Y.1 Y.2 (out o l Y) Y'.1 Y'.2 (out o l Y') :=
  let f := v.forge run (t := .wall) (by simp)
  let f' := v.forge run' (t := .wall) (by simp)
  tour.finish f.sound.toWarm
    (f.place l).toRoom (f.done h _) (f'.place l).toRoom (f'.done h' _)

theorem wheel [Cal.ZoomTheory] [PinTheory]
    (tour : o.Tour) (t_ok : t = .full → e.stage ≠ .late) :
    Wheel o e t :=
  let f := v.forge run t_ok
  { radial := v.radial run
    forge := f
    tour := tour
    finish := fun hy hz =>
      tour.finish f.sound.toWarm (f.place _).toRoom hy (f.place _).toRoom hz
    solve := fun hy hz =>
      tour.solve f.sound (f.place _) hy (f.place _) hz }

end Plant

/-! ## Security validation -/

variable {o' : Office b} {e : Age} [VentTheory]

theorem Forecasting.sentry (d : Forecasting o' e)
    (hot : o'.Hot) (u : o'.Guarded)
    (g : Gate b.page)
    (bare : g.Tile (e.showing o'.toJar) .bare)
    (second : g.Tile (e.showing o'.toJar) .second)
    (focus : g.focus = lobby b)
    (rail : g.Rail (e.showing o'.toJar) .wall (loiter b)) :
    Sentry o' e g :=
  let c := u.corner d.valid Season.warm_valid bare
  { valid := bare.toValid
    lane := fun _ => by rw [← focus]; exact bare.axis
    wide := by
      rw [← focus]
      exact ⟨_, fun _ hx _ p => bare.plate (High.price p) hx⟩
    bare := hot.sound.toWarm.warm c.room _
    second := hot.sound.toWarm.warm
      (u.corner d.valid Season.warm_valid second).room _
    localised := fun {y} hy hush =>
      c.small_CT (by simp) rail (f := Function.uncurry y) hy hush }

theorem Forecasting.security [FourierTheory] [Axis.Theory] [AfterTheory]
    [RawTheory] [GraftTheory] [BoilerTheory] [Cal.ZoomTheory]
    (d : Forecasting o' e)
    (hot : o'.Hot) (u : o'.Guarded) (y : Yard o' z) :
    Security o' e :=
  fun _ bare second focus rail =>
    (d.sentry hot u _ bare second focus rail).security y d.running

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

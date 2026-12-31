module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceWash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Exchange at compact steps

Passing the exposure test each way. The entrant at a positive age
has clearance where the selector is nonzero. The only parameters
here will be an individual offer (a survey and its optical
reading), and a charge zone (defined by a low enough survey
meter value).

See ADS, "Renewal of compact equations". This device lets the
next step read an interpolation claim as a fact about the carried
data itself, without having to preserve e.g. a chain of surveys
coming from multiple earlier preparations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Stage.Scenario Silo Wash

structure RateCard (R : Type) where
  zone : Set (Fin 4 → R)
  offer : Fare.Offer R

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Warden.Home] [Plate.Gallery]

def bill (p : Input) (s : Bus) : Fare.Card ℝ :=
  ⟨Warden.Home.bed p s,(Plate.Gallery.plate p.hall p.almanac s).H,
    Plate.Gallery.far p.hall p.almanac s⟩

def charge (r : RateCard ℝ) (p : Input) (s : Bus) : Prop :=
  Fare.TestAt p.almanac r.zone r.offer (bill p s)

def date (p : Hy Input) : Plate.Date :=
  ⟨p.toSite,p.hall,p.almanac⟩

variable [Zoom]

structure PriceList (o : Fare.Offer K) (r : Hy (RateCard ℝ)) : Prop where
  bed : Models o.g r.offer.g
  lamp : ModelsOn o.lamp r.offer.lamp Plate.band

private theorem PriceList.link {o : Fare.Offer K} {r : Hy (RateCard ℝ)}
    (h : PriceList o r)
    {p : Hy Input} {s : Hy Bus} {g : Fare.Cloth K} {pl : Plate K} {far sky : Plate.Fn K}
    (bed : Models g (Warden.Home.bed p s))
    (image : Plate.Image (date p) s pl far sky) :
    Fare.Link r.zone o (Fare.enter g pl far) r.offer (bill p s) :=
  Fare.link bed image.graph image.far_link h.bed h.lamp

variable [Script] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

section
variable [Forecast.Ready]
omit [Aperture] [Vista] [Warden.Home] [Plate.Gallery]

private theorem clock {i : ℤ} (hi : Calendar.Run i) {p : Hy Input}
    (link : (Calendar.slip i).toAlmanac.Link p.almanac) :
    Fare.Clock (Calendar.slip i) p.almanac :=
  ⟨link,mon_pos _,(Calendar.train hi).inherited_pos,.mon _,
    mul_pos (Calendar.slip i).year.f_pos (Nat.cast_pos.mpr ((Calendar.slip i).page.pos (by decide +kernel)))⟩

private theorem now : Fare.Clock y point.almanac :=
  clock Calendar.today Scenario.link_here

private theorem next : Fare.Clock z point.next.almanac :=
  clock Calendar.today.next (Scenario.link 1)

theorem round_now (pos : (y).age ≠ 0) {t} (h : Plate.Turn (y).time.inherited t) :
    Round (y).time.inherited (y).time.slow 0 t :=
  ⟨h,by rw [(Calendar.timing Calendar.today).slow_zero (by exact fun e => pos e.2)]
        simp⟩

end

variable [Cast] [Hand]

section

omit [Warden.Home] [Plate.Gallery] [Cast] [Hand]

theorem openOffer [Forecast.Ready] (pos : (y).age ≠ 0) {g H}
    (wage : Wage width hall y venue g) (ready : Ready width hall y H) (v) :
    Fare.OpenOffer y ⟨g v,H v⟩ where
  hours t ht x := by simpa [shift_eq] using wage.time (round_now pos ht) v x
  lamp t ht u hu := by simpa using ready.periods.round _ _ (round_now pos ht) v hu
  conic := ready.joint.conic v

end

/-- Surviving the exposure test, up to price and on selector support,
is a stepwise fact (contrast `charge`, tested in raw coordinates). -/
abbrev Survives [Shade] [TrayBed] [TrayPlate] (b : Bool) (v : K) (o : Fare.Offer K) :=
  Fare.Clear y {x | mask b x ≠ 0} (TrayBed.g v) (TrayPlate.p v) o

variable [Forecast.Ready]

section

variable [Shade] [TrayBed] [TrayPlate] [NomNow] [Warden.Tray]

theorem arrives [Room.Stamp] {b : Bool} {r : Hy (RateCard ℝ)} {g H v far sky}
    (pos : (y).age ≠ 0)
    (tray : Plate.Ready hall y TrayPlate.p)
    (marked : Plate.Tagged hall y (TrayPlate.p v) far sky)
    (image : Plate.Image (date point) Hand.old (TrayPlate.p v) far sky)
    (wage : Wage width hall y venue g) (ready : Ready width hall y H)
    (price : PriceList ⟨g v, H v⟩ r)
    (inside : ∀ x, mask b x ≠ 0 → ∀ a : Hy (Fin 4 → ℝ), Reads x a → Ev (a ∈ r.zone))
    (test : Ev (charge r point Hand.old)) :
    Survives b v ⟨g v, H v⟩ := by
  have maskfit : Shade.Fit ((y).x * c 92) (y).time.inherited (mask b) := by
    cases b
    · exact Room.Stamp.lower
    · exact Room.Stamp.upper
  have bed : Models (TrayBed.g v) (Warden.Home.bed point Hand.old) := by
    rw [Warden.Tray.const pos v]
    exact (Warden.Tray.mount pos).models
  have xp := (inv_pos.mpr now.pos).le
  refine Fare.enter_clear now (price.link bed image) ?_ (openOffer pos wage ready v) ?_ test ?_
  · exact {
      hours := fun t ht x => by
        simpa [shift_eq] using! Warden.Tray.paid.time (round_now pos ht) v x
      graph := fun t ht u hu => by
        simpa using! tray.graph_periods.round _ _ (round_now pos ht) v hu
      mark := marked.far_marker.time
      conic := tray.works.graph.conic v
      conic_mark := marked.far_marker.regular.conic
      tagged := marked.far_zero
      compact := fun u hu h => tray.compact v u hu (by unfold Plate.radius; linarith only [h,xp]) }

  · intro x hx t ht
    rw [← shift_eq]
    exact inside _ (by rw [maskfit.time ht]; exact hx)
  · intro x _ h
    have rm : 5 - (y).X⁻¹ ≤ Hall.radius x := by linarith only [xp,h]
    exact (Warden.Tray.paid.fake v x rm).trans (wage.fake v x rm).symm

end

/-- Closing, at a raw exposure of the following year. -/
theorem departs [Written] [OutBed] [OutPlate] [FarMark]
    {r : Hy (RateCard ℝ)} {o U sky}
    (bed : Models OutBed.g (Warden.Home.bed point.next Written.new))
    (image : Plate.Image (date point.next) Written.new OutPlate.p FarMark.far sky)
    (price : PriceList o r) (cover : Fare.Covers U r.zone)
    (paid : Fare.Leave z U (Fare.enter OutBed.g OutPlate.p FarMark.far) o) :
    Ev (charge r point.next Written.new) :=
  Fare.leave_test «next» (price.link bed image) cover paid

/-! ## Applying an egress mask -/

omit [Warden.Home] [Plate.Gallery] [Cast] [Hand]

section
omit [Aperture] [Vista] [Forecast.Ready]

private theorem tag_budget :
    0 ≤ (y).x * c 92 ∧ (y).x * c 92 ≤ (z).x * c 80 ∧ (y).x < (z).x := by
  change 0 ≤ Desk.xw 0 * c 92 ∧ Desk.xw 0 * c 92 ≤ Desk.xw 1 * c 80 ∧ Desk.xw 0 < Desk.xw 1
  eprice []

/-- Retreat of the radial cutoff window. -/
theorem taper_gap : 7 + 2 / (z).X ≤ 7 + 0.5 / (y).X := by
  have yp : 0 < (y).X := mon_pos _
  have zp : 0 < (z).X := mon_pos _
  have high : High (-(z).x) (4 * (y).X) := by
    have h := Price.mul (Price.ofNat 4) (ExactPrice.mon (-(y).x)).price
    rw [zero_add] at h
    exact h.high (neg_lt_neg tag_budget.2.2)
  have lt := high.abs_lt (show Low _ ((z).X) from (ExactPrice.mon _).low)
  rw [abs_of_pos zp, abs_of_pos (mul_pos (by norm_num) yp)] at lt
  exact add_le_add le_rfl ((div_le_div_iff₀ zp yp).mpr (by linarith only [lt]))

end

theorem tag {p : Plate K} {m : KV 4 → K}
    (h : Shade.Fit ((y).x * c 92) (y).time.inherited m)
    (disk : lane ≠ .main → ∀ x, m x = 1) [AxK.Theory]
    (quiet : ∀ u ∈ Plate.slit, m u.1 ≠ 1 → p.S u = 0) :
    Plate.FarTag hall z p (fun u => m u.1) where
  regular := by
    have t := h.width.comp (UniformZ.id (X:=Plate.Pt K)).fst (fun _ _ h => h.fst)
    refine Plate.Regular0.mono ?_ tag_budget.2.1
    have nn := tag_budget.1
    exact
      ⟨nn,fun {_} _ {_} _ => rfl,fun u _ => t.hol u,
       t.lifts.mono (Set.subset_univ _),
       fun u _ => (Price.one.of_le (h.bounds u.1).1 (h.bounds u.1).2).mono
         (neg_nonpos.mpr nn)⟩
  time t ht u _ := by
    simpa [Plate.shift,shift_eq] using
      h.time (Calendar.next_round Calendar.today ht).fast u.1
  spin :=
    if main : lane = .main then spin_trivial (mz main) _
    else fun _ _ _ _ => (disk main _).trans (disk main _).symm
  tag := quiet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

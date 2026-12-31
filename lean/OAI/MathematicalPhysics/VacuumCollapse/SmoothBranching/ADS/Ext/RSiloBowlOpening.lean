module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBowlBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Plain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Keep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Next
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# At the checkpoint

Here we check static solver eligibility, enter on income from
the preceding year and provide the basic banking lemma for the
next year. Also, parts of the bare and nominal accuracy argument.

## The nominal apron and eligibility

For the effective equation passes, we also need an apron estimate for
the year on entry: the nomination itself is approximately vacuum on
the arenas of interest. On the scan this follows from the bare income
and comparison with the entering soft metric. Close to the dividing
level (where the scan can miss) we can instead use exact quiet vacuum.
Here we include the checks on how *wide* this quiet region is. See also
`D.Dial` for annular scales.

We also check here that the snapshots for our static solvers qualify:
the bed is still in tolerance with each nomination when both
years are in play; special attention to qualification in the
annular band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section
noncomputable section
section
namespace Silo.Bowl.Hearth
open Ultra ZoomCalc Filter Cal EE.Spot Stage Stage.Scenario Warden

section
variable [Zoom] {a : Hall K} {w : ℝ} {x : K4}

/-- Central values are quiet. -/
theorem quiet (h : a.ann.Regular w)
    (hx : |a.level x| ≤ a.ann.a * a.ann.quiet / 3) :
    a.ann.Quiet (a.ann.pitch x) := by
  have hp := h.a.pos
  have r : |a.ann.pitch x - a.ann.pdag| ≤ a.ann.quiet / 3 := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_div_assoc, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    exact hx
  refine (abs_sub_le _ _ _).trans_lt ((add_le_add r h.pdag).trans_lt ?_)
  linarith only [h.quiet.pos]

theorem eventually_level (h : a.Sound w) {d : K} (hx : |a.level x| < d) :
    ∀ᶠ z in nhdsZ x, |a.level z| ≤ d := by
  have pos := sub_pos.mpr hx
  obtain ⟨q, hq⟩ := exists_low pos.ne'
  obtain ⟨p, hp⟩ := exists_gt (max w (q+w))
  refine ⟨p, fun z hz => ?_⟩
  have i := h.level_lip ((le_max_left ..).trans_lt hp) (mem_disc.mp hz).price
  have j := (i.high (lt_sub_iff_add_lt.mpr ((le_max_right ..).trans_lt hp))).abs_lt hq
  rw [abs_of_pos pos] at j
  exact (sub_le_sub_iff_right _).mp ((abs_sub_abs_le_abs_sub ..).trans j.le)

theorem low {z : K} (hz : T.Glide.Pos w z) : Low w z := by
  simpa only [inv_inv, neg_neg] using hz.inv.inv (inv_ne_zero hz.pos.ne')

theorem narrower {p q : ℝ} {s t : K}
    (hs : Price p s) (h : q < p) (ht : 0 < t) (l : Low q t) : s < t :=
  (le_abs_self _).trans_lt (((hs.high h).abs_lt l).trans_eq (abs_of_pos ht))

end

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]

local notation "y" => Calendar.slip 0
local notation "cabin" => (1000 * D.Dial.Hdiam (Slip.dial y))
local notation "rich" => (10000 * (Almanac.oldX (Slip.toAlmanac y) ^ 10)⁻¹)

/-! ## How much width -/

section
variable [Zoom] [Desk] [Calendar]

private theorem stipend_gap : 2 * stipend y < (y).x * D.Dial.startupW (y).oldPage := by
  have q : (1:ℝ) < (y).page.v 245 := Nat.one_lt_cast.mpr ((y).page.one_lt (by decide))
  have qp := zero_lt_one.trans q
  have h : ((y).page.v 245 : ℝ) ≤ ((y).page.v 245 : ℝ) ^ 90 := le_self_pow₀ q.le (by decide)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (y).pos.le qp h) zero_le_two) _
  eprice []

theorem cabin_price : Price (y).dialPrices.W cabin := by
  change Price _ (1000 * ((_ / 2) * mon (y).dialPrices.W))
  ezprice []

theorem startup_cabin (age : (y).age = 0)
    {a : Hall K} (r : a.ann.Regular (stipend y)) :
    cabin < a.ann.a * a.ann.quiet / 3 := by
  have p := cabin_price
  have rate : (y).dialPrices.W = (y).x * D.Dial.startupW (y).oldPage :=
    ite_eq_left (by simp [age])
  rw [rate] at p
  refine narrower p stipend_gap (div_pos (mul_pos r.a.pos r.quiet.pos) (by norm_num)) ?_
  simpa only [two_mul, sub_zero] using
    ((low r.a).mul (low r.quiet)).div (Price.ofNat 3) (by norm_num)

/-- Lip scale (also an ample width to cover the next D₀² band). -/
abbrev waist (k : ℤ) : K := ((Calendar.slip k).X ^ 10)⁻¹

theorem waist_pos (k : ℤ) : 0 < waist k := inv_pos.mpr (pow_pos (mon_pos _) _)

theorem waist_exact (k : ℤ) : ExactPrice (10 * Desk.xw k) (waist k) := by
  change ExactPrice _ ((mon (-Desk.xw k) ^ 10)⁻¹)
  simpa only [mul_neg, neg_neg, Nat.cast_ofNat] using ((ExactPrice.mon (-Desk.xw k)).pow 10).inv

theorem waist_anti : StrictAnti waist :=
  fun i j h => narrower (waist_exact j).price
    (mul_lt_mul_of_pos_left (Desk.xw_strictMono h) (by norm_num)) (waist_pos i) (waist_exact i).low

theorem waist_deep {k : ℤ} {d : K} (h : Price (D.Depth.W (Desk.xw k)) d) :
    d < waist k := by
  refine narrower h ?_ (waist_pos k) (waist_exact k).low
  unfold D.Depth.W D.Depth.D0
  rw [mul_comm 10, mul_left_comm (2 : ℝ)]
  exact mul_lt_mul_of_pos_left (by eprice []) (Desk.xw_pos k)

theorem waist_wide (k : ℤ) : 5 * (Calendar.slip k).nextDial.W < waist k :=
  waist_deep (((Price.ofNat 5).mul (Price.mon (D.Depth.W (Desk.xw k)))).mono (zero_add _).ge)

theorem waist_old {k : ℤ} (hk : -1 ≤ k) : waist k < rich :=
  lt_of_le_of_lt (waist_anti.antitone hk)
    (lt_mul_of_one_lt_left (waist_pos (-1)) (by norm_num))

theorem continuing_cabin (age : (y).age ≠ 0) : cabin < rich := by
  have p := cabin_price
  have rate : (y).dialPrices.W = D.Depth.W (y).old := ite_eq_right (by simp [age])
  have old : (y).old = Desk.xw (-1) := rfl
  rw [rate, old] at p
  exact lt_trans (waist_deep (k := -1) p) (waist_old le_rfl)

end

/-! ## At the step -/

attribute [local instance] Scenario.calendar

section

variable [Aperture] [Vista] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]
variable [Warden.Entry]

theorem rich_central : rich ≤ hall.ann.a * hall.ann.quiet / 3 :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num)
    (show 0 ≤ ((y).oldX ^ 10)⁻¹ from inv_nonneg_of_nonneg
      (pow_nonneg (mon_pos _).le _))) Entry.budget.gap

theorem cabin_central : cabin < hall.ann.a * hall.ann.quiet / 3 :=
  if h : (y).age = 0 then startup_cabin h Entry.budget.regular
  else (continuing_cabin h).trans_le rich_central

theorem cabin_quiet {x : K4} (hx : |hall.level x| ≤ cabin) :
    hall.ann.Quiet (hall.ann.pitch x) :=
  quiet Entry.budget.regular (hx.trans cabin_central.le)

theorem repair_band {k : ℤ} {x : K4} (hk : -1 ≤ k) (hx : |hall.level x| ≤ waist k) :
    repairK hall.ann venue x = hall.ann.gCart x :=
  Entry.budget.central x (hx.trans ((waist_old hk).le.trans rich_central))

variable [Cast] [Hand] [Archive] [NomNow] [Now]

theorem nom_germ (v : K) {x : K4} {w : ℝ} (h : hall.Sound w)
    (hx : |hall.level x| ≤ cabin) :
    NomNow.g v =ᶠ[nhdsZ x] hall.ann.gCart := by
  by_cases hy : (y).age = 0
  · rw [Now.zero hy v]
    exact (eventually_level h (hx.trans_lt cabin_central)).mono Entry.budget.central
  exact (eventually_level h (hx.trans_lt (continuing_cabin hy))).mono (Now.near v)

omit [Warden.Entry] in
theorem nom_band (v : K) {k : ℤ} {x : K4} (hk : -1 ≤ k) (hx : |hall.level x| ≤ waist k) :
    NomNow.g v x = hall.ann.gCart x :=
  Now.near v x (hx.trans (waist_old hk).le)

/-! ## Nominal vacuum -/

local notation "vacuum" => density hall.lam

variable [RawTheory]

omit [Warden.Entry] in
theorem nom_width (v : K) : UniformZ ((y).x * c 92) (NomNow.g v) :=
  Now.paid.width.freeze v

variable [ZoomTheory]

theorem nom_vacuum [T.Fill.Entry]
    (v : K) {x : K4} {w : ℝ} (h : hall.Sound w) (hx : |hall.level x| ≤ cabin) :
    vacuum (vol (NomNow.g v)) (NomNow.g v) x = 0 :=
  Raw.Plain.density_of_germ ⟨_, (nom_width v).hol x⟩ (Now.paid.healthy v x)
    (nom_germ v h hx) (T.Fill.Entry.holds.vacuum x (cabin_quiet hx))

variable [Home] [TrayBed] [Tray]

omit [Warden.Entry] in
theorem nom_delta (hΛ : Price 0 hall.lam) (v : K) (x : K4) :
    Price ((y).x * c 180)
      (vacuum (vol (TrayBed.g v)) (TrayBed.g v) x - vacuum (vol (NomNow.g v)) (NomNow.g v) x) := by
  have inc : (y).x * c 92 ≤ (y).x * c 93 := by eprice []
  have width : UniformZ ((y).x * c 93) (TrayBed.g v) := Tray.paid.width.freeze v
  have hw : 0 ≤ (y).x * c 93 := by eprice []
  refine (Raw.Plain.density_sub hw (hΛ.mono (neg_nonpos.mpr hw))
    (width.hol _) (fun z _ => Tray.paid.healthy v z)
    (((nom_width v).mono inc).hol _) (fun z _ => Now.paid.healthy v z)
    (fun z _ => Tray.pair v z)).mono ?_
  eprice []

/-- Apron estimate from a single bare receipt, at one point. -/
theorem nominal_apron [T.Fill.Entry]
    (v : K) {x : K4} {w : ℝ} (h : hall.Sound w) (hΛ : Price 0 hall.lam)
    (hx : |hall.level x| ≤ cabin ∨ Price ((y).f * (y).page.v 213)
      (vacuum (vol (TrayBed.g v)) (TrayBed.g v) x)) :
    Price ((y).x * c 180) (vacuum (vol (NomNow.g v)) (NomNow.g v) x) := by
  rcases hx with hx | hx
  · rw [nom_vacuum v h hx]
    exact Price.zero
  simpa only [sub_sub_cancel] using (hx.mono (by eprice [])).sub (nom_delta hΛ v x)

end

/-! ## The guest belt

Another use of these widths. Several of the soft metrics agree,
at the tolerance of even the next year's pens. Thus we can afford
both year tolerances from the respective nominals, as well as a
higher accuracy near the guest's region of influence.
-/

local notation "z" => Calendar.slip 1

section
variable [Zoom] [Desk] [Desk.Compact] [Calendar]

theorem moving_fee :
    (z).year.tol ≤ (y).year.cheap 0 / 2 := by
  simp only [Year.cheap, Year.p, Fin.val_zero, pow_zero, mul_one]
  eprice []

theorem mix_fee :
    (z).year.tol ≤ 3 * (y).year.P 31 := by
  eprice []

theorem warm_fee :
    (y).f ≤ (z).year.tol := by
  eprice []

omit [Desk.Compact] in
theorem next_fee :
    (z).year.tol ≤ (z).x * (z).page.v 225 := by
  eprice []

end

variable [Aperture] [Vista] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]
variable [Cast] [Hand] [TrayBed]

/-- Soft metric agrees with the incoming one through even next year's tolerance. -/
@[expose] def Banked (v : K) (g : Cloth K) : Prop :=
  ∀ x, Price (z).year.tol (g x - TrayBed.g v x)

omit [Aperture] [Vista] in
theorem banked_tray (v : K) : Banked v (TrayBed.g v) :=
  fun _ => by rw [sub_self]; exact Price.zero

theorem banked_mix [MixBed] [Mix] (v : K) : Banked v (MixBed.g v) :=
  fun x => (Mix.price v x).mono mix_fee

theorem banked_nom_next [NomNext] [Next] (v : K) : Banked v (NomNext.g v) :=
  fun x => (Next.pair v x).mono next_fee

theorem banked_out [NomNext] [OutBed] [Archive] [Home] [Written] [Keep] : Banked 0 OutBed.g :=
  fun x => (Keep.price x).mono next_fee

variable {v : K} {g : Cloth K}

omit [Aperture] [Vista] in
theorem Banked.later {h : Cloth K} (i : Banked v g)
    (p : ∀ x, Price ((y).year.cheap 0 / 2) (h x - g x)) :
    Banked v h :=
  fun x => ((p x).mono moving_fee).sub_trans (i x)

theorem Banked.next [NomNext] [Next] (i : Banked v g) (x : K4) :
    Price (z).year.tol (g x - NomNext.g v x) :=
  (i x).sub_trans (banked_nom_next v x).sub_symm

variable [NomNow] [Home] [Tray]

theorem Banked.now (i : Banked v g) (x : K4) :
    Price (y).year.tol (g x - NomNow.g v x) :=
  ((i x).mono ((show (y).year.tol ≤ (y).f by eprice []).trans warm_fee)).sub_trans
    ((Tray.pair v x).mono (by eprice []))

variable [Warden.Entry]

theorem Banked.warm (i : Banked v g) (x : K4) (hx : |hall.level x| ≤ waist 0) :
    Price (y).f (g x - hall.ann.gCart x) := by
  rw [← repair_band (by decide) hx]
  refine ((i x).mono warm_fee).sub_trans ?_
  refine (Tray.warm v x ?_).mono (by eprice [])
  exact (le_abs_self _).trans (hx.trans (le_mul_of_one_le_left (waist_pos 0).le (by norm_num)))

end Silo.Bowl.Hearth
end

/-! ## Offers

Checking eligibility for the static solver at milestones.
-/

section
namespace Silo.Bowl
open Ultra ZoomCalc Stage Stage.Scenario Warden Hearth

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables]
variable [Script] [FrontTheory]

attribute [local instance] Scenario.calendar

local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

theorem lambda_price [Zoom] [Desk] [Desk.Compact] [Scenario] : Price 0 hall.lam :=
  FrontTheory.conditions.coins.lam.price.mono (mul_nonneg
    (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)) zero_le_two)

-- waist covers area, Raw price conversion

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]
omit [T.Glide.Early] [FrontTheory]

theorem near_guest {i : ℤ} {x : K4} (hx : x ∈ D.G.area hall (Calendar.slip i)) :
    |hall.level x| ≤ waist i := by
  exact le_trans (by
    simpa only [map_one, show (4:K)+1 = 5 by norm_num] using hx.2 1 zero_lt_one)
    (waist_wide i).le

theorem warm_of_price {i : ℤ} {g : Cloth K}
    (h : ∀ x, |hall.level x| ≤ waist i → Price (Calendar.slip i).f (g x - hall.ann.gCart x)) :
    D.G.Warm hall (Calendar.slip i) (Call.tint g) :=
  fun x hx => Raw.Plain.price_sub_iff.mpr (h x (near_guest hx))
end

variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [RSky.Lamp] [Cast]
variable [TrayBed] [Warden.Entry] [Home]

section
variable [NomNow] [Tray] [CoatStore] [TrayCoat] [ClaspTray]

private theorem in_ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    inBundle.Ready false where
  slow := le_rfl
  fast := Finset.empty_subset _
  empty h := by cases h
  lambda := lambda_price
  healthy := Tray.paid.healthy
  width := Tray.paid.width.mono'
    (show (y).x * c 93 ≤ (y).year.B0 by eprice [])
  coat i hi := ClaspTray.pre.ready i hi 0
  now _ v := (banked_tray v).now
  ahead h := (Finset.not_nonempty_empty h).elim
  warm _ v := warm_of_price (banked_tray v).warm

theorem makeInTab [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
    [Foyer.Seal] [OneTable] : InTab where
  ready := in_ready
  offer := OneTable.annual.long
    ⟨.inl rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ rfl rfl in_ready

variable [MixBed] [Mix] [NomNext] [Next]

private theorem mix_ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    mixBundle.Ready false where
  slow := le_rfl
  fast := le_rfl
  empty h := by cases h
  lambda := lambda_price
  healthy := Mix.paid.healthy
  width := Mix.paid.width.mono'
    (show (y).x * c 99.95 ≤ (y).year.B0 by eprice [])
  coat := in_ready.coat
  now _ v := (banked_mix v).now
  ahead _ v := (banked_mix v).next
  warm _ v := warm_of_price (banked_mix v).warm

theorem makeMixTab [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
    [Foyer.Seal] [TwoTable] : MixTab where
  ready := mix_ready
  offer := TwoTable.duo ⟨.inl rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ rfl mix_ready

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Bowl.makeInTab SmoothBranching.ADS.Ext.Silo.Bowl.makeMixTab

section
variable [NomNow] [Tray] [MixBed] [Mix] [NomNext] [Next] [LastBed]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem last_ready
    (width : UniformZ ((y).x * c 160) (Function.uncurry LastBed.g))
    (healthy : ∀ v x, Healthy (LastBed.g v x))
    (cost : ∀ v x, Price ((y).year.cheap 0 / 2) (LastBed.g v x - MixBed.g v x)) :
    lastBundle.Ready true where
  slow := Finset.empty_subset _
  fast := le_rfl
  empty _ := rfl
  lambda := lambda_price
  healthy := healthy
  width := width
  coat _ h := (Finset.notMem_empty _ h).elim
  now h := (Finset.not_nonempty_empty h).elim
  ahead _ v := ((banked_mix v).later (cost v)).next
  warm _ v := warm_of_price ((banked_mix v).later (cost v)).warm
end

section
variable [NomNext] [Next] [OutBed] [Archive] [Written] [Keep]
variable [OutCoat] [ClaspOut]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem out_ready
    (warm : ∀ x, hall.level x ≤ 1000000 * ((z).X ^ 10)⁻¹ →
      Price ((z).f * (z).page.v 228) (OutBed.g x - repairK hall.ann venue x)) :
    outBundle.Ready false where
  slow := le_rfl
  fast := Finset.empty_subset _
  empty h := by cases h
  lambda := lambda_price
  healthy := Keep.paid.healthy
  width := Keep.paid.width.mono'
    (show (z).x * c 75 ≤ (z).year.B0 by eprice [])
  coat i hi := ClaspOut.pre.ready i hi 0
  now _ _ := banked_out.next
  ahead h := (Finset.not_nonempty_empty h).elim
  warm _ _ := warm_of_price fun x hx => by
    rw [← repair_band (by decide) hx]
    refine (warm x ?_).mono (by eprice [])
    exact (le_abs_self _).trans
      (hx.trans (le_mul_of_one_le_left (waist_pos 1).le (by norm_num)))

end
end Silo.Bowl
end

/-!
## Equation element of the compact checkpoint

Here we assemble the real predicate and its two transfers
(`Bridge`) with the geometry, calendar and rendered data.

* `income`: density and optical accuracy at each rank off a cut region.
* `enter`: open accuracy at the start of a year after the first one.
* `bank`: return accuracy to the checkpoint.
-/

section
open Ultra ZoomCalc

theorem Hall.Link.test [Zoom] {h : Hall K} {a : Hy (Hall ℝ)} (l : h.Link a)
    (hs : h.s ≠ 0) : h.TestLink a :=
  ⟨l.lane, fun _ hx _ e => l.ann.a.mul ((l.ann.pitch hx e).sub l.ann.pdag),
    l.off, l.eta, l.s, hs⟩

namespace Silo.Bowl
open Stage Stage.Scenario

theorem shiftT [Zoom] (t : K) (x : KV 4) : AxK.shiftT t x = x + Pi.single 0 t := by
  funext i
  cases i using Fin.cases <;> simp [AxK.shiftT, ktx, ksp]

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Loom]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [RSky.Lamp]
variable [Warden.Archive] [Plate.Gallery] [Glaze]

@[expose] def income (p : Input) (_t s : Bus) : Prop :=
  Check p.almanac p.hall (throughRaw (imprint p) (paper p s)) (Glaze.read p s)
    (Plate.Gallery.target p.hall p.almanac s)

stage_check income

variable [Script] [Cast] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

theorem collected [income.Read] (old : (y).age ≠ 0) :
    Ev (income point Cast.token Hand.old) := by
  have w := Calendar.today.prev old
  refine ((Ev.and w Hand.checkpoint)).mono ?_
  rintro _ ⟨h, k⟩
  exact income.Read.get _ _ _ (k (by omega))

variable [T.Glide.Early] [FrontTheory] [Forecast.Ready]
variable {r : Prize K KC} {p : Plate K} {f : ℤ → (Fin 4 → K) → K}

theorem enter [income.Read] (old : (y).age ≠ 0)
    (cover : ∀ i, ModelsOn (f i) (throughRaw (imprint point) (paper point Hand.old) i) Set.univ)
    (link : r.Link (Glaze.read point Hand.old))
    (plate : ModelsOn p.target
      (Plate.Gallery.target point.hall point.almanac Hand.old) Plate.band)
    (rad : ∀ x, hall.Scan (y).X 0.005 x → 2 < Hall.radius x ∧ Hall.radius x < 4)
    (per : ∀ t, Round (y).time.inherited (y).time.slow 0 t →
      Period r p t ∧ ∀ i x, f i (x + Pi.single 0 t) = f i x) :
    Entry y hall f r p := by
  have m := FrontTheory.conditions.margin Calendar.today
  have tm := Calendar.timing Calendar.today
  refine entry_of_check link_here m.X_pos m.X_exact tm.inherited_pos
    (FrontTheory.link.test m.s_pos.ne')
    cover link plate (collected old) rad (tm.slow_zero (fun h => old h.2)) ?_
  intro t ht
  obtain ⟨ep, er⟩ := per t ht
  exact ⟨ep, fun x => shiftT t x ▸ m.level_time t x, fun x => shiftT t x ▸ m.off_time t x, er⟩

theorem bank [Written]
    (tuck : Tuck z hall f r p)
    (cover : ∀ i, ModelsOn (f i)
      (throughRaw (imprint point.next) (paper point.next Written.new) i) Set.univ)
    (link : r.Link (Glaze.read point.next Written.new))
    (plate : ModelsOn p.target
      (Plate.Gallery.target point.next.hall point.next.almanac Written.new) Plate.band) :
    Ev (income point.next Hand.incoming Written.new) := by
  have c : Calendar.Run 1 := Calendar.run (by decide)
  have m := FrontTheory.conditions.margin c
  exact check_of_tuck (Scenario.link 1) m.X_pos m.X_exact (Calendar.timing c).inherited_pos
    (FrontTheory.link.test m.s_pos.ne') cover link plate tuck

end Silo.Bowl
end

/-! ## Checking what was stored -/

section
namespace Silo.Bowl
open Ultra ZoomCalc Stage Stage.Scenario Warden

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [RSky.Lamp]
variable [Archive] [Home] [CoatStore] [Foyer.Projector]

/-- Real querying routine: incoming or outgoing solver
on operands read from the state. -/
@[instance_reducible, expose] def makeGlaze : Glaze where
  read p s :=
    OneRender p.hall.lam (imprint p) (paper p s) (CoatStore.coat p s) (Home.bed p s)

attribute [local instance] makeGlaze

variable [T.Glide.Early] [Script]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [Foyer.Seal] [Foyer.Display]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

variable [Cast] [TrayBed] [FrontTheory]

section
variable [NomNow] [RenderTheory] [TrayCoat] [Tray] [ClaspTray] [InTab]

private theorem in_link [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (old : (y).age ≠ 0) (v : K) :
    (inPrize v).Link (Glaze.read point Hand.old) := by
  have h := Foyer.Display.link InTab.offer rfl v point.hall.lam
    (paper point Hand.old) (CoatStore.coat point Hand.old) (Home.bed point Hand.old)
    ((Reads.ofNat 3).neg.mul (FrontTheory.link.m.pow 2))
  have ep : @inBundle.t.print = (fun [UIdx] => imprint point) :=
    funext (fun _ => nowTicket_print old)
  rw [ep] at h
  refine h (RenderTheory.copy old v).lobby (ClaspTray.ink old v) ?_
  change Models (TrayBed.g v) _
  rw [Tray.const old v]
  exact (Tray.mount old).models

open Rotate

theorem makeCup : Cup where
  link := in_link
  period_time v t hr := by
    have hm : (Iso.az t 0).m = 1 := (Iso.m_az ..).trans Iso.azMat_zero
    have h : inBundle.Move id (y).time v v t 0 := by
      refine ⟨by simpa using hr, ?_, ?_, ?_⟩
      · rw [mul_zero, zero_div]; exact .zero
      · intro x _
        rw [hm, one_mul, Matrix.transpose_one, mul_one, Iso.pos_az_shift]
        simpa only [add_zero] using Tray.paid.time hr v x
      · intro i hi lane face neg time x
        rw [Iso.pos_az_shift, shiftT]
        simpa only [add_zero] using ClaspTray.pre.round i hi v 0 t hr lane face neg time x
    have hs := InTab.offer.sync h
    constructor
    · intro x
      have hc : (Iso.az t 0).mc = 1 := by
        refine Matrix.ext fun i j => ?_
        simp only [Iso.mc, hm, Matrix.of_apply, Matrix.one_apply]
        split <;> simp
      simpa only [Iso.mat, hc, one_mul, Matrix.transpose_one, mul_one,
        Iso.pos_az_shift, shiftT] using! hs.density x
    · intro r hb
      simpa only [hm, Matrix.one_mulVec, Fin.tail_cons, Iso.pos_az_shift, shiftT]
        using! hs.graph r.1 r.2 hb

end

section
variable [NomNext] [Warden.Entry] [Next] [NextTable] [OutBed] [OutCoat]
variable [Written] [ExitTheory] [Keep] [ClaspOut] [ClaspSeal]

theorem out_link [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (warm : ∀ x, hall.level x ≤ 1000000 * ((z).X ^ 10)⁻¹ →
      Price ((z).f * (z).page.v 228) (OutBed.g x - repairK hall.ann venue x)) :
    outPrize.Link (Glaze.read point.next Written.new) := by
  have f : outBundle.Form (fun _ => 0) ahead ahead :=
    ⟨.inr ⟨0, rfl⟩, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  exact Foyer.Display.link (NextTable.annual.long f rfl rfl (out_ready warm)) rfl 0
    point.next.hall.lam (paper point.next Written.new)
    (CoatStore.coat point.next Written.new) (Home.bed point.next Written.new)
    ((Reads.ofNat 3).neg.mul (FrontTheory.link.m.pow 2))
    ExitTheory.copy.lobby ClaspSeal.ink Keep.mount.models
end

end Silo.Bowl
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Bowl.makeGlaze SmoothBranching.ADS.Ext.Silo.Bowl.makeCup

/-! ## The bare warranty

Year entrance includes some accuracy across the arena, on account
of the first layer having no cut. At a modest price both fields can
be read from the bare metric as well.
-/

section
namespace Silo.Bowl
open Ultra ZoomCalc Stage Stage.Scenario Warden EE.Spot

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [RSky.Lamp]
variable [T.Glide.Early] [Script] [Cast]
variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

variable [NomNow] [TrayBed] [TrayCoat] [TrayPlate]

section
variable [Foyer.Seal] [InTab]
variable [Cal.ZoomTheory] [LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem bare
    (entry : EntryHere)
    (v : K) (x : K4)
    (bottom : current.through (-1) v x = -20)
    (scan : hall.Scan (y).X 0.005 x) :
    Price ((y).f * (y).page.v 213)
      (density hall.lam (vol (TrayBed.g v)) (TrayBed.g v) x) ∧
    ∀ ξ, ξ ⬝ᵥ ξ = 1 → hall.Cone (hall.coneWidth (y).X 0.005) x ξ →
    Price ((y).f * (y).page.v 213)
      ((TrayPlate.p v).target (x, ξ) - OpticK.root (TrayBed.g v x) ξ) := by
  have first := entry v 0 x scan (bottom.le.trans (by norm_num))
  have hp : (y).f * (y).page.v 213 ≤ 54.49 * (y).year.p 0 := by eprice []
  have hw : (y).f * (y).page.v 213 ≤ Bundle.wage (z).year := by eprice []
  have f := InTab.offer.film.frame v
  constructor
  · rw [← Raw.Plain.price_iff, ← Raw.Plain.E_map _ ⟨_, f.body.hol x⟩ (f.healthy x).det_neg]
    have ee : Price (54.49 * (y).year.p 0) (inBundle.E v x) := first.1
    simpa only [sub_sub_cancel] using! (ee.mono hp).sub ((InTab.offer.bare v x).mono hw)
  · intro ξ hu hc
    exact ((first.2 ξ hu hc).mono hp).sub_trans
      ((f.price_read (Hall.TestRender.exactPrice_unit hu)).mono hw)
end

end Silo.Bowl
end

/-! ## Plate periods

On slit phase space, a family has separately the required screw
and rotation periods iff it is invariant under the simultaneous
actions.
-/

namespace Plate
open ZoomCalc

variable [Zoom]

private theorem pure_spin (θ : K) (z : Pt K) : rigid 0 θ z = rot θ z := by
  simp [rigid, shift]

private theorem pure_shift (t : K) (z : Pt K) : rigid t 0 z = shift t z := by
  unfold rigid rot
  simp only [Function.comp_apply, ← Rotate.Iso.azMat_mulVec_eq_rot, Rotate.Iso.azMat_zero,
    Matrix.one_mulVec]
  have e : ksp (ktx 0 z.2) = z.2 := by ext; simp [ksp, ktx]
  rw [e]

private theorem swap_shift (t θ : K) (z : Pt K) :
    rigid t θ z = rot θ (shift t z) := by
  refine Prod.ext ?_ rfl
  funext i; fin_cases i <;> simp [rigid, shift, rot, AxK.rot]

variable [Request] [Design] [Forecast]
variable {a : Hall K} {y : Slip} {f : Family K} {w : ℝ} {P : Suite K} {v v' t θ : K}

theorem Periods.like (h : Periods a y f)
    (hr : Round y.time.inherited y.time.slow (v' - v) t) (ht : Turn a.mz θ) :
    Like t θ (f v) (f v') := by
  intro z hz
  rw [swap_shift, h.spin v' θ ht (shift t z) hz]
  simpa using h.round _ _ hr v hz

theorem periods_of_like
    (h : ∀ v v' t θ, Round y.time.inherited y.time.slow (v' - v) t → Turn a.mz θ →
      Like t θ (f v) (f v')) :
    Periods a y f where
  round d t hr v z hz := by
    rw [← pure_shift]
    exact h v (v+d) t 0 (by simpa) (by simp [Turn]) z hz
  spin v θ ht z hz := by
    rw [← pure_spin]
    exact h v v 0 θ (by rw [sub_self]; exact .zero) ht z hz

theorem Currency.alike (h : Currency w a y P)
    (hr : Round y.time.inherited y.time.slow (v' - v) t) (ht : Turn a.mz θ) :
    Alike t θ (P v) (P v') :=
  ⟨h.mix_periods.like hr ht, h.graph_periods.like hr ht⟩

theorem Currency.target_periods [Theory] (h : Currency w a y P) :
    Periods a y fun v => (P v).target := by
  refine periods_of_like fun v v' _ _ hr ht => ?_
  exact (Theory.reading (Theory.valid h.works v)).equiv (Theory.valid h.works v') (h.alike hr ht)

end Plate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

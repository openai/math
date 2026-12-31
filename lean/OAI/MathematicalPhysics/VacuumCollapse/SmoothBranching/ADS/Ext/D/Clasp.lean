module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Pressed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Arch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerJunction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Era
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Next
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Traversing both stations

ADS `dann` (Accuracy on the extension) through `dstations`.
Here we prove the station-traversal results of `D/Saga`.

* Switch to the lower station surrogate: eligibility via
  regularity, rotations and health from the metric wages.
* Compose emission and junction results; switch back.
* Earning reach: from station output or by retention turned
  into agreement above the apron.
* Two plate births with room; bookings towards the handover,
  including space for a further edit.

The geometry is helpful: in particular, the depth range for
the stations here fits at a tiny fraction of the current-year
plate hem scale. But even the *exit* level is well above the
plate hem scale for the **incoming** (new) year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clasp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith
open ZoomCalc Ultra

section
variable [Request] [Design] [Forecast] [Zoom]

variable (r : Purse)

/-- The apron above which we can use the earnings of the offer. -/
abbrev apron := 0.09 * r.z.dial.Ldiam

/-- Exit level of the junction station. -/
abbrev rim := J.Ride.front r

abbrev bandPrice := (J.Ride.param r).fy (0.34 * (J.Ride.param r).w)

/-- The support allowed for metric edits. -/
def strip : Set K4 :=
  {x | r.h.level x ∈ Set.Icc (-0.5 * r.z.dial.Ldiam) (0.05 * r.z.dial.Ldiam)}

/-- Information about the two-year transition. -/
structure Reach : Prop where
  valid : r.Valid
  wide : doorWide r.z.year r.deck
  yX : ExactPrice (-r.y.x) r.y.X
  posZ : 0 < r.z.X
  zX : ExactPrice (-r.z.x) r.z.X
  link : r.z.x = r.y.year.f
  seq : r.z.Sequence
  delta : r.z.dialPrices.δ = r.z.x * db r.y.page
  ann : r.h.ann.Regular r.z.dialPrices.χ
  gap : 1e6 * Plate.hem r.y.X < r.h.ann.a * r.h.ann.quiet / 3
  reef (x) : r.h.ann.Near (r.h.ann.pitch x) → |r.h.R x - 0.005| ≤ 0.00001
  time {t} : Plate.Turn r.z.time.inherited t → Plate.Turn r.y.time.merged t

/-! ## Depths

We spell out some strict scale separation via valuation prices. -/

omit [Request] [Design] [Forecast] in
private theorem of_gap {p q : ℝ} {x y : K} (hx : Price p x) (hy : ExactPrice q y)
    (pos : 0 < y) (gap : q < p) : |x| < y :=
  ((hx.high gap).abs_lt hy.low).trans_eq (abs_of_pos pos)

omit [Request] [Design] [Forecast] in
private theorem sep {p q : ℝ} {x y : K} (hx : Price p x) (hy : ExactPrice q y)
    (pos : 0 < y) (gap : q < p) (n : ℕ) : (n : K) * |x| < y :=
  calc (n : K) * |x| = |(n : K) * x| := by rw [abs_mul, Nat.abs_cast]
       _ < y := of_gap ((Price.natCast n).mul hx) hy pos (by simpa)

omit [Request] [Design] [Forecast] in
private theorem hem_price {x : K} {w : ℝ} (hx : ExactPrice (-w) x) :
    ExactPrice (10 * w) (Plate.hem x) := by
  simpa [Plate.hem] using (hx.pow 10).inv

theorem rim_pos : 0 < rim r := mon_pos _

namespace Reach

variable {r} (t : Reach r)
include t

theorem budget :
    10 * r.y.x < 2 * r.z.dialPrices.δ ∧
    2 * r.z.dialPrices.δ < bandPrice r ∧
    bandPrice r < (J.Ride.param r).frontCost ∧
    (J.Ride.param r).frontCost < r.z.x * 10 := by
  rw [t.delta, t.link]
  simp only [bandPrice, J.Params.frontCost, J.Params.β, J.Params.w, J.Params.fy, J.Params.v]
  eprice [r.y.pos]

theorem ld_quiet : r.z.dial.Ldiam < Plate.hem r.y.X :=
  (le_abs_self _).trans_lt (of_gap r.z.L_price.price (hem_price t.yX)
    (inv_pos.mpr (pow_pos t.valid.pos _)) t.budget.1)

theorem narrow {x : K} (hx : Price (bandPrice r) x) :
    |x| < 1e-16 * r.z.dial.Ldiam := by
  have h := sep hx r.z.L_price r.z.L_pos t.budget.2.1 10000000000000000
  norm_num at h
  karith [h]

theorem rim_small : rim r < 1e-16 * r.z.dial.Ldiam :=
  (le_abs_self _).trans_lt <|
    t.narrow ((ExactPrice.mon _).price.mono t.budget.2.2.1.le)

theorem a_rim : 40 * r.z.dial.a < rim r := by
  have h := sep r.z.dial_a.price (.mon _) (rim_pos r) t.budget.2.2.2 40
  simpa [abs_of_pos r.z.dial_a_pos] using! h

theorem hem_rim : 10 ^ 7 * Plate.hem r.z.X < rim r := by
  have pos : 0 < Plate.hem r.z.X := inv_pos.mpr (pow_pos t.posZ _)
  have h := sep (hem_price t.zX).price (.mon _) (rim_pos r)
    (t.budget.2.2.2.trans_eq (mul_comm _ _)) (10 ^ 7)
  simpa only [abs_of_pos pos, Nat.cast_pow, Nat.cast_ofNat] using! h

theorem inv_y : r.y.X⁻¹ < 1 := by
  exact (le_abs_self _).trans_lt <|
    of_gap t.yX.inv.price ExactPrice.one zero_lt_one (by simpa using r.y.pos)

theorem aperture : r.h.coneWidth r.z.X (-0.02) ≤ r.port 0.33 := by
  refine add_le_add le_rfl ?_
  rw [div_eq_mul_inv, div_eq_mul_inv,
    ← Rat.cast_ofScientific (K := ℝ), map_ratCast, Rat.cast_ofScientific]
  have g : r.y.x < r.z.x := by rw [t.link]; eprice [r.y.pos]
  have i := sep t.zX.inv.price t.yX.inv (inv_pos.mpr t.valid.pos) (by simpa) 10
  rw [abs_of_pos (inv_pos.mpr t.posZ)] at i
  norm_num at i
  karith [i, inv_pos.mpr t.posZ]

/-! ## Visibility of support -/

variable {x : K4}

theorem far (hx : 2 * r.z.dial.Hdiam < r.h.level x) : x ∉ strip r := by
  intro h
  have hi : r.z.dial.Ldiam ≤ r.z.dial.Hdiam := (t.seq.diam_bounds .low).2
  karith [hi, hx, h.2, r.z.L_pos]

omit t in
theorem upper (hx : Fuzzy (apron r) (r.h.level x)) : x ∉ strip r := by
  intro h
  unfold apron at hx
  have w := (hx.trans_right h.2).coeff
    (mul_nonneg (by karith) r.z.L_pos.le) (show 1 < (3 / 2 : ℝ) from by karith)
  rw [map_div₀, map_ofNat, map_ofNat] at w
  karith [w, r.z.L_pos]

theorem tight (hx : Price (bandPrice r) (r.h.level x)) : x ∈ strip r := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (t.narrow hx)
  constructor <;> karith [lo, hi]

omit t in
theorem box_strip : r.box r.wall ⊆ strip r := by
  rintro x ⟨h, k⟩
  unfold Purse.wall at k
  constructor <;> karith [h, k]

omit t in
theorem box_deck : r.box r.wall ⊆ r.deck := by
  rintro x ⟨h, k⟩
  apply Dial.mem_door h
  exact k.trans (mul_le_mul_of_nonneg_right (by karith) r.z.L_pos.le)

private theorem quiet (hx : x ∈ strip r) :
    |r.h.level x| ≤ r.h.ann.a * r.h.ann.quiet / 2 := by
  rw [abs_le]
  constructor <;> karith [hx.1, hx.2, t.ld_quiet, t.gap]

theorem reef_strip (hx : x ∈ strip r) : r.h.R x < 85 / 1000 := by
  have h := t.reef x (t.ann.quiet_near (Door.quiet t.ann (t.quiet hx)))
  karith [le_abs_self (r.h.R x - 0.005), h]

theorem radius (hx : x ∈ strip r) : Hall.radius x ≤ 4 := by
  obtain ⟨h, k⟩ := t.ann.locus (Door.tube t.ann (t.quiet hx))
  have cy : AxK.cylrad x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := K.sq_sqrt (by positivity)
  have it : |AxK.cylrad x| ≤ 31 / 10 := by
    rw [abs_lt] at h; exact abs_le.mpr (by constructor <;> karith [h.1, h.2])
  have py := pow_le_pow_left₀ (abs_nonneg _) it 2
  have pz := pow_le_pow_left₀ (abs_nonneg _) k.le 2
  rw [sq_abs] at py pz
  apply le_of_sq_le_sq _ (by karith)
  change K.sqrt _ ^ 2 ≤ _
  rw [K.sq_sqrt (show 0 ≤ Hall.spatialPart x ⬝ᵥ Hall.spatialPart x from
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))]
  unfold dotProduct Hall.spatialPart
  rw [Fin.sum_univ_three]
  change x 1 * x 1 + x 2 * x 2 + x 3 * x 3 ≤ _
  karith [cy, py, pz]

theorem down (hx : 5 - r.y.X⁻¹ ≤ Hall.radius x) : x ∉ strip r := by
  intro h
  karith [hx, t.radius h, t.inv_y]

/-! ## Through the plate edits -/

variable {a p q d : Plate K}

theorem clock {f} (h : Plate.Time r.y.time.merged f) :
    Plate.Time r.z.time.inherited f :=
  fun _ k => h _ (t.time k)

theorem axial (axis : r.Axis (4 * rim r) q) {z : Plate.Pt K} (hz : z ∈ Plate.slit)
    (hx : |r.h.level z.1| ≤ 4 * rim r) : Plate.AxialAt q.H z := by
  rw [abs_le] at hx
  apply axis _ hz
  exact ⟨by karith [t.rim_small, r.z.L_pos, hx.1], hx.2⟩

omit t in
private theorem paid
    (patch : r.Patch r.wall p q)
    (kp : r.Keel 0.68 (r.width 75) p)
    (kq : r.Keel 0.33 (r.width 77) q)
    (h : Plate.Paid (r.width 180) (p.S - a.S)) :
    Plate.Paid (r.width 180) (q.S - a.S) := by
  intro z hz
  refine Price.sub_trans ?_ (h z hz)
  by_cases hx : z.1 ∈ r.box r.wall
  · have low : r.width 180 ≤ r.stipend 0.33 := by eprice [r.z.pos]
    exact ((kq.small z hz (box_deck hx)).sub <|
      (kp.small z hz (box_deck hx)).mono (r.stipend_mono (by karith))).mono low
  · rw [← (patch z (Plate.band_subset_slit hz) hx).1, sub_self]
    exact Price.zero

theorem wall_low : r.wall < Plate.floorLevel r.y.X := by
  unfold Plate.floorLevel Purse.wall
  karith [t.ld_quiet, r.z.L_pos]

/-- Plate handover. The two births are made while traveling from entry
to rim. Let the wake passage onward use the same mixer but update the
comparison plate. -/
theorem redeem [Block] {rule : Plate.Rule} {day : Plate.Date}
    (kp : r.Keel 0.68 (r.width 75) p)
    (charge : Plate.Paid (r.width 180) (p.S - a.S))
    (compact : Plate.Confined r.y.X p.S)
    (zone : ∀ z ∈ Plate.slit, Plate.Zone r.h r.y.X z.1 → p.H z = a.H z)
    (high : ∀ z ∈ Plate.slit, 85 / 1000 ≤ r.h.R z.1 → p.H z = a.H z)
    (axis : ∀ z ∈ Plate.slit, r.h.R z.1 ≤ Plate.seam r.z.X →
      ¬ Plate.Zone r.h r.y.X z.1 → Plate.AxialAt p.H z)
    (births : r.Skein rule day r.wall (4 * rim r) p q)
    (kq : r.Keel 0.33 (r.width 77) q)
    (calm : r.Calm (4 * rim r) q)
    (valid : Plate.Valid (r.width 79) d)
    (clock : Plate.Time r.z.time.inherited d.H)
    (spin : Plate.Spin r.h.mz d.H)
    (eq : d.S = q.S)
    (patch : r.Patch (4 * rim r) q d)
    (endAxis : r.Axis (4 * rim r) d) :
    Plate.Handover rule day r.h r.y r.z a d := by
  have finish := births.finish patch endAxis t.valid
  have keep := finish.patch
  refine ⟨valid, eq.symm ▸ t.clock kq.timeS, clock, eq.symm ▸ kq.spinS, spin,
    eq.symm ▸ paid births.patch kp kq charge, ?_, ?_, ?_, ?_,
    finish.finale t.wall_low.le (fun z hz _ => axis z hz) t.valid⟩
  · intro z hz k
    have off : z.1 ∉ r.box r.wall := by
      intro h
      apply t.down _ (box_strip h)
      unfold Plate.radius at k
      karith [k]
    rw [← (keep z hz off).1, compact z hz k]
  · rw [eq]
    intro z hz k
    exact calm z hz (k.trans (by karith [t.hem_rim, rim_pos r]))
  · intro z hz k
    rw [← (keep z hz (fun h => t.wall_low.not_ge (k.2.1.trans h.2))).2, zone z hz k]
  · intro z hz k
    rw [← (keep z hz (fun h => (t.reef_strip (box_strip h)).not_ge k)).2, high z hz k]

/-! ## Doors and agreement -/

theorem entry : 40 * r.z.dial.a ≤ 1e-14 * r.z.dial.Ldiam :=
  t.a_rim.le.trans <| by karith [t.rim_small, r.z.L_pos]

theorem starts : r.start ≤ rim r :=
  le_trans (mul_le_mul_of_nonneg_right (by karith) r.z.dial_a_pos.le) t.a_rim.le

theorem reach_apron : 3 * rim r ≤ apron r := by
  unfold apron
  karith [t.rim_small, r.z.L_pos]

omit t in
theorem door (hx : r.h.level x ∈ Set.Icc (rim r) (apron r)) : x ∈ r.door (rim r) :=
  Dial.mem_door hx.1 (hx.2.trans <| mul_le_mul_of_nonneg_right (by karith) r.z.L_pos.le)

/-- Above the apron the plate targets still agree on the band.
Off deck we use agreement *everywhere* off deck and that when you
start on deck the plate transformations can't take you off it. -/
theorem target [ArcTheory] [Plate.Theory]
    (kp : r.Keel 0.68 (r.width 75) p)
    (patch : r.Patch r.wall p q)
    (kq : r.Keel 0.33 (r.width 77) q)
    {z} (hz : z ∈ Plate.band) (hx : Fuzzy (apron r) (r.h.level z.1)) :
    p.target z = q.target z := by
  have wd := r.wide t.wide
  by_cases h : z.1 ∈ r.deck
  · have lo := t.starts.trans (show rim r ≤ apron r by
      karith [t.reach_apron, rim_pos r])
    have door := r.wide (t.valid.door_wide (.of_le lo))
    exact kp.keep (by karith) r.width_le_78 wd door
      (Dial.door_anti (.of_le (mul_le_mul_of_nonneg_right (by karith) r.z.L_pos.le)))
      kq.valid
      (fun _ hz hz' => patch _ (Plate.band_subset_slit hz)
        (fun i => upper hz'.1 (box_strip i)))
      hz ⟨hx, h.2⟩
  · exact (kp.moor (by karith) r.width_le_78 wd).off kq.valid
      (fun _ hz h => patch _ (Plate.band_subset_slit hz) (fun i => h (box_deck i))) hz h

/-! ## Two tier bookkeeping -/

omit t in
private theorem charge (r : Purse) (j : Year.Rank) : r.z.year.p j ≤ r.z.year.p 31 := by
  have h : 0 ≤ r.z.year.f * r.z.year.menu.v 234.5 :=
    mul_nonneg r.z.year.f_pos.le (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by karith) (show _ ≤ 31 by omega)) h

omit t in
theorem top_le (r : Purse) (j : Year.Rank) :
    54.8 * r.z.year.p j ≤ r.z.year.P 31 := by
  have hp := r.p_pos.trans_le (charge r 0)
  calc
    _ ≤ 54.8 * r.z.year.p 31 := mul_le_mul_of_nonneg_left (charge r _) (by karith)
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by karith) hp.le

omit t in
theorem basic_le (r : Purse) (x : K4) :
    55.1 * r.z.year.p 0 ≤ r.tier 0.33 x :=
  LE.le.trans (mul_le_mul_of_nonneg_right (by karith) r.p_pos.le)
    (r.le_tier (by karith) (by karith) x)

omit t in
theorem gold_le (hx : ¬ r.inAp x) :
    8.3 * r.z.year.P 31 ≤ r.tier 0.33 x := by
  rw [Purse.tier, ite_eq_right hx]
  exact mul_le_mul_of_nonneg_right (by karith) r.P_pos.le

omit t in
/-- Price to check for the rescanned award. For higher rank, reach through
all the short-chord cells of rank zero makes the scan inapplicable in
the inner aperture; there we only need the rank-zero price. -/
theorem rescanned_le (j : Year.Rank) (inner : r.inAp x → j = 0) :
    54.8 * r.z.year.p j ≤ r.tier 0.33 x := by
  by_cases k : r.inAp x
  · rw [inner k]
    exact le_trans (mul_le_mul_of_nonneg_right (by karith) r.p_pos.le) (basic_le _ _)
  · exact (top_le _ _).trans (le_trans (le_mul_of_one_le_left r.P_pos.le (by karith))
      (gold_le k))

end Reach

/-! ## Metrics -/

open Rotate Silo
open scoped Matrix ComplexConjugate

abbrev coin := r.z.x * r.z.page.v 225

variable (venue : Cloth K) (nom : K → Cloth K)

/-- Metric reference field inputs, including data helpful for the
switch between compact-step and station rotations. -/
structure Base : Prop extends Reach r where
  mink (x) : 6 ≤ Hall.radius x → venue x = keta 4
  healthy (v x) : Healthy (nom v x)
  cast (a : Sky) (x) : r.active.venue a x =
    (Breeze.base a.turn (nom (a 2)) x).map KC.ofK

/-- Wages for metrics en route to the station. -/
structure Slice (w : Wind r.active) (b : K → Cloth K) : Prop where
  gross : Warden.Gross (r.width 75) r.h r.y.time venue (5 - r.y.X⁻¹) b
  price (v x) : Price (coin r) (b v x - nom v x)
  cast (v x) : w.g v x = (b v x).map KC.ofK
  blank : w.f = 0

theorem coin_pos : 0 < coin r := by
  eprice [r.z.pos]

omit [Request] [Design] [Forecast] in
private theorem breeze_map (i : Iso) (f : Cloth K) (x) :
    (Breeze.base i f x).map KC.ofK = i.unmat ((f (i.pos x)).map KC.ofK) := by
  change (i.mᵀ * _ * i.m).map (algebraMap K KC) = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rfl

omit [Request] [Design] [Forecast] in
private theorem match_iff {i : Iso} {f g : Cloth K} :
    NomMatch i Set.univ f g ↔ Breeze.base i g = f := by
  constructor
  · intro h
    funext x
    rw [Breeze.base, h (Set.mem_univ x)]
    simp only [mul_assoc, i.orth]
    rw [mul_one, ← mul_assoc, i.orth, one_mul]
  · rintro rfl x -
    rw [Breeze.base]
    simp only [mul_assoc, i.orth']
    rw [mul_one, ← mul_assoc, i.orth', one_mul]

variable {r venue nom} {w : Wind r.active} {b : K → Cloth K}

theorem Base.health [Warden.LowTheory] (t : Base r venue nom)
    {v x} {g : RM} (symm : g.IsSymm) (h : Price (coin r) (g - nom v x)) : Healthy g :=
  (t.healthy v x).transfer symm (h.high (coin_pos r))

namespace Slice

variable (h : Slice r venue nom w b)
include h

private theorem metric (a : Sky) (x) :
    w.metric a x = (Breeze.base a.turn (b (a 2)) x).map KC.ofK := by
  rw [breeze_map, Wind.metric, Iso.pull, h.cast]

private theorem program (a : Sky) : w.program a = 0 := by
  funext i x
  rw [Wind.program, h.blank]
  rfl

theorem beats : w.Beats .entered r.y.time r.h.mz := by
  intro a ha k
  change w.metric (a + k) = w.metric k ∧ _
  refine ⟨?_, by rw [h.program, h.program]⟩
  have e : Breeze.base a.turn (b ((k + a) 2)) = b (k 2) :=
    match_iff.mp (Passport.wage_nomMatch h.gross
      (show Round r.y.time.inherited r.y.time.slow ((k + a) 2 - k 2) (a 0) by
        rw [Pi.add_apply, add_sub_cancel_left]; exact ha.round) ha.spin)
  funext x
  rw [add_comm, h.metric, h.metric, Sky.turn_add, Breeze.base_trans, e]

theorem ready [ElemTheory] (t : Base r venue nom) : r.Ready 30 .entered w where
  lo := by karith
  hi := le_rfl
  beats := h.beats
  g_symm a x := by
    rw [h.metric]
    apply Matrix.IsSymm.map
    unfold Breeze.base Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (h.gross.symm ..).eq, ← mul_assoc]
  g_real a x i j := by
    rw [h.metric, Matrix.map_apply]
    simp
  paired a := by
    rw [h.program]
    intro i x
    exact map_zero _
  g_joint := by
    simp only [Cadence.project, h.metric]
    have far : ∀ v x, 6 ≤ Hall.radius x → b v x = keta 4 :=
      fun v x hx => (h.gross.fake v x (by karith [hx, inv_pos.mpr t.valid.pos])).trans
        (t.mink x hx)
    have H := Breeze.base_width h.gross.width far (by eprice [r.z.pos])
    exact UniformZ.matrix fun i j => (H.entry i j).ofK
  f_joint i := by
    simp only [h.program]
    exact UniformZ.const 0
  g_price a := price_pi_iff.mpr fun x => by
    rw [Pi.sub_apply, h.metric, t.cast, breeze_map, breeze_map]
    unfold Iso.unmat
    rw [← sub_mul, ← mul_sub]
    apply t.valid.unmat
    apply price_matrix_iff.mpr
    intro i j
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← KC.ofK_sub]
    exact (price_matrix_iff.mp (h.price _ _) i j).ofK
  f_price a i := by rw [h.program]; exact Price.zero
  awakens a i x := by rw [h.program]; exact fun ne => (ne rfl).elim

end Slice

/-- A station traversal for metrics. We compare the raw output bed
against both reference and input beds. -/
structure Trip (r : Purse) (venue : Cloth K) (nom : K → Cloth K) (w : Wind r.active)
    (b : K → Cloth K) (w' : Wind r.active) : Prop where
  base : Base r venue nom
  slice : Slice r venue nom w b
  ready : r.Ready 16 .merged w'
  keep (x) : x ∉ strip r → w'.g 0 x = w.g 0 x

abbrev bed (r : Purse) (w : Wind r.active) : Cloth K :=
  fun x => (w.g 0 x).map KC.re

namespace Trip

variable {w' : Wind r.active} (h : Trip r venue nom w b w')

include h

theorem cast (x) : w'.g 0 x = (bed r w' x).map KC.ofK := by
  ext i j : 1
  have e := h.ready.g_real 0 x i j
  rw [Cadence.project_zero, Wind.metric_zero] at e
  apply KC.ext
  · rw [Matrix.map_apply, KC.ofK_re]
    rfl
  · rw [Matrix.map_apply, KC.ofK_im]
    have p := congrArg KC.im e
    simp only [KC.conj_im] at p
    karith [p]

theorem same (x) (k : x ∉ strip r) : b 0 x = bed r w' x :=
  Matrix.map_injective KC.ofK_injective (((h.slice.cast _ _).symm.trans (h.keep x k).symm).trans
    (h.cast _))

theorem price (x) : Price (coin r) (bed r w' x - nom 0 x) := by
  have e := price_pi_iff.mp (h.ready.g_price 0) x
  rw [Pi.sub_apply, Cadence.project_zero, Wind.metric_zero, h.base.cast, Sky.turn_zero,
    Breeze.base_ident, h.cast] at e
  apply price_matrix_iff.mpr
  intro i j
  have p := price_matrix_iff.mp e i j
  rw [Matrix.sub_apply, Matrix.map_apply, Matrix.map_apply, ← KC.ofK_sub] at p
  simpa only [KC.ofK_re] using! p.re

theorem close (x) : Price (coin r) (bed r w' x - b 0 x) :=
  (h.price x).sub_trans (h.slice.price _ _).sub_symm

private theorem invariant {t θ : K} (ht : Plate.Turn r.z.time.inherited t)
    (hθ : IntK (r.h.mz * θ / (2 * K.pi))) :
    NomMatch (Iso.az t θ) Set.univ (bed r w') (bed r w') := by
  have p := h.ready.beats.metric (a := ![t, θ, 0])
    ⟨hθ, rfl, h.base.time ht⟩
  apply match_iff.mpr
  funext x
  refine Matrix.map_injective KC.ofK_injective ?_
  dsimp only
  rw [breeze_map, ← h.cast, ← h.cast]
  exact congrFun p x

omit h [Request] [Design] [Forecast] in
private theorem shift_zero (x : K4) : AxK.shiftT 0 x = x := by
  simp [AxK.shiftT]

theorem gross : Warden.Gross (r.width 75) r.h r.z.time venue (5 - r.y.X⁻¹)
    (fun _ => bed r w') where
  width := by
    have h' := h.ready.g_joint.comp
      (w := r.width 75) (f := fun y : K × K4 => (0, y.2))
      ((UniformZ.const _).pair UniformZ.id.snd)
      (by
        intro x y hy
        rw [disc_prod] at hy ⊢
        exact ⟨by simp, hy.2⟩)
    simp only [Cadence.project_zero, Wind.metric_zero] at h'
    exact UniformZ.matrix fun i j => (h'.entry i j).re
  symm _ x := by
    have s := h.ready.g_symm 0 x
    rw [Cadence.project_zero, Wind.metric_zero] at s
    exact s.map _
  fake _ x hr := (h.same _ (h.base.down hr)).symm.trans (h.slice.gross.fake _ _ hr)
  time {_ t} hs _ x := by
    have p := h.invariant (θ := 0) hs.fast (by simp) (Set.mem_univ x)
    have rx := Passport.az_pos 0 0 x
    rw [Iso.az_zero, Iso.pos_ident, shift_zero] at rx
    rw [Passport.az_pos, Passport.az_mat, ← Passport.az_mat 0 0,
      Iso.az_zero, Iso.m_ident, ← rx, Matrix.transpose_one, one_mul, mul_one] at p
    exact p
  axial hz _ x := by
    have p := h.invariant (t := 0) (by simp [Plate.Turn]) hz (Set.mem_univ x)
    rwa [Passport.az_pos, shift_zero, Passport.az_mat] at p

end Trip
end

/-! ## The actual two-year reach -/

open Silo Stage Stage.Scenario
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

section
variable [TrayBed] [Forecast.Ready] [T.Fill.Entry] [Warden.Next] [WalletTheory]

theorem actual [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Base Clip.purse venue NomNext.g where
  valid := WalletTheory.valid
  wide := WalletTheory.deckWide
  yX := .mon _
  posZ := mon_pos _
  zX := .mon _
  link := (Calendar.f_eq 0).symm
  seq := WalletTheory.seq
  delta := WalletTheory.delta
  ann := WalletTheory.regular
  gap := T.Fill.Entry.gap 1 Calendar.today.next
  reef := T.Fill.Entry.holds.reef
  time {t} h := by
    have rr := Calendar.roll Calendar.today
    rw [show (0 : ℤ) + 1 = 1 by rfl] at rr
    change Plate.Turn (Calendar.slip 1).time.inherited t at h
    have i := rr.mul h
    have d : Calendar.Run 1 := Calendar.today.next
    rw [← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ (Calendar.train d).inherited_pos.ne'] at i
    exact i
  mink _ hx := T.Fill.Entry.holds.mink _ ((by karith : (4 : K) ≤ 6).trans hx)
  healthy := Warden.Next.paid.healthy
  cast _ _ := rfl

end

open Clip (purse)
local notation "u" => rim purse

/-! ## Station entrance

We switch from full effective fields to the station surrogates,
including across the parameter spine for the vacuum price. -/

section Local
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
variable {b : K → Cloth K} {χ : K} {w : Wind purse.active} {p : Plate K}

theorem Slice.cut [Warden.LowTheory] [ElemTheory] (h : Slice purse venue NomNext.g w b)
    (t : Base purse venue NomNext.g) : Cape.Cut .entered w b where
  stage := .inl ⟨rfl, h.blank⟩
  ready := (h.ready t).mono (by karith) (by karith)
  link := h.cast
  healthy v x := t.health (h.gross.symm v x) (h.price v x)
  width := h.gross.width
  price := h.price

theorem Trip.cut [Warden.LowTheory] {w'} (h : Trip purse venue NomNext.g w b w') :
    Cape.Cut .merged w' (fun _ => bed purse w') where
  stage := .inr rfl
  ready := h.ready
  link _ := h.cast
  healthy _ x := h.base.health (h.gross.symm 0 x) (h.price x)
  width := h.gross.width
  price _ := h.price

variable [E.Size] [G.Maker]

theorem Slice.note (h : Slice purse venue NomNext.g w b) (v : K) :
    Cape.note .entered w b v = Saga.offerPrize b v := by
  change PlainPrize hall.lam ahead.toTicket (ahead.ledger v) (Coat.ofWind w v) (b v) = _
  erw [Coat.ofWind_eq_zero (by rw [h.blank]; rfl)]

section
variable [Relay.Loom] [LastBed]

theorem slice (h : Saga.Bid w p χ b) (blank : w.f = 0) :
    Slice purse venue NomNext.g w b :=
  ⟨h.gross, h.nom, h.cast, blank⟩

variable [Warden.LowTheory] [ElemTheory] [Sleeve]

theorem enter [LastPlate] [RawTheory] (t : Base purse venue NomNext.g)
    {w} (h : Saga.Offer w p) :
    (∀ χ, purse.Storm (Saga.entry purse) 0.68 30 .entered (w χ)) ∧
    purse.Lee (Saga.entry purse) 0.68 (purse.width 75) (w 0) p := by
  have high : (0.68 : ℝ) ≤ 1 := by karith
  have sub : purse.door (Saga.entry purse) ⊆ purse.door (40 * purse.z.dial.a) :=
    Dial.door_anti (.of_le t.entry)
  constructor
  · intro χ
    obtain ⟨b, bid⟩ := h.bid χ
    have s := slice bid (h.blank χ)
    refine (s.ready t).rest t.valid fun v x hx => ?_
    have p := (s.cut t).deal.vac (sub hx) high v
    rw [s.note] at p
    simpa only [sub_sub_cancel] using (bid.vac v x hx).sub p
  · obtain ⟨b, bid⟩ := h.bid 0
    have s := slice bid (h.blank 0)
    refine ⟨h.keel, fun x hx => ?_⟩
    have i := (s.cut t).deal.tie (sub hx) high
    rw [s.note] at i
    exact ((bid.fits rfl x hx).tie i).2

end

/-! ## Station exit -/

variable {q : Plate K} {w' : Wind purse.active} {x : K4}

variable [Warden.LowTheory] [Sleeve]

/-- Door exchange. -/
theorem Trip.transfer (h : Trip purse venue NomNext.g w b w')
    (storm : purse.Storm u 0.33 16 .merged w')
    (lee : purse.Lee u 0.33 (purse.width 77) w' q)
    (hx : hall.level x ∈ Set.Icc u (apron purse)) {fee : ℝ}
    (cost : fee ≤ purse.tier 0.33 x) :
    (Saga.prize w').Fits hall (hall.coneWidth purse.z.X (-0.02)) fee q x := by
  have here := Reach.door hx
  have vac := storm.pays 0 x here
  rw [Cadence.project_zero] at vac
  have both : (purse.prize .surrogate w').Fits hall (purse.port 0.33)
      (purse.tier 0.33 x) q x :=
    ⟨price_matrix_iff.mp vac, lee.pays x here⟩
  have tied := both.tie (h.cut.deal.tie
    (Dial.door_anti (.of_le h.base.a_rim.le) here) (by karith)).symm
  exact tied.mono h.base.aperture cost

variable [Relay.Loom] [Scope.Ahead] [Cape.Ahead] [WalletTheory] [LastBed]
variable [ElemTheory] [ArcTheory] [Plate.Theory]

/-- Rescanned award. Above apron, inherit; below apron,
use the stations. -/
theorem Trip.award (h : Trip purse venue NomNext.g w b w')
    (bid : Saga.Bid w p 0 b)
    (keel : purse.Keel 0.68 (purse.width 75) p)
    (patch : purse.Patch purse.wall p q)
    (storm : purse.Storm u 0.33 16 .merged w')
    (lee : purse.Lee u 0.33 (purse.width 77) w' q)
    (hx : u ≤ hall.level x) :
    Saga.Upper (Saga.prize w') q x := by
  intro j scan budget
  rcases le_total (apron purse) (hall.level x) with hi | lo
  · have tie := Scope.Arch.tie (h.slice.cut h.base) h.cut
      (fun y hy => h.same y (Reach.upper hy)) (Fuzzy.of_le hi)
    rw [h.slice.note] at tie
    have top := (Reach.top_le purse j).trans (le_mul_of_one_le_left purse.P_pos.le
      (show (1 : ℝ) ≤ 100 from by karith))
    have keep := (bid.upper rfl x (.of_le hi) j scan budget).tie (tie.mono top)
    refine keep.change_plate (fun ξ un _ => ?_)
    rw [h.base.target keel patch lee.toKeel (Purse.band un x) (.of_le hi), sub_self]
    exact Price.zero
  · refine h.transfer storm lee ⟨hx, lo⟩ (Reach.rescanned_le (r := purse) j fun inner => ?_)
    by_contra k
    have rank : 0 ≤ (j.val : ℤ) - 1 := by
      have : j.val ≠ 0 := fun e => k (Fin.ext e)
      omega
    have see : 9 ≤ ahead.through ((j.val : ℤ) - 1) 0 x :=
      Scope.Ahead.view.through .low (fun lt => by cases lt) rank
        ((mul_nonpos_of_nonpos_of_nonneg (by karith) purse.z.L_pos.le).trans
          ((rim_pos purse).le.trans hx))
        (lo.trans (mul_le_mul_of_nonneg_right (by karith) purse.z.L_pos.le))
        (inner.mono purse.z.dial_Δ_pos.le (show (190 : K) + 12 ≤ 240 from by karith))
        0
    exact (by karith : (0.977 : K) < 9).not_ge (see.trans budget)

variable [LastPlate] [Plate.Rules] [J.Anchor.Oracle] [J.Trainer.Lease]

/-- Traverse both stations and prepare a consignment for departure. -/
theorem send [Campaign.Pressed] [Quiver] [F.Fire] [J.Junction]
    (t : Base purse venue NomNext.g) : ∃ w q, Saga.Consign w q := by
  obtain ⟨w, p, offer, material⟩ := Campaign.Pressed.offer
  obtain ⟨b, bid⟩ := offer.bid 0
  obtain ⟨storm, lee⟩ := Quiver.enter offer
  obtain ⟨wJ, pJ, admit, edit, keep⟩ := F.Fire.emit material storm lee offer.axis
  obtain ⟨z, q, out, editJ⟩ := J.Junction.advance admit
  have births := edit.trans editJ t.valid
  have keel := out.lee.toKeel
  have tr : Trip purse venue NomNext.g (w 0) b z :=
    ⟨t, slice bid (offer.blank _), out.storm.toReady, fun x hx =>
      (out.same x (fun k => hx (t.tight k))).1.trans (keep x hx)⟩
  refine ⟨z, q, {
    storm := out.storm
    voucher := out.voucher
    anchor := out.anchor
    cast := tr.cast
    gross := tr.gross
    price := tr.price
    last := fun x => (tr.close x).sub_trans (bid.last x rfl)
    far := fun x hx => (tr.same x (t.far hx)).symm.trans (bid.far x rfl hx)
    upper := fun _ => tr.award bid offer.keel births.patch out.storm out.lee
    inlet := fun x hx =>
      tr.transfer out.storm out.lee ⟨hx.1, hx.2.trans t.reach_apron⟩ (Reach.basic_le purse x)
    gold := fun _ hx k =>
      tr.transfer out.storm out.lee ⟨hx.1, hx.2.trans t.reach_apron⟩ (Reach.gold_le k)
    lee := out.lee
    calm := out.calm
    time := t.clock keel.timeH
    axis := births.axis
    axial := fun _ => t.axial births.axis
    remote := ?_
    redeem := fun _ => t.redeem offer.keel offer.paid offer.compact offer.zone offer.high
      offer.axial births keel out.calm
  }⟩
  intro z hz hx
  obtain ⟨i, j⟩ := births.patch z hz (fun h => t.far hx (Reach.box_strip h))
  obtain ⟨a, b⟩ := offer.far z hz hx
  exact ⟨i.symm.trans a, j.symm.trans b⟩

end Local

/-! ## Assembly -/

variable [TrayBed] [Forecast.Ready] [T.Fill.Entry] [Warden.Next] [WalletTheory]
variable [Relay.Loom] [E.Size] [G.Maker] [LastBed] [LastPlate]
variable [Warden.LowTheory] [ElemTheory] [Sleeve]

theorem quiver [RawTheory] : Quiver where
  enter h := by
    have fee : (0.65 : ℝ) ≤ 0.68 := by karith
    obtain ⟨storm, lee⟩ := Clasp.enter actual h
    exact ⟨fun χ => (storm χ).weaken (.of_le le_rfl) fee,
      lee.mono actual.valid (.of_le le_rfl) fee le_rfl⟩

variable [Scope.Ahead] [Cape.Ahead] [ArcTheory] [Plate.Theory]
variable [Plate.Rules] [J.Anchor.Oracle] [J.Trainer.Lease]
variable [Campaign.Pressed] [Quiver] [F.Fire] [J.Junction]

@[instance_reducible]
def coat : OutCoat where
  f := Coat.ofWind (send actual).choose 0

section
attribute [local instance] coat

theorem ferry : Ferry where
  ready := by
    intro _ _ _ _ _
    obtain ⟨p, hp⟩ := (send actual).choose_spec
    exact ⟨_, p, hp, rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Clasp.quiver
  SmoothBranching.ADS.Ext.D.Clasp.coat
  SmoothBranching.ADS.Ext.D.Clasp.ferry

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clasp

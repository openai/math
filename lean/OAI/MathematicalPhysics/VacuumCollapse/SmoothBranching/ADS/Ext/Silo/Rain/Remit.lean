module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Keep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Torque
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

/-!
# Issuing real convergence and optical tests

ADS.
Passing from estimates in a single compact generation, at the desk,
to real tests on the metric:

* the sums of changes can converge, with the desired derivative estimates;
* quiet annulus comparison (using zoom linkage);
* bare equation (transferring the density price);
* overlaps;
* optical integrals (second part; see `warmed`).

The arena Lipschitz estimates and specific inputs like
`VacuumPrice` and `Heat` are parameters here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false
open scoped FastInstances FastInstances.Elementwise

@[expose] public section
noncomputable section

section
open Set Function Filter Ultra ZoomCalc Desk
open scoped ContDiff Matrix.Norms.Elementwise

variable [Zoom]

open OfScientific in
theorem real_decimal (n : ℕ) (b : Bool) (e : ℕ) :
    K.real (ofScientific n b e) = ofScientific n b e := by
  simpa only [Rat.cast_ofScientific] using map_ratCast K.real (ofScientific n b e)

open OfScientific in
theorem reads_dec {n : ℕ} {b : Bool} {e : ℕ} :
    Reads (ofScientific n b e : K) (ofScientific n b e) :=
  real_decimal .. ▸ Reads.real _

/-- Moderate test arguments on the shell. -/
theorem window_reads {p : Hy (V 4)} {T : Hy ℝ} (hT : Moderate T)
    (hp : Ev (p ∈ shell)) (ht : Ev (|p 0| ≤ T)) :
    ∃ z : Fin 4 → K, Reads z p := by
  have b : Ev (‖p‖ ≤ T + 3.2602) := by
    filter_upwards [hp, ht] with _ h hp
    have ht' := (abs_nonneg _).trans hp
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    induction i using Fin.cases with
    | zero => exact hp.trans (le_add_of_nonneg_right (by norm_num))
    | succ j =>
      exact (norm_le_pi_norm (Hall.spatialPart p) j).trans ((norm_le_rad _).trans
        (h.2.le.trans (le_add_of_nonneg_left ht')))
  exact (Moderate.of_bound (x := ‖p‖) (hT.add (.const 3.2602)) (by eprice [b])).exists_norm_value

/-- Existence of a moderate real time period of a special form
(`2π` times a positive integer). -/
def hasPeriod (g : Hy (Cloth ℝ)) : Prop :=
  ∃ r : Hy ℝ, Moderate r ∧ Ev (0 < r ∧ (∃ n : ℤ, r = n) ∧ periodic g (2 * Real.pi * r))

namespace hasPeriod
variable {g g' : Hy (Cloth ℝ)}

theorem sub (h : hasPeriod g) (h' : hasPeriod g') :
    hasPeriod (g - g') := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  refine ⟨r*r', hr.mul hr', ?_⟩
  filter_upwards [h, h'] with _ ⟨rp, ⟨n, hn⟩, per⟩ ⟨rp', ⟨n', hn'⟩, per'⟩
  refine ⟨mul_pos rp rp', ⟨n*n', by rw [Int.cast_mul, hn, hn']⟩, periodic.sub ?_ ?_⟩
  · rw [← mul_assoc, mul_comm _ r', hn', ← zsmul_eq_mul]
    exact per.zsmul n'
  · rw [mul_left_comm, hn, ← zsmul_eq_mul]
    exact per'.zsmul n

theorem cong (h : hasPeriod g) (he : Ev ((g : Cloth ℝ) = g')) : hasPeriod g' := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨_, hr, ?_⟩
  filter_upwards [he,h] with _ he hh
  rw [← he]
  exact hh

/-- Testing jet estimates at moderate arguments suffices on the whole
infinite-time shell. -/
theorem shell_bound {k : Hy ℕ} {C : Hy ℝ} (h : hasPeriod g)
    (b : ∀ (z : Fin 4 → K) (p : Hy (V 4)), Reads z p → Ev (jnorm k g p ≤ C)) :
    Ev (∀ p ∈ shell, jnorm k g p ≤ C) := by
  obtain ⟨r, hr, h⟩ := h
  have hb : Ev (∀ p ∈ shell, |p 0| ≤ 2 * Real.pi * r → jnorm k g p ≤ C) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun ht => ?_
    obtain ⟨z, hz⟩ := window_reads ((Moderate.const _).mul hr) hp ht
    exact b z p hz
  filter_upwards [h, hb] with _ ⟨rp, _, per⟩ hb'
  exact per.jnorm_bound (by positivity) hb'

end hasPeriod

/-- Representation and crude analyticity of one metric at a step;
around any center we can use Arc estimates at width `w`, and our
real field is a tame model. -/
structure Bands (w : ℝ) (f : Cloth K) (g : Hy (Cloth ℝ)) : Prop where
  model : ModelsOn f g univ
  tame : TameZ g (univ : Set (Fin 4 → K))
  period : hasPeriod g
  hol z : Hol f (disc w z)

namespace Bands
variable {u w : ℝ} {f f' : Cloth K} {g g' : Hy (Cloth ℝ)}

theorem reads (h : Bands w f g) {z : Fin 4 → K} {p : Hy (V 4)} (hp : Reads z p) :
    Reads (f z) (g p) := h.model (mem_univ _) hp

theorem sub (h : Bands w f g) (h' : Bands w f' g') :
    Bands w (f-f') (g-g') where
  model _ _ _ hp := (h.reads hp).sub (h'.reads hp)
  tame := h.tame.sub h'.tame
  period := h.period.sub h'.period
  hol z := (h.hol z).sub (h'.hol z)

theorem cong (h : Bands w f g) (he : Ev ((g : Cloth ℝ) = g')) :
    Bands w f g' where
  model _ _ _ hp := (h.reads hp).congr (he.mono fun e => congrFun e _)
  tame := h.tame.congr fun _ _ _ _ => he.mono fun e => congrFun e.symm _
  period := h.period.cong he
  hol := h.hol

theorem weaken (h : Bands w f g) (hu : w ≤ u) :
    Bands u f g :=
  ⟨h.model, h.tame, h.period, fun z => (h.hol z).mono (disc_anti hu)⟩

theorem draws (h : Bands w f g) (z : Fin 4 → K) :
    DrawsAt f g z := h.model.drawsAt h.tame ⟨0, subset_univ _⟩

variable [TransferTheory]

/-- Pricing real jets. -/
theorem cost {k : ℕ} {q : ℝ} (h : Bands w f g) (b : ∀ z, Price u (f z))
    (e : ∀ n : ℕ, n ≤ k → q < u - n*w) :
    Ev (∀ p ∈ shell, jnorm k g p ≤ stepR q) := by
  apply h.period.shell_bound
  intro z p hp
  have hm : ModelsOn f g (disc w z) := fun _ _ _ hr => h.reads hr
  have r := hm.rate_of_hol (h.tame.mono (subset_univ _)) (h.hol z) (fun z _ => b z)
  have hr : Ev (∀ n ∈ Finset.Iic k, ‖iteratedFDeriv ℝ n g p‖ ≤ stepR q) := by
    refine (eventually_all_finset _).mpr fun n hn => ?_
    have hr := (r mem_disc_self hp n).2
    change Ev (‖iteratedFDeriv ℝ n g p‖ ≤ stepR q)
    eprice [hr, e n (Finset.mem_Iic.mp hn)]
  exact hr.mono fun hb => jnorm_le_iff.mpr fun n hn => hb n (Finset.mem_Iic.mpr hn)

end Bands

/-! ## Change test -/

open Warden Stage Stage.Scenario
attribute [local instance] Scenario.calendar
local notation "Y" => Calendar.slip 0

section

variable [Request] [Design] [Forecast] [Desk]

theorem due_eq (q : ℚ) :
    Ev (due here q = stepR (xy 0 ((menu 0).v q))) := by
  filter_upwards [pow_X 0 ((menu 0).v q), page_eq] with _ h hp
  rw [Mark.shift_zero, Real.rpow_neg here.X_pos.le, Real.rpow_natCast] at h
  rw [due, hp, h]

theorem moderate_X : Moderate here.X :=
  (moderate_stepR _).congr (X_eq.mono fun h => h.symm)

theorem change_test [Compact] [TransferTheory]
    {f f' : Cloth K} {g g' : Hy (Cloth ℝ)}
    (h : Bands (fy 0 (c 180)) f g)
    (h' : Bands (fy 0 (c 180)) f' g')
    (b : ∀ z, Price (fy 0 ((menu 0).v 224)) (f' z - f z)) :
    Ev (∀ p ∈ shell, jnorm (here.page.v 217) (g' - g) p ≤ due here 222) := by
  have e : ∀ n : ℕ, n ≤ (menu 0).v 217 →
      xy 0 ((menu 0).v 222) < fy 0 ((menu 0).v 224) - n * fy 0 (c 180) :=
    fun _ hn => by eprice [hn]
  filter_upwards [due_eq 222, page_eq, (h'.sub h).cost b e] with _ hd hp h
  rwa [hd, hp]

omit [Request] [Design] [Forecast] [Zoom] [Desk] in
theorem periodic_of_shift {g : Cloth ℝ} {T : ℝ}
    (h : ∀ x, g (Ax.shiftT T x) = g x) : periodic g T := by
  intro x
  have e := h x
  rw [Ax.shiftT_eq_add_smul, Ax.dt_eq, ← Pi.single_smul, smul_eq_mul, mul_one] at e
  exact e

omit [Request] [Design] [Forecast] [Desk] in
theorem squeeze {w : ℝ} {g : K → Cloth K} (h : UniformZ w (uncurry g)) (z : Fin 4 → K) :
    Hol (g 0) (disc w z) := by
  apply (h.hol (0,z)).comp (f := fun x => (0,x)) (fun _ ha _ => ⟨.const _, ha⟩)
  rw [disc_prod]
  exact fun _ hx => ⟨mem_disc_self, hx⟩

variable [Block] [Bell] [AlmanacTables] [Compact]

theorem band_mounted [Forecast.Ready] [Calendar] {i : ℤ} (hi : Calendar.Run i)
    {f : Cloth K} {g : Hy (Cloth ℝ)}
    {r : Hy ℝ} {w : ℝ} (m : Mounted f g r)
    (e : Ev (r = (Calendar.raw i).time.inherited))
    (hol : ∀ z, Hol f (disc w z)) :
    Bands w f g := by
  refine ⟨m.models, m.tame, ?_, hol⟩
  refine ⟨(Calendar.raw i).time.inherited⁻¹, ((Calendar.link i).time.inherited.inv
    (Calendar.train hi).inherited_pos.ne').moderate, ?_⟩
  filter_upwards [Calendar.train_raw hi, m.time, e] with _ tr ht eq
  exact ⟨inv_pos.mpr tr.inherited_pos, tr.inherited_int,
    periodic_of_shift (by rwa [← eq, ← div_eq_mul_inv])⟩

variable [Script] [Scenario]

theorem first : Ev (point.mark.i = 0 ↔ (Y).age = 0) := by
  filter_upwards [Calendar.today.first] with _ e
  rw [Mark.shift_zero] at e
  exact e

theorem later_imp {p : Hy Prop} (h : (Y).age ≠ 0 → Ev p) :
    Ev (point.mark.i ≠ 0 → p) := by
  by_cases e : (Y).age = 0
  · exact first.mono fun hi n => (n (hi.mpr e)).elim
  · exact (h e).mono fun u _ => u

variable [Aperture] [Vista]

omit [Bell] [AlmanacTables] in
theorem venue_period [T.Fill.Entry] : Ev (periodic point.venue (2 * Real.pi)) :=
  T.Fill.Entry.holds.time_raw.mono periodic_of_shift

theorem venue_band [T.Fill.Entry] [Entry] :
    Bands (fy 0 (c 180)) venue point.venue := by
  apply Bands.weaken (w := stipend Y)
  · refine ⟨T.Fill.Entry.holds.models, T.Fill.Entry.holds.tame, ?_, Entry.budget.venue.hol⟩
    exact ⟨1, .const _, venue_period.mono fun hp => ⟨one_pos, Spacing.Whole.one,
      (mul_one (2 * Real.pi)).symm ▸ hp⟩⟩
  · apply Entry.budget.stipend_le.trans
    change xw 0 ≤ _
    eprice []

variable [Cast] [Home] [Hand]

omit [Aperture] in
theorem page_zero (h : (Y).age = 0) :
    Ev (page point Hand.old = point.venue) :=
  first.mono fun e => ite_eq_left (e.mpr h)

omit [Aperture] in
theorem page_later (h : (Y).age ≠ 0) :
    Ev (page point Hand.old = Home.bed point Hand.old) :=
  first.mono fun e => ite_eq_right (mt e.mp h)

variable [TrayBed]

section
variable [NomNow] [Tray]

theorem page_smooth [T.Fill.Entry] : Ev (ContDiff ℝ ∞ (page point Hand.old)) := by
  by_cases h : (Y).age = 0
  · filter_upwards [T.Fill.Entry.holds.smooth, page_zero h] with _ sm e
    rwa [e]
  · filter_upwards [(Tray.mount h).smooth, page_later h] with _ sm e
    rwa [e]

theorem page_symm (h : (Y).age ≠ 0) :
    Ev (∀ x, (page point Hand.old x).IsSymm) := by
  filter_upwards [(Tray.mount h).symm, page_later h] with _ symm e
  rwa [e]

theorem page_band [Forecast.Ready] (h : (Y).age ≠ 0) :
    Bands (xy 0 (c 93)) (TrayBed.g 0) (page point Hand.old) := by
  refine (band_mounted Calendar.today (Tray.mount h) ?_
    (squeeze Tray.paid.width)).cong ((page_later h).mono Eq.symm)
  exact .of_forall (by intro u; unfold Calendar.raw; rw [Mark.shift_zero]; rfl)

end

section
variable [Forecast.Ready] [Written] [NomNext] [OutBed] [Archive] [Keep]

theorem next_band :
    Bands (fy 0 (c 180)) OutBed.g (page point.next Written.new) := by
  apply (band_mounted Calendar.today.next Keep.mount (.of_forall rfl)
    (squeeze Keep.paid.width)).weaken (u := fy 0 (c 180)) ?_ |>.cong
  · filter_upwards [stage] with _ h
    exact (ite_eq_right (by change here.i + 1 ≠ 0; omega)).symm
  · change xw 1 * _ ≤ _
    eprice []

variable [NomNow] [Tray] [Entry] [T.Fill.Entry] [TransferTheory]

/-- Change in real metric for raw world and state data at a step.
Inputs are the analytic-scale versions (`Keep.price`, `Keep.zero`),
plus widths, periods and tame modeling. -/
theorem remittance :
    Ev (∀ p ∈ shell, jnorm (here.page.v 217)
      (page point.next Written.new - page point Hand.old) p ≤ due here 222) := by
  have e : fy 0 ((menu 0).v 224) ≤ xy 1 ((menu 1).v 225) := by eprice []
  by_cases h : (Y).age = 0
  · exact change_test (venue_band.cong ((page_zero h).mono Eq.symm)) next_band
      (fun z => (Keep.zero h z).mono e)
  · exact change_test ((page_band h).weaken (by eprice [])) next_band
      (fun z => (Keep.price z).mono e)

end

end

section
/-! ## Quiet annulus comparison -/

def spanK (a : Hall K) : K := a.ann.a * a.ann.quiet

open T.Glide in
theorem tube {a : Hall K} {w : ℝ} (h : a.ann.Regular w) {x : KV 4}
    (hx : |a.level x| ≤ spanK a / 3) : x ∈ a.ann.tube := by
  refine h.near_wide (h.quiet_near ?_)
  have hi : |a.ann.pitch x - a.ann.pdag| ≤ a.ann.quiet / 3 := by
    rwa [Hall.level, Ann.level, Ann.x, abs_mul, abs_of_pos h.a.pos, spanK,
      mul_div_assoc, mul_le_mul_iff_right₀ h.a.pos] at hx
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add hi h.pdag).trans_lt
    (by linarith only [h.quiet.pos]))

variable [Request] [Design] [Forecast] [Desk]

theorem to_matrix_bound {a : KMat 4 4} {x : Hy (Mat 4 4)} (hx : Reads a x)
    (hp : High (xw 0) a) : Ev (‖x‖ ≤ here.X⁻¹) := by
  obtain ⟨q,hq,h⟩ := hp
  filter_upwards [X_eq, hx.price_norm_raw_iff.mp h _ hq] with _ e lt
  rw [e, stepR_neg, inv_inv]
  exact lt.le

theorem to_matrix_root {a : KMat 4 4} {x : Hy (Mat 4 4)} (hx : Reads a x)
    (hp : Price (xw 0) a) : Ev (‖x‖ ≤ √(here.X⁻¹)) := by
  filter_upwards [pow_X 0 (1 / 2), hx.price_norm_raw_iff.mp hp (xy 0 (1 / 2)) (by eprice [])]
    with _ e h
  rw [Real.sqrt_eq_rpow, Real.inv_rpow here.X_pos.le,
    ← Real.rpow_neg here.X_pos.le]
  rw [Mark.shift_zero] at e
  exact e.symm ▸ h.le

theorem large : Ev (2 ≤ here.X) := by
  eprice []

variable [Block] [Bell] [AlmanacTables] [Compact] [Script] [Scenario]

theorem stamp_X : Calendar.Stamp (-xw 0) (Y).X := Calendar.Tag.mon _

theorem reads_X : Reads (Y).X here.X :=
  (Reads.mon _).congr (X_eq.mono Eq.symm)

/-- Cost of the K annular transition layer. -/
def creep : K := ((Y).X ^ 10)⁻¹

def creepRaw : Hy ℝ := (here.X ^ 10)⁻¹

theorem creep_cost : Calendar.Stamp (xy 0 10) creep := by
  simpa only [neg_mul, neg_neg, Nat.cast_ofNat] using! (stamp_X.pow 10).inv

theorem creep_reads : Reads creep creepRaw :=
  (reads_X.pow 10).inv (stamp_X.pow _).ne_zero

variable [Aperture] [Vista] [Entry]

theorem scale_reg : hall.ann.Regular (xw 0) :=
  Entry.budget.regular.mono Entry.budget.stipend_le

theorem span_cost : 0 < spanK hall ∧ Low (xy 0 2) (spanK hall) := by
  have a := scale_reg.a
  have q := scale_reg.quiet
  refine ⟨mul_pos a.pos q.pos, ?_⟩
  unfold spanK
  have ha := a.inv.inv (inv_ne_zero a.pos.ne')
  have hq := q.inv.inv (inv_ne_zero q.pos.ne')
  rw [inv_inv, neg_neg] at ha hq
  exact (ha.mul hq).mono (by eprice [])

variable [Cast] [Home] [Hand] [TrayBed] [NomNow] [Tray]

/-- Quiet price in K, also usable slightly above zero depth
for the optical estimate. -/
theorem hush {x : KV 4} (hx : |hall.level x| ≤ spanK hall / 3)
    (hh : hall.level x ≤ 100000 * creep) :
    Price (xy 1 ((menu 1).v 227)) (TrayBed.g 0 x - hall.ann.gCart x) := by
  rw [← Entry.budget.central x hx]
  exact Tray.warm 0 x hh

theorem peace [Forecast.Ready] (age : (Y).age ≠ 0)
    (link : hall.ann.Link point.hall.ann) :
    Ev (∀ p ∈ shell, |p 0| ≤ here.X → quiet point.hall p →
      ‖page point Hand.old p - point.hall.ann.gCart p‖ ≤ here.X⁻¹) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun ht =>
    ev_imp.mpr fun hq => ?_
  obtain ⟨x, hx⟩ := window_reads moderate_X hp ht
  have level : Reads (hall.level x) (point.hall.level p) :=
    link.a.mul ((link.pitch (mem_univ _) hx).sub link.pdag)
  have lo : -0.27 * spanK hall ≤ hall.level x :=
    (reads_dec.neg.mul (link.a.mul link.quiet)).le level (hq.mono fun h => h.1.le)
  have hi : hall.level x ≤ 0 := level.le .zero (hq.mono fun h => h.2)
  have gap : |hall.level x| ≤ spanK hall / 3 := by
    rw [abs_of_nonpos hi]
    linarith only [lo, span_cost.1]
  have c := creep_cost.pos
  refine to_matrix_bound (((page_band age).reads hx).sub
    (link.gCart (tube scale_reg gap) hx)) ?_
  exact (hush gap (hi.trans (by positivity))).high (by eprice [])

end

/-! ## Converting the density estimate -/

open EE

theorem ricci_price {q : ℝ} {Λ : K} {f : Cloth K} {x : KV 4} (hg : Healthy (f x))
    (hp : Price q (Spot.density Λ (Spot.vol f) f x)) :
    Price q (Spot.ricci f x - Λ • f x) := by
  have htwo : Low 0 (2:K) := by rw [← map_ofNat K.real]; exact (ExactPrice.real (by norm_num)).low
  have low : Low 0 (2 * Spot.vol f x) := by
    simpa only [zero_div, zero_add] using!
      htwo.mul (hg.det_low.abs.sqrt (abs_nonneg _))
  have m : IsMetric (f x) := ⟨hg.symm, isUnit_iff_ne_zero.mpr hg.det_low.ne_zero⟩
  unfold Spot.density density at hp
  have hd := low.inv.smul hp
  rw [inv_smul_smul₀ low.ne_zero, neg_zero, zero_add] at hd
  have e := (hg.price.mul hd).mul hg.price
  change Price _ (raise _ _) at e
  rw [m.lower_raise, zero_add, add_zero] at e
  have hhalf : Price 0 (half : K) := by
    rw [half, map_inv₀, map_ofNat]
    simpa only [neg_zero] using htwo.inv
  rw [Spot.ricci, ← m.rev_einstein (by decide), rev]
  have he : Price q (EE.pair (f x)⁻¹ (Spot.einstein Λ f x)) :=
    .sum fun i _ => .sum fun j _ =>
      ((hg.inv_price.entry i j).mul (e.entry i j)).mono (zero_add _).ge
  exact e.sub (((hhalf.mul he).smul hg.price).mono (by rw [zero_add, add_zero]))

/-! ## Reading arena coordinates -/

def shellK : Set (KV 4) := {x | Hall.radius x ∈ Icc 2.7398 3.2602}

def upperK : Set (KV 4) := {x ∈ shellK | 3.1998 ≤ Hall.radius x}

theorem reads_dot {x y : KV 3} {p q : Hy (V 3)} (hx : Reads x p) (hy : Reads y q) :
    Reads (x ⬝ᵥ y) (p ⬝ᵥ q) :=
  .sum fun i _ => (hx i).mul (hy i)

theorem reads_length {x : KV 3} {p : Hy (V 3)} (hx : Reads x p) :
    Reads (Hall.length x) (Hall.length p) := (reads_dot hx hx).sqrt

theorem reads_space {x : KV 4} {p : Hy (V 4)} (hx : Reads x p) :
    Reads (Hall.spatialPart x) (Hall.spatialPart p) := fun i => hx i.succ

theorem reads_radius {x : KV 4} {p : Hy (V 4)} (hx : Reads x p) :
    Reads (Hall.radius x) (Hall.radius p) := reads_length (reads_space hx)

theorem mem_shellK {x : KV 4} {p : Hy (V 4)} (hx : Reads x p) (hp : Ev (p ∈ shell)) :
    x ∈ shellK :=
  ⟨reads_dec.le (reads_radius hx) (hp.mono fun h => h.1.le),
    (reads_radius hx).le reads_dec (hp.mono fun h => h.2.le)⟩

variable [Request] [Design] [Forecast] [Desk] [Block] [Bell] [AlmanacTables]
  [Compact] [Script] [Scenario]

theorem creek : creep < (Y).X⁻¹ := by
  ezprice +sign [creep_cost.price, stamp_X.price, stamp_X.pos]

theorem cut : Hall.front (Y).X 0.005 < creep / 10 := by
  unfold Hall.front Hall.collar
  ezprice +sign [creep_cost.low, creep_cost.pos, stamp_X.low]

theorem rim_safe : 0.05 ≤ Hall.rim (Y).X 0.005 := by
  have hx := stamp_X.pos
  exact le_add_of_le_of_nonneg (by norm_num) (div_nonneg (by norm_num) hx.le)

variable [Aperture] [Vista] [T.Glide.Early] [FrontTheory]

theorem sound : hall.Sound (xw 0) := (FrontTheory.conditions.margin Calendar.today).toSound

section
variable {x : KV 4} {p : Hy (V 4)}

def lowerK : Set (KV 4) :=
  {x ∈ shellK | hall.R x ≤ 0.00043 ∨ hall.off x ∈ Icc (-0.0995) 0.0485}

theorem reads_level (hx : Reads x p) :
    Reads (hall.level x) (point.hall.level p) :=
  let l := FrontTheory.link.ann
  l.a.mul ((l.pitch (mem_univ _) hx).sub l.pdag)

theorem reads_off (hx : Reads x p) :
    Reads (hall.off x) (point.hall.off p) :=
  FrontTheory.link.off (mem_univ _) hx

theorem reads_floor (hx : Reads x p) :
    Reads (hall.floor x) (point.hall.floor p) :=
  ((((reads_radius hx).sub (.ofNat _)).abs.mul (.ofNat _)).sub .one).max (reads_off hx)

theorem reads_R (hx : Reads x p) :
    Reads (hall.R x) (point.hall.R p) :=
  ((reads_radius hx).sub (.ofNat _)).div FrontTheory.link.s sound.s_pos.ne'

theorem reads_signal (hx : Reads x p) {ξ : KV 3} {v : Hy (V 3)} (hv : Reads ξ v)
    (hr : Hall.radius x ≠ 0) (hl : Hall.length ξ ≠ 0) :
    Reads (hall.signal x ξ) (point.hall.signal p v) := by
  have den := (reads_radius hx).mul (reads_length hv)
  have ne := mul_ne_zero hr hl
  have radial := (reads_dot (reads_space hx) hv).div den ne
  have inc : Reads (Hall.inclination x ξ) (Hall.inclination p v) :=
    (((hx 1).mul (hv 1)).sub ((hx 2).mul (hv 0))).neg.div den ne
  exact (radial.abs.div FrontTheory.link.s sound.s_pos.ne').max
    (((reads_R hx).sub inc).abs.min
      (((reads_R hx).sub (.div .one (.ofNat _) (by norm_num))).abs.max
        (Reads.one.sub inc.abs)))

theorem scan_of_clear (hx : Reads x p) (hc : Ev (clear point.hall p))
    (hh : Ev (here.X⁻¹ ≤ point.hall.level p)) :
    hall.Scan (Y).X 0.005 x := by
  constructor
  · refine le_trans ?_ ((reads_X.inv stamp_X.ne_zero).le (reads_level hx) hh)
    linarith only [cut, creep_cost.pos, creek]
  intro hl
  have h : hall.floor x ≤ 0.049 := (reads_floor hx).le reads_dec (hc.mono fun h => (h hl).le)
  exact h.trans ((show (0.049:K) ≤ 0.05 by norm_num).trans rim_safe)
theorem mem_lowerK (hx : Reads x p) (hp : Ev (p ∈ shell)) (hl : Ev (lower point.hall p)) :
    x ∈ lowerK := by
  refine ⟨mem_shellK hx hp, ?_⟩
  rcases ev_or.mp hl with h|h
  · exact Or.inl ((reads_R hx).le reads_dec h)
  · exact Or.inr ⟨reads_dec.neg.le (reads_off hx) (h.mono fun h => h.1),
      (reads_off hx).le reads_dec (h.mono fun h => h.2)⟩
end

/-! ## Bare-equation test -/

variable [Cast] [Home] [Hand] [TrayBed] [NomNow] [Tray]

local notation "bed" => TrayBed.g 0
local notation "raw" => page point Hand.old

def VacuumPrice : Prop :=
  ∀ x, hall.Scan (Y).X 0.005 x →
    Price ((Y).f * (Y).page.v 213) (Spot.density hall.lam (Spot.vol bed) bed x)

variable [Forecast.Ready]

section
variable [TransferTheory]

theorem bare_test (age : (Y).age ≠ 0) (hp : VacuumPrice) :
    Ev (∀ p ∈ shell, |p 0| ≤ here.X → clear point.hall p →
      here.X⁻¹ ≤ point.hall.level p → ‖defect point.hall raw p‖ ≤ here.X⁻¹) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hs => ev_imp.mpr fun ht =>
    ev_imp.mpr fun hc => ev_imp.mpr fun hh => ?_
  obtain ⟨x,hx⟩ := window_reads moderate_X hs ht
  have hg := Tray.paid.healthy 0 x
  have hp' := ricci_price hg (hp x (scan_of_clear hx hc hh))
  have draw := (page_band age).draws x
  have ric := draw.ricci_coord hg.det_low.ne_zero
  have hlam : Reads hall.lam point.hall.lam :=
    (Reads.ofNat _).neg.mul (FrontTheory.link.m.pow 2)
  refine to_matrix_bound ((ric.reads hx).sub (hlam.smul (draw.reads hx))) (hp'.high ?_)
  change xw 0 < (xw 0 * (menu 0).ratio) * (menu 0).v 213
  eprice []

variable [Written] [NomNext] [OutBed] [Archive] [Keep] [Entry] [T.Fill.Entry]

/-- The record for taking metric limits, from the bare-density price. -/
theorem counted (hp : (Y).age ≠ 0 → VacuumPrice) :
    Ev (Note point.mark point.hall raw (page point.next Written.new)) := by
  filter_upwards [page_smooth, later_imp page_symm, large, remittance,
    later_imp (fun age => peace age FrontTheory.link.ann),
    later_imp (fun age => bare_test age (hp age))] with _ sm symm b change quiet bare
  exact ⟨fun _ _ => sm.contDiffAt, fun age p _ => symm age p, b, change, quiet, bare⟩
end

/-! ## Overlap -/

theorem match_test {l u : Cloth K} {b t : Hy (Cloth ℝ)}
    (hl : ModelsOn l b lowerK) (hu : ModelsOn u t upperK)
    (lo : (Y).age ≠ 0 → ∀ x ∈ lowerK, Price (xw 0) ((bed) x - l x))
    (hi : (Y).age ≠ 0 → ∀ x ∈ upperK, Price (xw 0) ((bed) x - u x)) :
    Ev (Match point.mark point.hall raw b t) := by
  have low := later_imp (p := (∀ p ∈ shell, |p 0| ≤ here.X → lower point.hall p →
      ‖(raw) p - b p‖ ≤ √(here.X⁻¹))) fun age => by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hs => ev_imp.mpr fun ht =>
      ev_imp.mpr fun hb => ?_
    obtain ⟨x,hx⟩ := window_reads moderate_X hs ht
    have k := mem_lowerK hx hs hb
    exact to_matrix_root (((page_band age).reads hx).sub (hl k hx)) (lo age x k)
  have high := later_imp (p := (∀ p ∈ shell, |p 0| ≤ here.X → upper p →
      ‖(raw) p - t p‖ ≤ √(here.X⁻¹))) fun age => by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hs => ev_imp.mpr fun ht =>
      ev_imp.mpr fun hb => ?_
    obtain ⟨x,hx⟩ := window_reads moderate_X hs ht
    have k : x ∈ upperK := ⟨mem_shellK hx hs, reads_dec.le (reads_radius hx) hb⟩
    exact to_matrix_root (((page_band age).reads hx).sub (hu k hx)) (hi age x k)
  exact (low.and high).mono fun h => ⟨h.1,h.2⟩

end

/-!
# Optical integrals: torque and transfer

See ADS `roptic`. Transfer of the integral estimate:

* compute torque, tested on a tiny arc of rotations, in the quiet zone;
* in the scan, use agreement of roots to high price, transferring
  from the phase plate;
* pass between real and zoom derivatives.

We also render a single real integral through all the zones (`render`,
`clip`); even unbounded momentum is harmless for the exact axial
requirement on seams, as it suffices to know the position components
to clip the correction.
-/

set_option genSizeOf false
set_option genInjectivity false

open Filter Ultra ZoomCalc Sky.Photon
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Zoom]

section

theorem draws_pPhi (z : PtK) : DrawsAt Plate.pPhi pPhi z :=
  let h := DrawsAt.id (a := z) (R := Pt)
  ((h.fst.apply 1).mul (h.snd.apply 1)).sub ((h.fst.apply 2).mul (h.snd.apply 0))

variable {z : PtK} {g : Cloth K} {r : Hy (Cloth ℝ)} {x : Hy Pt}

theorem draws_bare (hg : DrawsAt g r z.1) (hs : Healthy (g z.1)) (hp : z.2 ≠ 0) :
    DrawsAt (bare g) (H r) z := by
  have h := DrawsAt.id (a := z) (R := Pt)
  have hx : DrawsAt (fun z : PtK => ktx 0 z.2) (fun z => tx 0 z.2) z := by
    refine .pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact .zero
    | succ i => exact h.snd.apply i
  have hi := (hg.comp h.fst).matrix_inv hs.det_neg.ne
  have ha := hi.entry 0 0
  have hv := hi.mulVec hx
  have hb := hv.apply 0
  have hc := DrawsAt.sum (s := Finset.univ) fun i _ => (hx.apply i).mul (hv.apply i)
  exact (hb.sub (((hb.pow 2).sub (ha.mul hc)).sqrt
    (sub_pos.mpr ((mul_neg_of_neg_of_pos hs.time_neg (hs.spatial_pos _ hp)).trans_le
      (sq_nonneg _))))).div ha hs.time_neg.ne

private theorem basis {n : ℕ} (i : Fin n) :
    Reads (Pi.single i 1 : Fin n → K) (fun [_] => (Pi.single i 1 : Fin n → ℝ)) := by
  intro j
  by_cases h : j = i
  · simpa only [h, Pi.single_eq_same] using (Reads.one (A := K) (R := ℝ))
  simp only [Pi.single_eq_of_ne h]
  exact .zero

theorem reads_flow [TransferTheory] (hg : DrawsAt (bare g) (H r) z) (hx : Reads z x) :
    Reads (Plate.charVec (bare g) z) (flow r x) := by
  constructor
  · intro i
    induction i using Fin.cases with
    | zero => exact .one
    | succ i => exact hg.reads_difZ hx (Reads.zero.pair (basis i))
  · exact fun i => (hg.reads_difZ hx ((basis i.succ).pair .zero)).neg

theorem hol_pPhi {U : Set PtK} : Hol Plate.pPhi U :=
  let h := Hol.id (U := U)
  ((h.fst.apply 1).mul (h.snd.apply 1)).sub ((h.fst.apply 2).mul (h.snd.apply 0))

theorem conic_pPhi : Plate.Conic Plate.pPhi := by
  intro z _ r _
  simp only [Plate.pPhi, Plate.zoom, Hall.pPhi, Pi.smul_apply, smul_eq_mul]
  ring

/-- Real energy field, rendered from an additive correction to axial momentum.
Even if our correction is rough on some interface, we want exact agreement
with the baseline wherever the correction vanishes locally. -/
def render (s : ℝ) (f : Pt → ℝ) : Pt → ℝ := pPhi + realizeRaw s f

section Render
variable [FilterTheory]

omit [Zoom] in
theorem render_zero {s : ℝ} {f : Pt → ℝ} {x : Pt}
    (h : Set.EqOn f 0 (Metric.closedBall x s)) :
    render s f x = pPhi x := by
  rw [render, Pi.add_apply, realizeRaw_local h, realizeRaw_zero, Pi.zero_apply, add_zero]

theorem render_disc {w t : ℝ} {Y : Plate.Fn K} {f : Hy (Pt → ℝ)}
    (model : ModelsOn (Y - Plate.pPhi) f (disc w z))
    (hol : Hol Y (disc w z)) (h : max w 0 < t) :
    ModelsOn Y (render (stepR t) f) (disc w z) ∧ TameZ (render (stepR t) f) (disc w z) := by
  obtain ⟨hm,ht⟩ := model.realized (hol.sub hol_pPhi) h
    (.of_forall (stepR_pos _)) ⟨.rfl,.rfl⟩
  constructor
  · intro a ha p hp
    rw [← add_sub_cancel (Plate.pPhi a) (Y a)]
    exact ((draws_pPhi a).reads hp).add (hm ha hp)
  · exact TameZ.add (tameZ_iff.mpr fun a _ _ hp => (draws_pPhi a).jet hp) ht

end Render

/-! ## Local comparison -/

variable [Request] [Design] [Forecast] [Desk]
open Desk

/-- Test disc width. -/
abbrev fog : ℝ := xy 0 (c 160)

/-- Price for the torque comparison. -/
abbrev pullPrice : ℝ := xy 0 ((menu 0).v 216)

/-- Width for rendering. -/
abbrev filterWidth : ℝ := xy 0 (c 190)

/-- Props at a test center. `Q` can be the target Hamiltonian,
or (in a quiet region) the axial field induced by annular data. -/
structure Spark (g : Cloth K) (z : PtK) (Y Q : Plate.Fn K) : Prop where
  energy : Hol Y (disc fog z)
  cap : ∀ z' ∈ disc fog z, Price (-fog) (Y z')
  conic : Plate.Conic Y
  hol : Hol Q (disc fog z)
  match_root : ∀ z' ∈ disc fog z, Price pullPrice (bare g z' - Q z')
  torque : Plate.drift Q Y z = 0

namespace Spark

variable {Y Q : Plate.Fn K} (sp : Spark g z Y Q)
include sp

theorem error [ArcTheory] (hb : Hol (bare g) (disc fog z)) :
    Price (xy 0 ((menu 0).v 215)) (Plate.drift (bare g) Y z) := by
  have h := drift_stable hb sp.hol sp.energy sp.match_root sp.cap
  rw [sp.torque, sub_zero] at h
  exact h.mono (by eprice [])

variable [TransferTheory] [ArcTheory]

theorem test
    (hb : Hol (bare g) (disc fog z)) (hd : DrawsAt (bare g) (H r) z)
    {y : Hy (Pt → ℝ)} (hm : ModelsOn Y y (disc fog z)) (ht : TameZ y (disc fog z))
    (hz : z.2 ≠ 0) (hx : Reads z x)
    {s b : Hy ℝ}
    (lower : Ev (b ≤ |y x|))
    (edge : Ev ((R s x.1 ≤ 0.0005 ∨ 0.098 ≤ R s x.1) →
      abs (|y x| - |pPhi x|) ≤ 0.0001)) :
    Ev (Needle s b (due here 204)⁻¹ (due here 214) r y x) := by
  have rate := hm.rate_of_hol ht sp.energy sp.cap
  have dy : DrawsAt Y y z := hm.drawsAt ht ⟨_,Set.Subset.rfl⟩
  have slope := rate mem_disc_self hx 1
  have cost : Ev (‖iteratedFDeriv ℝ 1 y x‖ ≤ (stepR (xy 0 ((menu 0).v 204)))⁻¹) := by
    eprice [slope.2]
  have rerr := dy.reads_difZ hx (reads_flow hd hx)
  have full : Ev (|fderiv ℝ y x (flow r x)| < stepR (xy 0 ((menu 0).v 214))) :=
    rerr.abs.ev_lt (.mon _) ((sp.error hb).high (by eprice [])).abs_lt_mon
  have re := (dy.reads_difZ hx (Reads.zero.pair hx.snd)).sub (dy.reads hx)
  rw [euler sp.conic hz, sub_self] at re
  have homogeneous := re.abs.ev_lt (.mon (xy 0 ((menu 0).v 214))) (by rw [abs_zero]; exact mon_pos _)
  filter_upwards [slope.1, lower, edge, due_eq 204, due_eq 214, cost, homogeneous, full]
    with _ hs hlo hedge h1 h2 hc he hf
  rw [h1,h2]
  rw [norm_iteratedFDeriv_one] at hc
  exact ⟨hs.differentiableAt (by simp), hlo, hedge, hc, he.le, hf.le⟩

end Spark

/-! ## Rendering the real test -/

abbrev window [UIdx] : ℝ := (due here 214)⁻¹

/-- Spatial/time window, a criterion at the real level. -/
def Day [UIdx] (x : V 4) : Prop :=
  x ∈ Band ∧ |x 0| ≤ window

theorem Day.reads {u : Hy (V 4)} (h : Ev (Day u)) : ∃ z : KV 4, Reads z u := by
  have hw : Moderate window := by
    refine (moderate_stepR (-(xy 0 ((menu 0).v 214)))).congr ?_
    filter_upwards [due_eq 214] with _ h
    rw [window, h, stepR_neg]
  exact window_reads hw (h.mono fun hx => band_shell hx.1) (h.mono (·.2))

/-- Through the slit at real arguments. -/
structure Want [UIdx] (a : Hall ℝ) (x : Pt) : Prop extends Slit a.s (a.eta / 4) x where
  slot : slot a x.1
  time : |x.1 0| ≤ window

variable {a : Hy (Hall ℝ)}

theorem Want.reads (h : Ev (Want a x)) : ∃ z : PtK, Reads z x := by
  obtain ⟨u,hu⟩ := Day.reads (u := x.1) (h.mono fun hx => ⟨hx.band, hx.time⟩)
  have b : Ev (‖x.2‖ ≤ 1) := h.mono fun hx => (norm_le_rad _).trans_eq hx.unit
  have hv : Moderate ‖x.2‖ := .of_bound (.const 1) (by eprice [b])
  obtain ⟨v,hv⟩ := hv.exists_norm_value (A := KV 3)
  exact ⟨(u,v),hu,hv⟩

variable [Block]

/-- Eligibility of the raw correction for rendering, at one slit center.
`low`, `edges` can use the axial shortcut in quiet regions. -/
structure Flame (a : Hy (Hall ℝ)) (g : Cloth K) (r : Hy (Cloth ℝ)) (f : Hy (Pt → ℝ))
    (z : PtK) (x : Hy Pt) (Y Q : Plate.Fn K) : Prop extends Spark g z Y Q where
  ne : z.2 ≠ 0
  model : ModelsOn (Y - Plate.pPhi) f (disc fog z)
  hol_bare : Hol (bare g) (disc fog z)
  draws : DrawsAt (bare g) (H r) z
  low : Y z = Plate.pPhi z ∨
    ∃ d : K, Reads d (a.d ^ s 400) ∧ 0 < d ∧ d ≤ |Y z|
  edges : Ev (R a.s x.1 ≤ 0.0005 ∨ 0.098 ≤ R a.s x.1) →
    |Y z - Plate.pPhi z| < 0.0001

variable [FilterTheory] [TransferTheory] [ArcTheory] {f : Hy (Pt → ℝ)}

theorem Flame.test {Y Q : Plate.Fn K}
    (fl : Flame a g r f z x Y Q) (guard : Ev (Guard a)) (hx : Reads z x)
    (want : Ev (Want a x)) :
    Ev (Needle a.s (base a.d) (due here 204)⁻¹ (due here 214)
      r (render (stepR filterWidth) f) x) := by
  obtain ⟨hm,ht⟩ := render_disc fl.model fl.energy (t := filterWidth)
    (max_lt (by eprice []) (by eprice []))
  have hy := hm mem_disc_self hx
  have hp := (draws_pPhi z).reads hx
  apply fl.toSpark.test fl.hol_bare fl.draws hm ht fl.ne hx
  · rcases fl.low with hp'|⟨d,hr,hd,hb⟩
    · have hw := (hp.abs.sub hy.abs).ev_lt (.real 0.00001)
        (by rw [hp', sub_self, real_decimal]; norm_num)
      filter_upwards [hw, want, guard] with _ hw hwant hg
      have lb := hwant.toSlit.lower (by linarith only [hg.1])
      unfold base
      linarith only [hw, lb, hg.2]
    · exact ((hr.div (.ofNat 2) (by norm_num)).ev_lt hy.abs
        (by linarith only [hd, hb])).mono fun h => h.le
  · apply ev_imp.mpr
    intro h
    have e := (hy.sub hp).abs.ev_lt (.real 0.0001) (by
      rw [real_decimal]
      exact fl.edges h)
    exact e.mono fun he => (abs_abs_sub_abs_le_abs_sub _ _).trans he.le

theorem gauge (f : Hy (Pt → ℝ))
    (local_tests : Ev (Guard a) → ∀ (z : PtK) (x : Hy Pt), Reads z x → Ev (Want a x) →
      ∃ Y Q, Flame a g r f z x Y Q)
    (quiet : Ev (∀ x : Pt, Day x.1 → seam a x.1 →
      Set.EqOn f 0 (Metric.closedBall x (stepR filterWidth)))) :
    Ev (energy here a r) := by
  refine ev_imp.mpr fun _ => ev_imp.mpr fun guard => ev_exists.mpr
    ⟨render (stepR filterWidth) f, ?_⟩
  have ht : Ev (∀ x : Pt, Want a x →
      Needle a.s (base a.d) (due here 204)⁻¹ (due here 214)
        r (render (stepR filterWidth) f) x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun want => ?_
    obtain ⟨z,hz⟩ := Want.reads want
    obtain ⟨_,_,fl⟩ := local_tests guard z x hz want
    exact fl.test guard hz want
  filter_upwards [quiet, ht] with _ hq h
  exact ⟨fun x hb ht hs => render_zero (hq x ⟨hb,ht⟩ hs),
    fun x hs hl ht => h x ⟨hs,hl,ht⟩⟩

end

/-! ## Erosion on a slit test disc -/

theorem square (v : KV 3) : Hall.length v ^ 2 = v ⬝ᵥ v :=
  K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem signal_smul (a : Hall K) (x : KV 4) (v : KV 3) {r : K} (hr : 0 < r) :
    a.signal x (r • v) = a.signal x v := by
  have len : Hall.length (r • v) = r * Hall.length v := by
    apply (sq_eq_sq₀ (show 0 ≤ Hall.length (r • v) from K.sqrt_nonneg _)
      (mul_nonneg hr.le (show 0 ≤ Hall.length v from K.sqrt_nonneg _))).mp
    rw [square, mul_pow, square, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have phi : Hall.pPhi x (r • v) = r * Hall.pPhi x v := by
    simp only [Hall.pPhi, Pi.smul_apply, smul_eq_mul]; ring
  unfold Hall.signal Hall.radial Hall.inclination
  rw [len, phi, dotProduct_smul, smul_eq_mul, mul_left_comm (Hall.radius x) r, ← mul_neg,
    mul_div_mul_left _ _ hr.ne', mul_div_mul_left _ _ hr.ne']

theorem component (v : KV 3) (i : Fin 3) : |v i| ≤ Hall.length v := by
  apply le_of_sq_le_sq _ (show 0 ≤ Hall.length v from K.sqrt_nonneg _)
  rw [square, sq_abs, sq]
  exact Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem exact_unit {v : KV 3} (h : Hall.length v = 1) : ExactPrice 0 v := by
  have hsq : v ⬝ᵥ v = 1 := by
    rw [← square, h]
    norm_num
  refine ⟨fun i => Price.one.of_abs_le ?_, ?_⟩
  · rw [abs_one]
    exact (component _ _).trans_eq h
  · zprice [hsq]

open Set Stage Stage.Scenario Desk Warden
attribute [local instance] Scenario.calendar
local notation "yr" => Calendar.slip 0

variable [Request] [Design] [Forecast] [Desk]

theorem fog_pos : 0 < fog := by eprice []

variable [Block] [Compact] [Script] [Scenario] [Vista] [Aperture]

/-- Center constraints. -/
structure Center (z : PtK) : Prop where
  shell : z.1 ∈ shellK
  path : hall.R z.1 ∈ Icc 0.0001 0.102
  unit : Hall.length z.2 = 1
  cone : hall.signal z.1 z.2 ≤ hall.eta / 4
  level : -0.27 * spanK hall ≤ hall.level z.1
  cap : hall.lane = .main → hall.floor z.1 ≤ 0.0488

variable {z z' : PtK}

theorem Center.band (h : Center z) : z ∈ Plate.band := exact_unit h.unit

theorem Center.band_moves (h : Center z) (hz' : z' ∈ disc fog z) : z' ∈ Plate.band :=
  Plate.disc_subset_band h.band fog_pos.le hz'

/-- Lipschitz consequences for points in a test disc. -/
structure Moves : Prop where
  radius {z z' : PtK} (h : Center z) (hz' : z' ∈ disc fog z) :
    Price fog (Hall.radius z'.1 - Hall.radius z.1)
  length {z z' : PtK} (h : Center z) (hz' : z' ∈ disc fog z) :
    Price fog (Hall.length z'.2 - Hall.length z.2)
  signal {z z' : PtK} (h : Center z) (hz' : z' ∈ disc fog z) :
    Price (fog - xw 0) (hall.signal z'.1 z'.2 - hall.signal z.1 z.2)
  floor {z z' : PtK} (h : Center z) (hz' : z' ∈ disc fog z) :
    Price (fog - xw 0) (hall.floor z'.1 - hall.floor z.1)

/-- A generous slot inside the admissible arena. -/
structure Reach (z : PtK) : Prop where
  band : z ∈ Plate.band
  radius : Hall.radius z.1 ∈ Icc 2 4
  length : Hall.length z.2 ∈ Icc 0.96 1.04
  R : hall.R z.1 ∈ Icc 0.000099 0.10201
  cone : hall.signal z.1 z.2 ≤ hall.eta / 3
  level : -0.28 * spanK hall ≤ hall.level z.1
  cap : hall.lane = .main → hall.floor z.1 ≤ 0.0489

section
variable [Bell] [AlmanacTables] [T.Glide.Early] [FrontTheory]

theorem center {x : Hy Pt} (hx : Reads z x) (want : Ev (Want point.hall x)) :
    Center z := by
  have hs := mem_shellK hx.fst (want.mono fun h => band_shell h.band)
  have unit := (reads_length hx.snd).uniq (Reads.one.congr (want.mono fun h => h.unit.symm))
  refine ⟨hs, ⟨reads_dec.le (reads_R hx.fst) (want.mono fun h => h.radial.1),
    (reads_R hx.fst).le reads_dec (want.mono fun h => h.radial.2)⟩, unit, ?_, ?_, ?_⟩
  · have hr : 0 < Hall.radius z.1 := lt_of_lt_of_le (by norm_num) hs.1
    exact (reads_signal hx.fst hx.snd hr.ne' (unit.symm ▸ one_ne_zero)).le
      (FrontTheory.link.eta.div (.ofNat _) (by norm_num)) (want.mono fun h => h.cone)
  · exact (reads_dec.neg.mul (FrontTheory.link.ann.a.mul FrontTheory.link.ann.quiet)).le
      (reads_level hx.fst) (want.mono fun h => h.slot.1)
  · exact fun hl => (reads_floor hx.fst).le reads_dec (want.mono fun h => h.slot.2 hl)

theorem level_moves {x x' : KV 4} (h : x' ∈ disc fog x) :
    |hall.level x' - hall.level x| < creep / 10 := by
  have e := sound.level_lip (by eprice []) (show Price fog (x' - x) from High.price h)
  ezprice +sign [e, creep_cost.low, creep_cost.pos]

theorem off_moves {x x' : KV 4} (h : x' ∈ disc fog x) :
    |hall.off x' - hall.off x| < 0.00001 := by
  have e := sound.off_lip (by eprice []) (show Price fog (x' - x) from High.price h)
  ezprice +sign [e]

variable [Entry]

omit [T.Glide.Early] [FrontTheory] in
theorem gap : creep < spanK hall / 1000 := by
  ezprice +sign [span_cost.2, span_cost.1, creep_cost.price]

theorem Moves.reach (m : Moves) (h : Center z) (hz : z' ∈ disc fog z) :
    Reach z' := by
  have tiny (t : K) (ht : Price (fog - xw 0) t) : |t| < 1e-7 := by ezprice +sign [ht]
  have e : fog - xw 0 ≤ fog := by eprice []
  refine ⟨h.band_moves hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a,b⟩ := abs_lt.mp (tiny _ ((m.radius h hz).mono e))
    constructor <;> linarith only [a,b,h.shell.1,h.shell.2]
  · obtain ⟨a,b⟩ := abs_lt.mp (tiny _ ((m.length h hz).mono e))
    constructor <;> linarith only [a,b,h.unit]
  · have r : Price (fog - xw 0) (hall.R z'.1 - hall.R z.1) := by
      rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
      ezprice [m.radius h hz, sound.s_low]
    obtain ⟨a,b⟩ := abs_lt.mp (tiny _ r)
    constructor <;> linarith only [a,b,h.path.1,h.path.2]
  · have hs : hall.signal z'.1 z'.2 - hall.signal z.1 z.2 < hall.eta / 12 := by
      ezprice +sign [m.signal h hz, sound.eta_exact, sound.eta_pos]
    linarith only [hs, h.cone]
  · rw [disc_prod] at hz
    linarith only [(abs_lt.mp (level_moves hz.1)).1, gap, span_cost.1, h.level]
  · intro hl
    linarith only [(abs_lt.mp (tiny _ (m.floor h hz))).2, h.cap hl]

end

theorem Reach.ne (h : Reach z) : z.2 ≠ 0 := Plate.ne_zero_of_mem_band h.band

theorem Reach.pool (h : Reach z) : Plate.Pool hall z :=
  ⟨(show (98/10^6:K) ≤ 0.000099 by norm_num).trans h.R.1, h.R.2.trans (by norm_num),
   (show (95/100:K) ≤ 0.96 by norm_num).trans h.length.1, h.length.2.trans (by norm_num),
   h.ne, h.cone⟩

theorem Reach.axial_price (h : Reach z) : Price (-fog) (Plate.pPhi z) := by
  have four : Price 0 (4:K) := by zprice []
  have c (i : Fin 3) : Price 0 (z.1 i.succ) :=
    four.of_abs_le (((component (Hall.spatialPart z.1) i).trans h.radius.2).trans (le_abs_self _))
  have q := (Plate.mem_band.mp h.band).price
  exact (((c 0).mul (q.apply 1)).sub ((c 1).mul (q.apply 0))).mono (by eprice [])

variable [Bell] [AlmanacTables]

theorem Reach.scan (h : Reach z) (hi : creep / 10 ≤ hall.level z.1) :
    hall.Scan (yr).X 0.005 z.1 :=
  ⟨cut.le.trans hi, fun l =>
    (h.cap l).trans ((show (0.0489:K) ≤ 0.05 by norm_num).trans rim_safe)⟩

/-! ## Forcing exact real agreement on seams -/

section
variable [T.Glide.Early] [FrontTheory]

open Classical in
def clip (f : Hy (Pt → ℝ)) : Hy (Pt → ℝ) :=
  fun x =>
    if point.hall.level x.1 ≤ creepRaw ∨
      point.lane = .main ∧ -0.0997 ≤ point.hall.off x.1 then 0
    else f x

theorem clip_low (f : Hy (Pt → ℝ)) {x : Hy Pt} (hx : Reads z x)
    (hl : hall.level z.1 < creep) : Ev (clip f x = 0) := by
  filter_upwards [(reads_level hx.fst).ev_lt creep_reads hl] with _ h
  exact ite_eq_left (Or.inl h.le)

theorem clipped (f : Hy (Pt → ℝ)) :
    Ev (∀ x : Pt, Day x.1 → seam point.hall x.1 →
      EqOn (clip f) 0 (Metric.closedBall x (stepR filterWidth))) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hd => ev_imp.mpr fun hs => ?_
  unfold EqOn
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨u,hu⟩ := Day.reads hd
  have near : Ev (‖y.1 - x.1‖ ≤ stepR filterWidth) := by
    filter_upwards [hy] with _ h
    rw [← dist_eq_norm]
    exact le_trans (le_max_left _ (dist y.2 x.2)) h
  have mb : Moderate ‖y.1 - x.1‖ :=
    (moderate_stepR filterWidth).of_bound (by eprice [near])
  obtain ⟨v,hv⟩ := mb.exists_norm_value (A := KV 4)
  have fw : fog < filterWidth := by eprice []
  have move : u + v ∈ disc fog u := by
    change ZoomCalc.High fog (u + v - u)
    rw [add_sub_cancel_left]
    exact hv.high_norm_iff.mpr (by eprice [near, fw])
  have ht : Reads (u + v) y.1 := (hu.add hv).congr (.of_forall (add_sub_cancel ..))
  rcases ev_or.mp hs with h|h
  · have lo := (reads_level hu).le .zero h
    have lt : hall.level (u + v) < creep := by
      linarith only [lo, (abs_lt.mp (level_moves move)).2, creep_cost.pos]
    exact ((reads_level ht).ev_lt creep_reads lt).mono fun he => ite_eq_left (Or.inl he.le)
  · have high : -0.0993 ≤ hall.off u := reads_dec.neg.le (reads_off hu) (h.mono fun a => a.2)
    have lt : -0.0997 < hall.off (u + v) := by
      linarith only [high, (abs_lt.mp (off_moves move)).1]
    filter_upwards [h,reads_dec.neg.ev_lt (reads_off ht) lt] with _ hm he
    exact ite_eq_left (Or.inr ⟨hm.1,he.le⟩)

theorem reads_clip {f : Hy (Pt → ℝ)} {x : Hy Pt} (hx : Reads z x) {a : K}
    (hf : Reads a (f x))
    (zero : hall.level z.1 ≤ creep ∨ hall.lane = .main ∧ -0.0997 ≤ hall.off z.1 → a = 0) :
    Reads a (clip f x) := by
  let p : Hy Prop := (point.hall.level x.1 ≤ creepRaw ∨
      point.lane = .main ∧ -0.0997 ≤ point.hall.off x.1)
  by_cases h : Ev p
  · rw [zero]
    · exact Reads.zero.congr (h.mono fun e => (ite_eq_left e).symm)
    rcases ev_or.mp h with e|e
    · exact Or.inl ((reads_level hx.fst).le creep_reads e)
    · exact Or.inr ⟨e.exists_point.choose_spec.1,
        reads_dec.neg.le (reads_off hx.fst) (e.mono fun t => t.2)⟩
  · exact hf.congr ((ev_not.mpr h).mono fun e => (ite_eq_right e).symm)
end

/-! ## The quiet spark -/

section
variable [Entry]

omit [Bell] [AlmanacTables] [Entry] in
theorem ne_of_center (h : Center z) : z.2 ≠ 0 := Plate.ne_zero_of_mem_band h.band

theorem Reach.central (h : Reach z) (lo : hall.level z.1 ≤ creep) :
    |hall.level z.1| ≤ spanK hall / 3 := by
  rw [abs_le]
  constructor <;> linarith only [lo, h.level, gap, span_cost.1]

theorem Reach.back (h : Reach z) (lo : hall.level z.1 ≤ creep) :
    z.1 ∈ hall.ann.tube := tube scale_reg (h.central lo)

theorem Reach.safe (h : Reach z) (lo : hall.level z.1 ≤ creep) :
    Healthy ((hall.ann.gCart) z.1) := by
  rw [← Entry.budget.central _ (h.central lo)]
  exact Entry.budget.paid.healthy 0 z.1

end

section Cold
variable [Cast] [Home] [Hand] [TrayBed] [NomNow] [Tray]
local notation "bed" => TrayBed.g 0
local notation "raw" => page point Hand.old

theorem raw_draws [Forecast.Ready] (age : (yr).age ≠ 0) (h : Center z) :
    DrawsAt (bare bed) (H raw) z :=
  draws_bare ((page_band age).draws z.1) (Tray.paid.healthy ..) (ne_of_center h)

variable [Warden.LowTheory]

theorem hol_bare (h : Center z) :
    Hol (bare bed) (disc fog z) := by
  rw [disc_prod]
  intro t ht hd
  refine Arc.opticRoot
    ((squeeze Tray.paid.width _).mono (disc_anti (by change xy 0 _ ≤ fog; eprice []))
      ht.fst (fun _ hu => (hd hu).1))
    ht.snd (fun _ _ => Tray.paid.healthy ..) ?_
  intro u hu
  exact h.band_moves (by rw [disc_prod]; exact hd hu)

section
variable [Entry] [T.Glide.Early] [FrontTheory]
  (m : Moves) (h : Center z) (cold : hall.level z.1 ≤ creep / 2)
include cold

omit [Entry] [Cast] [Home] [Hand] [TrayBed] [NomNow] [Tray] [Warden.LowTheory] in
private theorem cold_lt (hz : z' ∈ disc fog z) : hall.level z'.1 < creep := by
  rw [disc_prod] at hz
  linarith only [(abs_lt.mp (level_moves hz.1)).2, creep_cost.pos, cold]

include m h

theorem cold_spark [ArcTheory] [AxK.Theory] :
    Spark bed z Plate.pPhi (bare hall.ann.gCart) := by
  have safe (q) (hq : q ∈ disc fog z) :=
    (m.reach h hq).safe (cold_lt cold hq).le
  have back := (m.reach h mem_disc_self).back (cold_lt cold mem_disc_self).le
  have hol : Hol (bare hall.ann.gCart) (disc fog z) := by
    intro t ht hd
    refine Arc.opticRoot
      (scale_reg.cart_reg.hol z.1 back ht.fst ?_) ht.snd
      (fun _ hu => safe _ (hd hu)) (fun _ hu => h.band_moves (hd hu))
    rw [disc_prod] at hd
    exact fun _ hu => disc_anti (by eprice []) (hd hu).1
  refine ⟨hol_pPhi, (fun _ hq => (m.reach h hq).axial_price),
    conic_pPhi, hol, ?_, drift_pPhi ⟨_,hol⟩ (bare_axial (scale_reg.toric back))⟩
  intro q hq
  have lo := cold_lt cold hq
  apply (safe q hq).root_lip (Tray.paid.healthy ..) (h.band_moves hq)
  exact (hush ((m.reach h hq).central lo.le)
    (by linarith only [lo, creep_cost.pos])).mono (by eprice [])

theorem cold_flame [ArcTheory] [AxK.Theory] [Forecast.Ready]
    (age : (yr).age ≠ 0) (f : Hy (Pt → ℝ)) (x : Hy Pt) :
    Flame point.hall bed raw (clip f) z x Plate.pPhi (bare hall.ann.gCart) where
  toSpark := cold_spark m h cold
  ne := ne_of_center h
  model _ hq _ hx := by
    rw [sub_self, Pi.zero_apply]
    exact Reads.zero.congr ((clip_low f hx (cold_lt cold hq)).mono Eq.symm)
  hol_bare := Rain.hol_bare h
  draws := raw_draws age h
  low := Or.inl rfl
  edges _ := by rw [sub_self, abs_zero]; norm_num

end

end Cold

/-! ## The scan spark -/

variable [Cast] [TrayBed] [Hand]
local notation "bed" => TrayBed.g 0

/-- Plate ingredients of the estimate at a step. -/
structure Heat (p : Plate K) (Y : Plate.Fn K) : Prop where
  compass : Plate.Compass hall yr p Y
  regular : Plate.Regular (xy 0 (c 94)) p.target
  near : Plate.OnNear hall (200 * creep) p.S
  far : hall.lane = .main → ∀ z ∈ Plate.slit, hall.off z.1 ∈ Icc (-0.1) 0.049 → p.S z = 0
  price (z : PtK) (hs : hall.Scan (yr).X 0.005 z.1)
    (hc : hall.Cone (hall.coneWidth (yr).X 0.005) z.1 z.2) (hu : z.2 ⬝ᵥ z.2 = 1) :
    Price ((yr).f * (yr).page.v 213) (p.target z - bare bed z)

variable {p : Plate K} {Y : Plate.Fn K}
variable [T.Glide.Early] [FrontTheory]

/-- A point in the low arena at which the correction may be
clipped (see `clip`), in one of the non-quiet cases. The corrected
integral here must be exactly axial momentum. -/
theorem Heat.edge [T.Fill.Entry] (hh : Heat p Y) (hz : Reach z)
    (hi : creep / 10 ≤ hall.level z.1)
    (h : hall.level z.1 ≤ creep ∨ hall.lane = .main ∧ -0.0997 ≤ hall.off z.1) :
    Y z = Plate.pPhi z := by
  rcases h with lo|⟨hl,off⟩
  · apply hh.compass.quiet _ hz.pool
    · intro zone
      have lb : 10^9 * creep ≤ hall.level z.1 := zone.2.1
      linarith only [lb, lo, creep_cost.pos]
    filter_upwards [eventually_high_nhdsZ fog] with x hx
    refine hh.near _ (Plate.ne_zero_of_mem_band (Plate.disc_subset_band hz.band fog_pos.le hx)) ?_
    change x ∈ disc fog z at hx
    rw [disc_prod] at hx
    obtain ⟨a,b⟩ := abs_lt.mp (level_moves hx.1)
    rw [abs_le]
    constructor <;> linarith only [a,b,hi,lo,creep_cost.pos]
  · have cap : hall.off z.1 ≤ 0.0489 := (le_max_right ..).trans (hz.cap hl)
    apply hh.compass.quiet _ hz.pool
    · intro zone
      exact (T.Fill.Entry.holds.nudge hl z.1 (le_trans (by norm_num) off)
        (cap.trans (by norm_num))).2.1.not_ge (zone.2.2 hl)
    filter_upwards [eventually_high_nhdsZ fog] with x hx
    refine hh.far hl _
      (Plate.ne_zero_of_mem_band (Plate.disc_subset_band hz.band fog_pos.le hx)) ?_
    change x ∈ disc fog z at hx
    rw [disc_prod] at hx
    obtain ⟨a,b⟩ := abs_lt.mp (off_moves hx.1)
    constructor <;> linarith only [a,b,off,cap]

theorem Heat.edge_bound {x : Hy Pt} (hh : Heat p Y) (hz : Reach z) (hx : Reads z x)
    (h : Ev (R point.hall.s x.1 ≤ 0.0005 ∨ 0.098 ≤ R point.hall.s x.1)) :
    |Y z - Plate.pPhi z| < 0.0001 := by
  refine lt_of_le_of_lt (hh.compass.edges _ hz.pool ?_) ?_
  · rcases ev_or.mp h with lo|hi
    · left
      rw [show (5 / 10000:K) = 0.0005 by norm_num]
      exact (reads_R hx.fst).le reads_dec lo
    · right
      rw [show (98 / 1000:K) = 0.098 by norm_num]
      exact reads_dec.le (reads_R hx.fst) hi
  · have hd := FrontTheory.conditions.coins.d.pos
    have d := FrontTheory.conditions.d_le_eta.trans sound.eta_tiny
    have ub := pow_le_pow_of_le_one hd.le (d.trans (by norm_num))
      (show 1 ≤ s 500 from s_pos (by decide))
    rw [pow_one] at ub
    exact ub.trans_lt (d.trans_lt (by norm_num))

variable [Home] [NomNow] [Tray] [LowTheory]

theorem Heat.target_error (hh : Heat p Y) (hz : Reach z)
    (hi : creep / 10 ≤ hall.level z.1) :
    Price pullPrice (bare bed z - p.target z) := by
  /- Normalize spatial momentum (only the unit-sphere estimate
  is charged to the iteration). -/
  let r := Hall.length z.2
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hz.length.1
  have pr : Price 0 r := by
    have bound : r ≤ 1.04 := hz.length.2
    zprice +sign [hr,bound]
  have inv := inv_pos.mpr hr
  have hc : hall.Cone (hall.coneWidth (yr).X 0.005) z.1 (r⁻¹ • z.2) := by
    refine ⟨smul_ne_zero inv.ne' hz.ne, ?_⟩
    rw [signal_smul _ _ _ inv]
    apply hz.cone.trans
    apply le_add_of_le_of_nonneg
    · unfold Hall.aperture
      linarith only [sound.eta_pos]
    exact div_nonneg (by norm_num) stamp_X.pos.le
  have hu : (r⁻¹ • z.2) ⬝ᵥ (r⁻¹ • z.2) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← square]
    change _ * (_ * r ^ 2) = _
    rw [sq, inv_mul_cancel_left₀ hr.ne', inv_mul_cancel₀ hr.ne']
  have e := hh.price (Plate.zoom r⁻¹ z) (hz.scan hi) hc hu
  have rt : bare bed (Plate.zoom r⁻¹ z) = r⁻¹ • bare bed z :=
    (Tray.paid.healthy ..).root_smul inv.le _
  rw [rt, hh.regular.conic hz.ne inv, ← smul_eq_mul r⁻¹, ← smul_sub] at e
  have back := pr.smul e
  rw [smul_inv_smul₀ hr.ne'] at back
  rw [← neg_sub]
  apply back.neg.mono
  change pullPrice ≤ 0 + (xw 0 * (menu 0).ratio) * (menu 0).v 213
  eprice []

variable [Entry] [T.Fill.Entry] [Forecast.Ready]
local notation "sheet" => page point Hand.old

theorem hot_flame (age : (yr).age ≠ 0)
    (m : Moves) (hh : Heat p Y) (h : Center z) (hot : creep / 2 < hall.level z.1)
    {f : Hy (Pt → ℝ)} (model : ModelsOn (Y - Plate.pPhi) f Plate.band)
    {x : Hy Pt} (hx : Reads z x) :
    Flame point.hall bed sheet (clip f) z x Y p.target := by
  have reach := m.reach h mem_disc_self
  have high {z'} (hz : z' ∈ disc fog z) : creep / 10 ≤ hall.level z'.1 := by
    rw [disc_prod] at hz
    linarith only [(abs_lt.mp (level_moves hz.1)).1, hot, creep_cost.pos]
  have w : (yr).x * c 100 ≤ fog := by
    change xy 0 _ ≤ fog
    eprice []
  refine {
    energy := (hh.compass.hol _ h.band).mono (disc_anti w)
    cap := fun q hq => (hh.compass.paid q (m.reach h hq).band
      ((m.reach h hq).radius.2.trans (by norm_num))).mono (neg_le_neg w)
    conic := hh.compass.conic
    hol := (hh.regular.hol _ h.band).mono (disc_anti (by eprice []))
    match_root := fun q hq => hh.target_error (m.reach h hq) (high hq)
    torque := hh.compass.invariant _ reach.pool
    ne := reach.ne
    model := ?_
    hol_bare := hol_bare h
    draws := raw_draws age h
    low := Or.inr ⟨_, FrontTheory.link.d.pow _,
      pow_pos FrontTheory.conditions.coins.d.pos _, hh.compass.low _ reach.pool⟩
    edges := hh.edge_bound reach hx
  }
  intro q hq _ hread
  have r := m.reach h hq
  exact reads_clip hread (model r.band hread)
    (fun e => sub_eq_zero.mpr (hh.edge r (high hq) e))

/-- Transfer the low optical integrals to real fields. -/
theorem warmed [FilterTheory] [TransferTheory] [ArcTheory] [AxK.Theory]
    (m : Moves) (step : (yr).age ≠ 0 → ∃ p Y, Heat p Y) :
    Ev (energy here point.hall sheet) := by
  by_cases age : (yr).age = 0
  · exact first.mono fun e hi => (hi (e.mpr age)).elim
  obtain ⟨p,Y,hh⟩ := step age
  have lifts : LiftsOn (Y - Plate.pPhi) Plate.band :=
    hh.compass.lifts.sub ⟨pPhi, fun z _ _ h => (draws_pPhi z).reads h⟩
  obtain ⟨f,model⟩ := lifts
  refine gauge (g := bed) (clip f) ?_ (clipped f)
  intro _ z x hx want
  have h := center hx want
  rcases le_or_gt (hall.level z.1) (creep / 2) with cold|hot
  · exact ⟨_,_,cold_flame m h cold age f x⟩
  · exact ⟨_,_,hot_flame age m hh h hot model hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

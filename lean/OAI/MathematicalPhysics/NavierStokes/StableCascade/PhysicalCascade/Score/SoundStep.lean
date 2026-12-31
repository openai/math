module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Forecast
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.ManeuversOfGapAndReserveReturns
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Score.Flight
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Seats
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands
import OAI.Analysis.AsymptoticField.Representatives

/-!
# Wind script soundness

Via the grid-to-trail transfer in `Flight`, we apply the Paper II
exterior estimates and the reserve-return law.

After passing to Col, the walk finishes near the endpoint of a continuous
trail. Thus to check a stamp along the trail (needed e.g. for accessing
the log zones), we can use a single raw measurement at the very end of
the walk. This works even if the stamp isn't defined through the whole
interval (we'll use it on a suffix).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PhysicalCascade.Score

open Analysis.AsymptoticField Set
open scoped FastVector FastCol

open Calendar
open Guard TwoRegionControl

namespace Flight

variable [Scale]

lemma infinitesimal {x : 𝓡} (hx : ‖x‖ < 1) {c : ℝ} (hc : 0 < c) : |x| < fixed c := by
  refine col_lt (by simpa using fixed_lt.mpr hc |>.le) ?_
  rwa [norm_abs_eq_norm, norm_fixed hc.ne']

lemma leave_represents : Represents (fun _ => 0.055) Guard.sEnd := Represents.ofScientific ..

lemma ball_up {x c : RepresentativeSequence R3}
    {r : RepresentativeSequence ℝ} {X C : AsymptoticVector3} {R : 𝓡}
    (hx : VRep x X) (hc : VRep c C) (hr : Represents r R)
    (h : Ev i, x i ∈ Metric.closedBall (c i) (r i)) :
    clen (X - C) ≤ R :=
  (hx.sub hc).clen.le hr (h.mono fun _ hi => (dist_eq_norm ..).ge.trans hi)

lemma ball_down {x c : RepresentativeSequence R3}
    {r : RepresentativeSequence ℝ} {X C : AsymptoticVector3} {R : 𝓡}
    (hx : VRep x X) (hc : VRep c C) (hr : Represents r R)
    (h : clen (X - C) < R) : Ev i, x i ∈ Metric.closedBall (c i) (r i) :=
  ((hx.sub hc).clen.lt hr h).mono fun _ hi => (dist_eq_norm ..).le.trans hi.le

lemma carry {x c y : AsymptoticVector3} {r s : 𝓡} (hx : clen (x - c) ≤ r)
    (hs : 0 ≤ s) (lt : ‖r‖ < ‖s‖) (d : ‖y - x‖ < ‖s‖) :
    clen (y - c) < s := by
  refine col_lt hs ?_
  have h := norm_mono (clen_nonneg _) hx
  rw [norm_clen] at h ⊢
  exact um_trans_lt d (h.trans_lt lt)

variable [p : Params]

lemma gift_represents : Represents gift PacketTravel.gift :=
    (Represents.natCast 8).mul (MemoryGeometry.Fares.represents_span _)

lemma subreserve_rep : VRep subreserve PacketTravel.subreserve :=
  MemoryGeometry.Fares.rep_recipient.add
    (MemoryGeometry.Fares.single (MemoryGeometry.Fares.represents_span _) _)

open PacketTravel (spanW)

lemma span_pos (r : ℝ) : 0 < spanW r := mul_pos (cpowN_pos _) (cpowN_pos _)
lemma gift_pos : 0 < PacketTravel.gift := mul_pos (by norm_num) (span_pos _)

lemma carry_gift [HarmonicTransfer.FarApart] {x c y : AsymptoticVector3} {a b : ℝ}
    (hx : clen (x - c) ≤ fixed a * PacketTravel.gift)
    (lt : a < b) (d : ‖y - x‖ ≤ pitch) :
    clen (y - c) < fixed b * PacketTravel.gift := by
  rw [← sub_add_sub_cancel _ x]
  refine (clen_add_le ..).trans_lt ((add_le_add le_rfl hx).trans_lt ?_)
  rw [← lt_sub_iff_add_lt, ← sub_mul, ← fixed_sub]
  have dp := sub_pos.mpr lt
  have p : 0 < fixed (b - a) := by simpa using fixed_lt.mpr dp
  refine col_lt (mul_pos p gift_pos).le ?_
  rw [norm_clen, norm_mul, norm_fixed dp.ne', one_mul]
  exact d.trans_lt (by trop [])

lemma end_back : Guard.sEnd ≤ tBack := (Guard.sEnd_lt_dStart.trans Guard.dStart_lt_back).le

/-! ## Calendar landmarks on a flight -/

variable [Calendar] [Almanac] [Propellant] (F : Flight)

abbrev part (r : Chamber) := Ev i, r.Part i (F.a i) (F.b i) (F.c i)
abbrev cool (r : Chamber) := Ev i, r.Cool i (F.a i) (F.c i) (F.obs F.c i)

lemma minus_hi (hr : F.part .minus) : F.g.hi ≤ Guard.sEnd := by
  apply F.top.le leave_represents
  filter_upwards [hr] with i h
  rw [τ, h.1, ← time_leave i]
  exact time_mono _ _ h.2

abbrev year := Ev i, F.a i = 0

lemma main_span (hr : F.part .main) (ha : F.year) : Guard.sEnd ≤ F.g.lo ∧ F.g.hi ≤ 1 := by
  refine ⟨leave_represents.le F.bottom ?_, F.top.le Represents.one ?_⟩
  · filter_upwards [hr, ha] with i h y
    rw [τ, y, ← time_leave_succ i]
    exact time_mono _ _ (h y)
  · filter_upwards [ha] with i y
    rw [τ, y, time_zero]
    exact epoch_le_one ..

lemma after_arr (hr : F.part .minus) (h : Guard.sStart < F.g.hi) :
    Ev i, arr i < F.c i := by
  filter_upwards [hr, Guard.sStart_represents.lt F.top h] with i he hi
  rw [τ, he.1, ← time_arr i] at hi
  exact (time_mono _ _).reflect_lt hi

lemma after_land (hr : F.year) (h : Guard.dStart < F.g.hi) :
    Ev i, land i < F.c i := by
  filter_upwards [hr, Guard.dStart_represents.lt F.top h] with i he hi
  rw [τ, he, ← time_land i] at hi
  exact (time_mono _ _).reflect_lt hi

lemma depart (hr : F.year)
    (b : Ev i, F.b i = leave i + 1) (c : Ev i, F.c i = K i) :
    F.g.lo = Guard.sEnd ∧ F.g.hi = 1 ∧ (Ev i, F.τ i (F.c i) = 1) := by
  have tc : Ev i, F.τ i (F.c i) = 1 := by
    filter_upwards [hr, c] with i ha hc
    rw [τ, ha, hc, time_issue]
  refine ⟨Represents.eq (F.bottom.congr ?_) leave_represents, (F.top.congr tc).eq Represents.one, tc⟩
  filter_upwards [hr, b] with i ha hb
  rw [τ, ha, hb, time_leave_succ]

lemma pockets_at (ha : Ev i, F.a i ≠ 0) (j : RepresentativeSequence ℕ) :
    Ev i, F.τ i (j i) ∈ pockets i :=
  ha.mono fun _ h => time_pockets h

lemma late (ha : Ev i, F.a i ≠ 0) : F.g.span ⊆ Icc 1 Slot.last :=
  Icc_subset_Icc (Represents.one.le F.bottom ((F.pockets_at ha F.b).mono fun _ h => h.1))
    (F.lifetime F.g.last.mem).2

/-! ## Stamp transfer -/

abbrev Raw := ℕ → ℝ → R3 → ℝ
abbrev measured (m : Raw) (j : RepresentativeSequence ℕ) (i : ℕ) :=
  m i (F.τ i (j i)) (F.obs j i)

lemma gain {c : RepresentativeSequence ℝ} (h : Ev i, Real.exp (F.cost i) ≤ c i) :
    Ev i, (F.f i).gain (F.b i) (F.c i) (c i) := by
  filter_upwards [h, F.script] with i hi w m
  exact ((F.dial i).gain w.toWalk m).trans hi

namespace Trace

open Guard.Keel

variable [Guard.Keel] [far : HarmonicTransfer.FarApart] {F : Flight} (T : F.Trace)
include far

section
variable {I : Set 𝓡} {z : Guard.Stamp} {m : Raw} {D : ℕ → Set ℝ} {t : 𝓡}

/-- Compare at a point on the trail to a final stamp (at finish of the observed walk). -/
lemma suffix (hz : Guard.Seal v I z) (ht : t ∈ F.g.span)
    (sub : Icc t F.g.hi ⊆ I) :
    ‖z t (T.q.x t) - z F.g.hi T.finish‖ < 1 := by
  have a := hz.holds ht.2 sub (T.along.track.mono (Icc_subset_Icc_left ht.1))
  refine um_symm_lt (um_trans_lt ?_ a)
  have hi := sub (right_mem_Icc.mpr ht.2)
  apply (hz.lip hi hi _ _).trans_lt
  rw [sub_self, norm_zero]
  trop [T.finish_near]

include T in
lemma drift (hz : Guard.Seal v I z) (hr : Reflects D m z)
    (sub : F.g.span ⊆ I)
    (hb : Ev i, F.τ i (F.b i) ∈ D i)
    (hc : Ev i, F.τ i (F.c i) ∈ D i) :
    Ev i, |F.measured m F.b i - F.measured m F.c i| ≤ pad := by
  have h : ‖z F.g.lo T.start - z F.g.hi T.finish‖ < 1 := by
    refine um_trans_lt ?_ (T.suffix hz F.g.first.mem sub)
    have lo := sub F.g.first.mem
    apply (hz.lip lo lo _ _).trans_lt
    rw [sub_self, norm_zero]
    trop [T.start_near]
  exact (((hr F.bottom T.start_rep hb).sub (hr F.top T.finish_rep hc)).abs.lt
    (represents_fixed pad) (infinitesimal h pad_pos)).mono fun _ => le_of_lt

lemma positive (hz : Guard.Seal v I z) (hr : Reflects D m z)
    (hc : Ev i, F.τ i (F.c i) ∈ D i)
    {r : ℝ} (hr' : 0 < r) (h : Ev i, r ≤ F.measured m F.c i)
    (ht : t ∈ F.g.span) (sub : Icc t F.g.hi ⊆ I) :
    0 < z t (T.q.x t) := by
  have lo := (represents_fixed _).le (hr F.top T.finish_rep hc) h
  have lt := (abs_lt.mp (infinitesimal (T.suffix hz ht sub) hr')).1
  linarith only [lo, lt]

lemma safe (hz : Guard.Seal v I z) (hr : Reflects D m z)
    (hc : Ev i, F.τ i (F.c i) ∈ D i)
    {r : ℝ} (hr' : r < 1) (h : Ev i, F.measured m F.c i ≤ r)
    (ht : t ∈ F.g.span) (sub : Icc t F.g.hi ⊆ I) :
    z t (T.q.x t) < 1 := by
  have hi := (hr F.top T.finish_rep hc).le (represents_fixed _) h
  have lt := (abs_lt.mp (infinitesimal (T.suffix hz ht sub) (sub_pos.mpr hr'))).2
  rw [fixed_sub, fixed_one] at lt
  exact (sub_lt_sub_iff_right _).mp (lt.trans_le (sub_le_sub_left hi _))

end

variable [r : Guard.Rooms] [Guard.Patch] [BufferedCylinder.Day] [Guard.Shoal] [Echo]

lemma inside {t} (ht : t ∈ F.g.span) : T.q.x t ∈ Guard.arena :=
  Shoal.contained (F.lifetime ht) <|
  T.positive Shoal.room Echo.q (holds_of_all fun _ => time_season ..)
    (by norm_num) (F.script.mono fun _ h => h.bay.1) ht
    ((Icc_subset_Icc_left ht.1).trans F.lifetime)

section
include T

lemma drift_bay : Ev i, BayPad i (F.a i) (F.b i) (F.c i) (F.obs F.b i) (F.obs F.c i) := by
  have q := T.drift Shoal.room Echo.q F.lifetime
    (holds_of_all fun _ => time_season ..)
    (holds_of_all fun _ => time_season ..)
  have e : Ev i, F.a i ≠ 0 → |F.measured E F.b i - F.measured E F.c i| ≤ pad :=
    holds_imp.mpr fun ha => T.drift Shoal.pocket Echo.e
      ((F.late ha).trans (Icc_subset_Icc_left watch.back_one.le))
      (F.pockets_at ha _) (F.pockets_at ha _)
  exact (q.and e).mono fun _ h => ⟨h.1, h.2⟩

lemma drift_level (r : Chamber) (hr : F.part r)
    (h : Ev i, r.Awake i (F.a i) (F.b i)) :
    Ev i, |F.measured r.stamp F.b i - F.measured r.stamp F.c i| ≤ pad := by
  cases r with
  | minus =>
    have a : Guard.sStart ≤ F.g.lo := by
      apply Guard.sStart_represents.le F.bottom
      filter_upwards [h, hr] with i hi w
      rw [τ, w.1, ← time_arr i]
      exact time_mono _ _ (hi.resolve_left (not_not_intro w.1))
    exact T.drift Shoal.minus_seal Echo.s (Icc_subset_Icc a (F.minus_hi hr))
      (holds_of_all fun _ => trivial) (holds_of_all fun _ => trivial)
  | main =>
    have b : Ev i, F.τ i (F.b i) ∈ wakes i := h.mono fun _ hi => time_wakes hi
    apply T.drift Shoal.main Echo.d (Icc_subset_Icc
      (Guard.dStart_represents.le F.bottom (b.mono fun _ hi => hi.1)) (F.lifetime F.g.last.mem).2) b
    filter_upwards [h, F.script] with i hi w
    exact time_wakes (hi.imp_right (fun le => le.trans w.order))

end

/-! ## Whole-path logarithmic budget -/

abbrev spent := T.q.amount F.g.hi - T.q.amount F.g.lo

/-- Sharp charge from two adjacent log zones; use extra late-zone
condition only when the cut is strictly before the end of the flight. -/
lemma charge_two {l d u : 𝓡} {z : Guard.Stamp}
    (early : Guard.LogZone v (Icc l d) (fun _ x => x ∈ Guard.arena) Guard.toll Guard.logBudget)
    (late : Guard.LogZone v (Icc d u)
      (fun t x => x ∈ Guard.arena ∧ z t x < 1) Guard.toll Guard.logBudget)
    (hl : l ≤ F.g.lo) (hu : F.g.hi ≤ u)
    (hz : d < F.g.hi → ∀ t ∈ F.g.span, d ≤ t → z t (T.q.x t) < 1) :
    ‖T.spent‖ ≤ Guard.logBudget := by
  rcases le_or_gt F.g.hi d with e | e
  · exact early F.g.le (Icc_subset_Icc hl e) T.along (fun _ ht => T.inside ht)
      _ F.g.first.mem _ F.g.last.mem
  have whole : Guard.LogZone v (Icc l u)
    (fun t x => x ∈ Guard.arena ∧ (d ≤ t → z t x < 1)) Guard.toll Guard.logBudget :=
    (early.restrict le_rfl fun _ _ _ h => h.1).join
      (late.restrict le_rfl fun _ ht _ h => ⟨h.1, h.2 ht.1⟩)
  exact whole F.g.le (Icc_subset_Icc hl hu) T.along (fun t ht => ⟨T.inside ht, hz e t ht⟩)
    _ F.g.first.mem _ F.g.last.mem

lemma charge_late (ha : Ev i, F.a i ≠ 0) : ‖T.spent‖ ≤ Guard.logBudget := by
  refine Shoal.late_log F.g.le (F.late ha) T.along ?_ _ F.g.first.mem _ F.g.last.mem
  intro t ht
  refine ⟨T.inside ht, ?_⟩
  exact T.safe Shoal.pocket Echo.e (F.pockets_at ha _)
    (r := 1 - 0.06) (by norm_num)
    ((F.script.and ha).mono fun _ h => h.1.bay.2 h.2) ht
    (Icc_subset_Icc (watch.back_one.le.trans (F.late ha ht).1) (F.lifetime F.g.last.mem).2)

variable [Guard.EarlyLog]

lemma charge (c : Chamber) (e : F.part c) (cool : F.cool c) : ‖T.spent‖ ≤ Guard.logBudget := by
  cases c with
  | minus =>
    apply T.charge_two (z := Guard.minus) EarlyLog.early (EarlyLog.minus.restrict le_rfl
      fun _ _ _ h => ⟨h.1, Guard.round_inner Guard.sRad_pos h.2⟩)
      (F.lifetime F.g.first.mem).1 (F.minus_hi e)
    intro hot t ht le
    exact T.safe Shoal.minus_seal Echo.s
      (holds_of_all fun _ => trivial) (r := 0.70) (by norm_num)
      ((cool.and (F.after_arr e hot)).mono fun _ h => h.1 (.inr h.2)) ht
      (Icc_subset_Icc le (F.minus_hi e))
  | main =>
    by_cases late : ¬ F.year
    · exact T.charge_late (holds_not.mpr late)
    have y := not_not.mp late
    obtain ⟨lo, hi⟩ := F.main_span e y
    apply T.charge_two (z := r.d) EarlyLog.depart
      ((EarlyLog.main.restrict le_rfl fun _ ht _ h =>
        ⟨h.1, Guard.round_inner Guard.dRad_pos ((Shoal.parked ht _).symm.trans_lt h.2)⟩).join
        (Shoal.post_log.restrict le_rfl fun _ _ _ h => h.1)) lo hi
    intro hot t ht le
    have after := F.after_land y hot
    exact T.safe Shoal.main Echo.d (after.mono fun _ h => time_wakes (.inr h.le))
      (r := 0.70) (by norm_num) ((cool.and after).mono fun _ h => h.1 (.inr h.2)) ht
      (Icc_subset_Icc le (F.lifetime F.g.last.mem).2)

include T in
lemma amplification (c : Chamber) (e : F.part c) (cool : F.cool c) :
    Ev i, (F.f i).gain (F.b i) (F.c i) (inkGain i) := by
  have small : ‖T.bill‖ < Real.exp (p.S 165 * 0.2) := by trop [T.charge c e cool, T.bill_near]
  exact F.gain ((T.bill_represents.eventually_lt small).mono fun _ h =>
    Real.exp_le_exp.mpr ((le_abs_self _).trans h.le))

end Trace

/-! ## Reserve endpoints -/

namespace Trace
variable [Guard.Keel] {F : Flight} (T : F.Trace)
variable [far : HarmonicTransfer.FarApart]
include far

lemma power_gain {a b : ℝ} (h : T.spent ≤ clog (cpowN a)) (hl : a < b) :
    Ev i, (F.f i).gain (F.b i) (F.c i) (scalePower b i) := by
  have he : T.bill - T.spent < 1 :=
    col_lt zero_le_one (T.bill_near.trans_lt (by trop []))
  have lt : T.bill < clog (cpowN b) := by
    refine sub_lt_sub_iff_right (clog (cpowN a)) |>.mp
      ((sub_le_sub_left h _).trans_lt (he.trans ?_))
    rw [← clog_div (cpowN_pos _).ne' (cpowN_pos _).ne', div_eq_mul_inv, ← cpowN_neg,
      ← cpowN_add]
    simpa only [fixed_one, sub_eq_add_neg] using fixed_lt_clog_cpowN 1 (sub_pos.mpr hl)
  apply F.gain
  filter_upwards [T.bill_represents.lt ((represents_cpowN _).clog (cpowN_pos _).ne') lt] with i hi
  exact (Real.exp_le_exp.mpr hi.le).trans_eq (Real.exp_log (scalePower_pos _ _))

variable [Guard.Patch] [PacketTravel.ReserveReturn]
open PacketTravel (ReserveReturn)
open MemoryGeometry.Fares

include T in
lemma arrival (hr : F.year)
    (b : Ev i, F.b i = 0) (c : Ev i, F.c i = arr i)
    (h : Ev i, F.obs F.c i ∈ clean i 0.48) :
    Ev i, F.obs F.b i ∈ launchBall i ∧ (F.f i).gain (F.b i) (F.c i) (rcpow 0.01 i) := by
  have lo : F.g.lo = 0 := by
    apply Represents.eq _ Represents.zero
    apply F.bottom.congr
    filter_upwards [hr, b] with i ha hb
    rw [τ, ha, hb, time_origin]
  have hi : F.g.hi = Guard.sStart := by
    apply Represents.eq _ Guard.sStart_represents
    apply F.top.congr
    filter_upwards [hr, c] with i ha hc
    rw [τ, ha, hc, time_arr]
  have aim : PacketTravel.arriveAim (T.q.x Guard.sStart) := by
    rw [PacketTravel.arriveAim, ← hi, ← fixed_ofScientific]
    exact (carry_gift (ball_up T.finish_rep rep_recipient
      ((represents_fixed _).mul gift_represents) h) (by norm_num)
      (by rw [norm_sub_rev]; exact T.finish_near)).le
  have along := T.along
  rw [Grid.span, lo, hi] at along
  refine holds_and.mpr ⟨?_, ?_⟩
  · apply ball_down T.start_rep rep_recipient (represents_span _)
    have hit := ReserveReturn.arrive along.track aim
    rw [← lo] at hit
    exact carry hit (span_pos _).le (by trop []) (by trop [T.start_near])
  · have fee := ReserveReturn.arrive_bill along aim
    rw [← lo, ← hi] at fee
    exact T.power_gain fee (by apply Real.exp_lt_exp.mp; trop [])

include T in
lemma packet_trip (hr : F.year)
    (b : Ev i, F.b i = leave i + 1) (c : Ev i, F.c i = K i)
    (h : Ev i, F.obs F.c i ∈ packet i) :
    Ev i, F.obs F.b i ∈ protectedBall i 0.003 ∧
      (F.f i).gain (F.b i) (F.c i) (ratio i ^ 2 / rc i) := by
  obtain ⟨lo, hi, -⟩ := F.depart hr b c
  have aim : PacketTravel.yearAim (T.q.x 1) := by
    have shot := ball_up (T.finish_rep.smul (represents_cpowN Ex.N)) rep_recipient
      ((Represents.ofNat 2).mul (represents_span _)) (h.mono fun _ hh => hh.2)
    rw [PacketTravel.yearAim, ← hi]
    refine (carry shot (span_pos _).le (by trop []) ?_).le
    rw [← smul_sub, norm_smul, norm_sub_rev]
    trop [T.finish_near]
  have along := T.along
  rw [Grid.span, lo, hi] at along
  refine holds_and.mpr ⟨?_, ?_⟩
  · apply ball_down T.start_rep subreserve_rep ((represents_fixed _).mul gift_represents)
    have p : 0 < fixed (0.003 : ℝ) := by rw [fixed_ofScientific]; norm_num
    have n := norm_fixed (show (0.003 : ℝ) ≠ 0 by norm_num)
    have hit := ReserveReturn.year along.track aim
    rw [← lo] at hit
    exact carry hit (mul_pos p gift_pos).le (by trop [n]) (by trop [n, T.start_near])
  · have fee := ReserveReturn.year_bill along aim
    rw [← lo, ← hi] at fee
    have g := T.power_gain (b := Ex.N + Ex.N - Ex.Rc) fee
      (by apply Real.exp_lt_exp.mp; trop [])
    rw [scalePower_sub, scalePower_add] at g
    simp only [sq]
    exact g

variable [BufferedCylinder.Day] [Guard.Rooms] [Guard.Shoal] [Echo]

include T in
lemma send_trip (hr : F.year)
    (b : Ev i, F.b i = leave i + 1) (c : Ev i, F.c i = K i)
    (h : Ev i, F.obs F.c i ∈ send i) :
    Ev i, F.obs F.b i ∈ clean i 0.14 := by
  obtain ⟨lo, hi, tc⟩ := F.depart hr b c
  have t : tBack ∈ F.g.span := ⟨lo.le.trans end_back, watch.back_one.le.trans hi.ge⟩
  have late : Ev i, F.τ i (F.c i) ∈ pockets i :=
    tc.mono fun _ he => ⟨he.ge, (time_lt_last ..).le⟩
  have seen : Ev i, 0.03 ≤ F.measured E F.c i := by
    filter_upwards [h, tc] with i hn he
    rw [measured, he]
    exact hn
  have hit := T.positive Shoal.pocket Echo.e late (by norm_num) seen t
    (Icc_subset_Icc_right (F.lifetime F.g.last.mem).2)
  have recv := ReserveReturn.strip (T.along.track.mono
    (Icc_subset_Icc lo.le t.2)) (Shoal.pocket_patch hit)
  rw [← lo, ← fixed_ofScientific] at recv
  exact ball_down T.start_rep rep_recipient ((represents_fixed _).mul gift_represents)
    (carry_gift recv (by norm_num) T.start_near)

end Trace

/-! ## Return transfer -/

lemma returns [Guard.Keel] [Guard.Patch] [Guard.Rooms]
    [BufferedCylinder.Day] [HarmonicTransfer.FarApart] [Guard.Shoal] [Echo]
    [Guard.Seaworthy] [Guard.EarlyLog]
    [Atmosphere] [Classic] [PacketTravel.ReserveReturn] :
    Ev i, (F.f i).Return i (F.a i) (F.b i) (F.c i) := by
  obtain ⟨T⟩ := F.trace
  have mk := holds_of_all fun i => Route.Return.mk (f := F.f i) (i := i)
    (a := F.a i) (b := F.b i) (c := F.c i)
  simp only [holds_imp, holds_all_fin (α := Chamber)] at mk
  exact mk T.drift_bay T.drift_level T.amplification
    T.arrival T.send_trip T.packet_trip

end Flight

public theorem soundStep : WStep
    (HarmonicTransfer.FarApart Calendar Classic Echo Atmosphere Seaworthy
      EarlyLog Shoal PacketTravel.ReserveReturn)
    (: WindSound) := by
  filter_upwards
  intros
  refine ⟨?_⟩
  refine holds_mp ?_ (holds_of_all fun i => Sound.mk)
  simp only [holds_all, holds_imp]
  intro f a b c hf
  exact Flight.returns ⟨a, b, c, f, hf⟩

end StableCascade.PhysicalCascade.Score

end

end OAI.MathematicalPhysics.NavierStokes

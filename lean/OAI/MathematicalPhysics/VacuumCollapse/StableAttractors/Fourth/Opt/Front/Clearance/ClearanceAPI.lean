module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clearance.Clearance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthXBandLine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Foot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Safety -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibrationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshopAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# Clearance: warm rulings and angular sectors

Proof of the clearance assertions used for the optical charts (`Clearance.posts`).
* Regular: from cleared points to warm times on each ruling. Choose
  uniform neighborhoods (`neighborhoods`) separating nominal rulings;
  this gives clearance from foreign tapes too (`spot`).
* Narrow: same neighborhoods infinitely before bend; comoving coordinates.
* Sectors: choose angular margin first for label separation (`width`),
  then depth margin to fit the climate and clear sectors in raw
  coordinates (`joint`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clearance

set_option autoImplicit false
open Filter Topology

-- begin internal

namespace Make
open scoped Dominance Epoch Price

open Cyl Ep Set Kit Wedge
open scoped Accelerate

epoch_bundle Data where
  scale := ladder
  good := rates_good
  safety := Fill.safe_macro
  rim := wedges
  space := Kit.spacing
  arc := xArc
  book := uncutBook
  shop := workshop
  cal := calibration
  install := Fill.installed
  climate := Fill.climate
  deck := Fill.deck_track

/-! ## Radius convention

Hereafter use Fourth.Margin (normalized to ≤1). We choose uniform margins by
testing saturable requirements at every power-small radius.
-/

lemma fleck_dist_iff {E : Type} [NormedAddCommGroup E] {x y : ℋ E} :
    Fleck x y ↔ ¬ K.Lo 0 (dist x y) := by
  simp only [dist_eq_norm]
  exact ⟨fun h => by dominance only [h.not_lo],
    fun h => .of_not_lo (by dominance only [h])⟩

lemma fleck_of_dist {E : Type} [NormedAddCommGroup E] {x y : ℋ E} {r : ℋ ℝ}
    (hr : Fleck r 0) (d : Ev (dist x y ≤ r)) : Fleck x y :=
  fleck_dist_iff.mpr (by
    have : Ev (0 ≤ dist x y) := Ev.all dist_nonneg
    dominance only [Fleck.zero_iff.mp hr, d, this])

lemma fleck_limit {E : Type} [NormedAddCommGroup E] {x y : ℋ E} {d : ℋ ℝ}
    (f : Fleck x y) (hd : Fourth.Margin d) : Ev (dist x y ≤ d) := by
  dominance only [fleck_dist_iff.mp f, hd.mag, hd.pos]

variable [Epoch] {R : Region} {j : Task} {x y q : ℋ (X 4)} {i : ℋ Lens}
  {δ d t u r : ℋ ℝ}

def Clear (R : Region) (x : ℋ (X 4)) : Prop :=
  ∃ δ : ℋ ℝ, Fourth.Margin δ ∧ Ev (R.safeAt δ x)

lemma clear (hd : Bad.Room δ) (h : Ev (R.safeAt δ x)) : Clear R x := by
  obtain ⟨d, hd, _, le⟩ := Fourth.Margin.saturate_ev (P := fun d => d ≤ δ)
    fun _ _ f => by dominance only [f, hd.1, hd.2]
  refine ⟨d, hd, ?_⟩
  evt [h, le] with h le
  exact h.mono le

lemma Clear.safe (h : Clear R x) : Ev (x ∈ R.safe) := by
  obtain ⟨_, hd, h⟩ := h
  evt [h, hd.pos] with h pos
  exact h.mem pos.le

lemma half_safe (h : Ev (R.safeAt δ x)) (d : Ev (dist y x ≤ 0.5 * δ)) :
    Ev (R.safeAt (0.5 * δ) y) := by
  evt [h, d] with h d
  exact h.shift (by price only [d])

omit [Epoch] in
lemma half (hd : Fourth.Margin δ) : Fourth.Margin (0.5 * δ) :=
  hd.mul (by norm_num) (by norm_num)

lemma Clear.fleck (h : Clear R x) (f : Fleck y x) : Clear R y := by
  obtain ⟨_, hd, h⟩ := h
  exact ⟨_, half hd, half_safe h (fleck_limit f (half hd))⟩

section
open scoped Sat.Tactic
variable [Data]

/-! ## Warm stencil

Cleared points lie safely in the tube. In the interior the same clearance
puts us in the uncut region, away from the axis; in raw aligned coordinates
we have a punctured *stationary* wedge point as well.
-/

local macro "level" : tactic => `(tactic| constructor <;> norm_num)

lemma Clear.work (h : Clear .interior x) : Ev (x ∈ work 58) := by
  obtain ⟨_, ha⟩ := Data.rim.geom
  evt [ha, h.safe] with ha h
  have l := ha.level 58 (by level)
  exact l.subset ((l.punct _).mp h).1

lemma Clear.tube (h : Clear R x) : Ev (x ∈ tube 1) := by
  cases R
  · exact h.work.mono fun h => h.1
  · exact h.safe.mono fun h => h.1
  · exact h.safe.mono fun h => h.1

lemma Clear.inside (h : Clear R x) : Ev (x ∈ interior (Cyl.tube 1)) := by
  obtain ⟨d, hd, hx⟩ := h
  have room : Ev (∀ y, dist y x ≤ 0.5 * d → y ∈ Cyl.tube 1) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hy =>
      Clear.tube (R := R) ⟨_, half hd, half_safe hx hy⟩
  evt [room, (half hd).pos] with h p
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.closedBall_mem_nhds x p) (h ·))

lemma Clear.away (h : Clear .interior x) : OffAxis x := by
  obtain ⟨_, hd, hx⟩ := h
  exact Data.rim.off_of_ball (a := 58) (.all (by intro; level)) hd.pos hd.mag.2 hx

lemma Clear.visible (h : Clear R x) : Ev (x ∈ R.visible) := by
  cases R
  · obtain ⟨_, hd, hx⟩ := h
    exact (Data.safety _ hd _ hx).2
  · exact h.safe.mono fun e => ⟨e.1, le_trans (by norm_num) e.2.1⟩
  · exact h.tube

def Ring (z : ℋ (X 4)) : Prop :=
  Ev (z ∈ (drum 58).wedge ∩ (drum 58).punct)

lemma Ring.inside {z : ℋ (X 4)} (h : Ring z) :
    Ev (z ∈ interior ((drum 95).wedge ∩ (drum 95).punct)) := by
  obtain ⟨_, ha⟩ := Data.rim.geom
  evt [ha, h] with ha hz
  have a := ha.pair ha.station_near ha.station_near 58 (by level) 95 (by level)
    (by norm_num) (.inl rfl)
  rw [interior_inter]
  refine ⟨a.strict hz, ?_⟩
  have op : IsOpen (drum 95).punct := isOpen_ne_fun X.continuous_tail continuous_const
  rw [op.interior_eq]
  exact hz.2

lemma station_fleck (x : ℋ (X 4)) : Fleck (station.orbit.phi (chartInv x)) x := by
  obtain ⟨_, ha⟩ := Data.rim.geom
  exact (fleck_dist_iff.mpr (Data.rim.close (chartInv x))).symm.trans
    (.of_eq (ha.mono fun h => h.right x))

lemma Clear.ring (h : Clear .interior x) : Ring (chartInv x) := by
  obtain ⟨_, ha⟩ := Data.rim.geom
  evt [ha, h.safe, (h.fleck (station_fleck x)).work] with a hx hw
  obtain ⟨⟨⟨ht, _⟩, hs⟩, hp⟩ := ((a.level 58 (by level)).punct_mem x).mp hx
  exact ⟨⟨⟨ht, sub_nonpos.mpr hw.2⟩, hs⟩, hp⟩

lemma Clear.bulk (h : Clear .interior x) : Profile.bulk (chartInv x) := by
  refine ⟨(Ev.and_iff.mp h.ring).1, ?_⟩
  obtain ⟨_, hd, hx⟩ := h
  exact (Data.safety _ hd _ hx).1.2

lemma halo (a : ℋ ℝ) (h : Clear R (j.place a q)) : Halo R j a q := by
  intro y hy
  have c := h.fleck (y := y) (.of_not_lo (by dominance only [hy]))
  exact ⟨c.inside, by rintro rfl; exact ⟨c.ring.inside, .inl c.bulk⟩⟩

omit [Data] in
lemma regular_place [Cur] (hj : j.tail = false) (a : ℝ) (q : X 4) :
    j.place a q = q := by simp [Task.place, hj]

lemma regular_stage (hj : j.tail = false) (h : Clear R q) : Stage R j 0 q := by
  refine ⟨⟨?_, by simp [hj], ?_⟩, by simpa only [regular_place, hj] using h.visible⟩
  · have hm : j.mild = false := by cases j <;> first | rfl | contradiction
    simp only [Task.d, hj, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, inv_one, Task.heavy, hm]
    dominance only
  obtain ⟨_, hd, hx⟩ := h
  refine ⟨_, (half hd).mag, (half hd).pos, fun u du => halo _ ?_⟩
  simp only [regular_place, hj]
  exact ⟨_, half hd, half_safe hx du⟩

/-! ## Stamp along cleared rulings -/

abbrev During (R : Region) (i : ℋ Lens) (t : ℋ ℝ) := Ev (t ∈ (i.ruling R).times)

lemma schedule (hi : Ev i.Ok) : ∃ C : ℝ, 0 < C ∧ Ev (OnSchedule i C) := by
  obtain ⟨C, hc, h⟩ := Data.cal.schedule
  refine ⟨C, hc, ?_⟩
  evt [h, hi] with h hi
  exact h i hi

lemma line_fleck (hi : Ev i.Ok) (f : Fleck u t) :
    Fleck ((i.ruling R).pt u) ((i.ruling R).pt t) := by
  obtain ⟨C, _, g⟩ := Data.arc
  apply f.dom
  have d : Ev (‖(i.ruling R).pt u - (i.ruling R).pt t‖ ≤ C * ‖u - t‖) := by
    evt [g, hi] with g hi
    rw [← dist_eq_norm]
    cases R
    · exact (g i hi).1.vel u t
    · exact (g i hi).1.vel u t
    · exact (g i hi).2.vel u t
  dominance only [d]

lemma late (bound : ¬ K.Negl (Real.exp (rates.κ * t))) (f : Fleck u t) :
    Ev ((album i).s.lo < u) := by
  by_contra e
  have small : Ev (Real.exp (rates.κ * t) ≤
      Real.exp (rates.κ * -(Real.log K.val)^2) * Real.exp rates.κ) := by
    evt [Ev.not_iff.mpr e, f.ev one_pos] with e d
    change ¬ -(Real.log K.val)^2 < u at e
    rw [← Real.exp_add, Real.exp_le_exp, ← mul_add_one]
    exact mul_le_mul_of_nonneg_left
      (by price only [not_lt.mp e, (abs_lt.mp d).1]) Data.good.pos.le
  apply bound
  dominance only [small, Tariff.early_negl Data.good.pos, Ev.all (Real.exp_pos (rates.κ * t))]

/-- The simple inner stamp formula throughout a fleck. -/
def Stamped (i : ℋ Lens) (t : ℋ ℝ) : Prop :=
  ∀ u : ℋ ℝ, Fleck u t → Ev (dial .interior i u = u - i.t)

lemma early (hi : Ev i.Ok) (bound : ¬ K.Negl (depth rates i.t t))
    (early : ∀ u : ℋ ℝ, Fleck u t → Ev (u ≤ (album i).hi + i.t)) :
    OpenTime .interior i t ∧ Stamped i t := by
  obtain ⟨_, _, g⟩ := schedule hi
  have eq : Stamped i t := by
    intro u f
    evt [g, early u f] with g h
    exact (g.early u h).2
  refine ⟨⟨?_, ?_⟩, eq⟩
  · intro u f
    evt [g, early u f] with g h
    exact (g.early u h).1
  · intro s fs
    have f := fs.trans (.of_eq (eq t (.refl _)))
    refine Ev.and_iff.mpr ⟨late (i := i) bound f, ?_⟩
    have pos : Ev (0 < shutter) := Ev.all shutter_pos
    have f' : Fleck (s + shutter + i.t) t :=
      ((f.add Tariff.narrow).add (.refl _)).trans (.of_eq (Ev.all (by intro; ring)))
    evt [early _ f', pos] with e p
    change s < (album i).hi
    price only [e, p]

omit [Data] in
lemma here (hi : Ev i.Ok) (ht : During .interior i t) : Cast.Here (.rule i) t := by
  refine ⟨hi, ht.mono fun h => ⟨h, ?_, ?_⟩⟩ <;> simp [Cast.Rule, Cast.Stem]

omit [Data] in
lemma sober : Ev (¬ (Cast.rule i).Printing) := Ev.all (by intro; simp [Cast.Printing])

structure Line (R : Region) (i : ℋ Lens) (t : ℋ ℝ) : Prop where
  ok : Ev i.Ok
  during : During R i t
  clear : Clear R ((i.ruling R).pt t)

lemma Line.live_i (h : Line .interior i t) : Cast.Live (.rule i) t := by
  apply (Data.space.depth.axis (here h.ok h.during) sober).mpr
  exact h.clear.away

lemma Line.open_i (h : Line .interior i t) :
    OpenTime .interior i t ∧ Stamped i t := by
  have mag : K.Mag 0 (depth rates i.t t) := h.live_i.mag
  refine early h.ok (by dominance only [mag]) fun u f => ?_
  -- Clearance transports to u; use exit at 98.
  have hw := (h.clear.fleck (line_fleck h.ok f)).work
  obtain ⟨_, a⟩ := Data.rim.geom
  obtain ⟨_, b⟩ := Data.space.atlas
  evt [hw, a, b, h.ok, (Data.shop.per h.ok).terminal] with hw a b ok term
  rw [term.1, sub_add_cancel]
  have flight := b.flight (c := .rule i) ok
  have ex := flight.exit (a := 98) (by level)
  exact (ex.work_iff u).mp ⟨hw.1, hw.2.trans (by price only [a.delta])⟩

/-- The two X regions. Times are strictly between arc endpoints;
neither endpoint can lie in a cleared ball. -/
lemma x_time (h : Line R i t)
    {a b : ℋ ℝ} {C : ℝ} (hc : 0 < C)
    (arc : Ev (XArc R.rulingSide (i.ruling R) a b C))
    (zone : Ev (R.safe = zoneX R.rulingSide 0.8 macroX)) :
    ∃ d : ℋ ℝ, Fourth.Margin d ∧ Ev (d / C ≤ t - a ∧ d / C ≤ b - t) := by
  obtain ⟨d, hd, g⟩ := h.clear
  refine ⟨d, hd, ?_⟩
  have low : Ev (macroX < C⁻¹) :=
    Data.climate.aperture.1 (gt_mem_nhds (inv_pos.mpr hc))
  evt [g, hd.pos, h.during, arc, zone, low] with g pos ht arc zone low
  let l := i.ruling R
  have into (u : ℝ) (hu : |u-t| ≤ d / C) :
      l.pt u ∈ zoneX R.rulingSide 0.8 macroX := by
    rw [← zone]
    exact g ((arc.vel u t).trans (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hu))
  have after (u : ℝ) (du : |u-t| ≤ d / C) (hu : u ∈ l.times) : a < u :=
    lt_of_not_ge fun le => (not_le_of_gt (by norm_num : (0.1 : ℝ) < 0.8))
      (((into u du).2.1).trans (arc.inlet u hu le))
  have at' := after t (by rw [sub_self, abs_zero]; positivity) ht
  constructor
  · apply le_of_not_gt
    intro bad
    rw [← abs_of_pos (sub_pos.mpr at'), abs_sub_comm] at bad
    exact lt_irrefl _ (after a bad.le (arc.times ⟨le_rfl, arc.ab⟩))
  · apply le_of_not_gt
    intro bad
    rw [← abs_of_nonneg (sub_nonneg.mpr (arc.finish t ht))] at bad
    exact low.not_ge (arc.endcap.trans (into b bad.le).2.2)

omit [Data] in
lemma exp_firm (hu : ordinary.Dom u 1) :
    ordinary.Dom (Real.exp (rates.κ * u)) 1 ∧ K.Mag 0 (Real.exp (rates.κ * u)) := by
  obtain ⟨a, h⟩ := hu.exists_cv
  have g : Cv (Real.exp (rates.κ * u)) (Real.exp (rates.κ * a)) := (h.const_mul _).rexp
  have pos := Real.exp_pos (rates.κ * a)
  exact ⟨g.dom, by dominance only [pos, g.dom, g.ev (lt_mem_nhds (half_lt_self pos))]⟩

lemma x_stamp (h : Line R i t) {a b : ℋ ℝ} {C : ℝ} (hc : 0 < C)
    (arc : Ev (XArc R.rulingSide (i.ruling R) a b C))
    (zone : Ev (R.safe = zoneX R.rulingSide 0.8 macroX))
    (album_eq : Ev (R.roster = xAlbum))
    (ends : Ev (0 ≤ dial R i a ∧ dial R i b ≤ (xAlbum i).hi)) :
    WarmTime R i t ∧ ordinary.Dom (t-a) 1 := by
  obtain ⟨d, hd, g⟩ := x_time h hc arc zone
  obtain ⟨D, hp, sch⟩ := schedule h.ok
  have times (u : ℋ ℝ) (f : Fleck u t) : During R i u := by
    have close : Ev (‖u-t‖ ≤ d / C) := by dominance only [f.not_lo, hd.mag, hd.pos, hc]
    evt [close, g, arc] with d g arc
    exact arc.times ⟨by price only [g.1, (abs_le.mp d).1], by price only [g.2, (abs_le.mp d).2]⟩
  have tick (s : ℋ ℝ) (f : Fleck s (dial R i t)) : Ev (s ∈ Ioo 0 (xAlbum i).hi) := by
    have close : Ev (‖s - dial R i t‖ < D⁻¹ * (d/C)) := by
      dominance only [f.not_lo, hd.mag, hd.pos, hc, hp]
    evt [arc, g, hd.pos, close, sch, ends, h.during] with arc g pos c sch e ht
    have ga : a ≤ t := sub_nonneg.mp ((div_pos pos hc).le.trans g.1)
    have gb : t ≤ b := sub_nonneg.mp ((div_pos pos hc).le.trans g.2)
    unfold dial at c e
    have lo := (sch.increasing _ _ _ (arc.times ⟨le_rfl, arc.ab⟩) ht ga).1
    have hi := (sch.increasing _ _ _ ht (arc.times ⟨arc.ab, le_rfl⟩) gb).1
    have cm := abs_lt.mp c
    constructor
    · have mul := mul_le_mul_of_nonneg_left g.1 (inv_pos.mpr hp).le
      price only [cm.1, mul, lo, e.1]
    · have mul := mul_le_mul_of_nonneg_left g.2 (inv_pos.mpr hp).le
      price only [cm.2, mul, hi, e.2]
  have bound : ordinary.Dom (dial R i t) 1 := by
    have tk := tick _ (.refl _)
    dominance only [(Data.shop.per h.ok).bounded,
      tk.mono fun h => h.1, tk.mono fun h => h.2]
  refine ⟨⟨⟨times, ?_⟩, ?_, fun _ => bound, ?_⟩, ⟨C, ?_⟩⟩
  · intro s f
    evt [tick s f, album_eq] with h eq
    rw [eq]
    exact ⟨(neg_nonpos.mpr (sq_nonneg _)).trans_lt h.1, h.2⟩
  · exact (exp_firm bound).2.congr (album_eq.mono fun eq => by rw [eq]; rfl)
  · intro f
    exfalso
    exact Ev.not_iff.mp (Ev.all fun h => lt_irrefl (0 : ℝ) h.1) (tick _ f.symm)
  · evt [arc, hd.pos, g] with arc d g
    rw [Real.norm_eq_abs, abs_one, mul_one]
    have := div_pos d hc
    exact abs_le.mpr ⟨by price only [hc, this, g.1], by price only [this, g.2, arc.length]⟩

lemma Line.annular (h : Line .annulus i t) :
    WarmTime .annulus i t ∧ ordinary.Dom (t - i.t) 1 := by
  obtain ⟨C, hc, arcs⟩ := Data.arc
  obtain ⟨_, hp, sch⟩ := schedule h.ok
  refine x_stamp h (b := i.finish) (zero_lt_one.trans_le hc) ?_ (.all rfl) (.all rfl) ?_
  · evt [arcs, h.ok] with arcs ok
    exact (arcs i ok).1
  · evt [sch, (Data.shop.per h.ok).terminal] with s term
    have e := (s.early i.t (le_add_of_nonneg_left term.2.le)).2.trans (sub_self _)
    exact ⟨e.ge, le_trans (le_add_of_nonneg_right (inv_pos.mpr hp).le) s.finish⟩

lemma Line.warm (h : Line R i t) : WarmTime R i t := by
  cases R
  · obtain ⟨o, stamp⟩ := h.open_i
    have eq := stamp _ (.refl _)
    refine ⟨o, h.live_i.mag.congr ?_, fun ht => (ht rfl).congr ?_, fun _ => rfl⟩
    · evt [eq] with e
      rw [e]
      rfl
    · exact eq.mono fun e => e.symm
  · exact h.annular.1
  · obtain ⟨C, hc, arcs⟩ := Data.arc
    obtain ⟨_, hp, sch⟩ := schedule h.ok
    refine (x_stamp h (a := i.entry) (b := i.stop) (zero_lt_one.trans_le hc)
      ?_ (.all rfl) (.all rfl) ?_).1
    · evt [arcs, h.ok] with arcs ok
      exact (arcs i ok).2
    · evt [sch, (Data.shop.per h.ok).terminal] with s term
      exact ⟨(add_pos term.2 (inv_pos.mpr hp)).le.trans s.entry, s.stop.le⟩

lemma Line.exterior (h : Line .exterior i t) :
    Ev (0.2 ≤ rad ((i.ruling .exterior).pt t)) := by
  obtain ⟨_, _, g⟩ := schedule h.ok
  evt [g, h.during, h.warm.tick _ (.refl _)] with g ht e
  obtain ⟨mh, low, eq⟩ := g.trace .outer _ ht e.1.le
  have upper := g.compact (stamp i .outer t) ⟨e.1.le, mh⟩
  change 0.5 ≤ _ at low
  change 0.2 ≤ rad (Ray.event t (i.line .outer t))
  rw [← eq, readCylinder, rad_cross]
  · price only [upper]
  · exact ⟨by price only [low], by price only [upper]⟩

lemma Line.unique (h : Line R i t) {k : ℋ Lens} (hk : Ev k.Ok) (hu : During R k u)
    (f : Fleck ((i.ruling R).pt t) ((k.ruling R).pt u)) : Ev (i = k) := by
  have close := fleck_dist_iff.mp f
  cases R
  · exact Data.space.silence.inner h.live_i (here hk hu) close
  · exact Data.space.silence.inner ⟨here h.ok h.during, (exp_firm h.annular.2).2⟩
      (here hk hu) close
  · exact Data.space.silence.outer (h.ok.and h.during) (hk.and hu) close

lemma Line.rad_lower (h : Line .exterior i t)
    (f : Fleck x ((i.ruling .exterior).pt t)) : Ev (0.1 ≤ rad x) := by
  obtain ⟨z, _, hz⟩ := exists_cv_mem (ball_compact 1) (x := X.tail _) h.clear.tube
  have lo : 0.2 ≤ len z :=
    (hz.post continuous_len.continuousAt).mem_closed isClosed_Ici h.exterior
  exact (f.tail.cv_of hz).post continuous_len.continuousAt
    (le_mem_nhds (lt_of_lt_of_le (by norm_num) lo))

/-! ## Uniform neighborhoods

Here is our test on a radius r. Allow temporal displacement r
from a cleared point, then ambient displacement r from the ruling.
Even through Fleck changes, we have clearance and cannot meet another
ruling. This is saturable (Fleck occurs negatively).
-/

structure Zone (R : Region) (i : ℋ Lens) (y : ℋ (X 4)) : Prop where
  clear : Clear R y
  exterior : R = .exterior → Ev (rad y ∈ Icc 0.1 1)
  alone {k : ℋ Lens} {u : ℋ ℝ} :
    Ev k.Ok → During R k u → Fleck y ((k.ruling R).pt u) → Ev (i = k)

structure Room (R : Region) (i : ℋ Lens) (t r : ℋ ℝ) : Prop where
  line : Line R i t
  zone {x y : ℋ (X 4)} : Ev (dist x ((i.ruling R).pt t) ≤ r) → Fleck y x → Zone R i y

lemma Line.zone (h : Line R i t) (f : Fleck y ((i.ruling R).pt t)) : Zone R i y where
  clear := h.clear.fleck f
  exterior := by
    rintro rfl
    exact (h.rad_lower f).and (h.clear.fleck f).tube
  alone hk hu d := h.unique hk hu (f.symm.trans d)

def Suitable (R : Region) (δ r : ℋ ℝ) :=
  ∀ {i : ℋ Lens} {t : ℋ ℝ}, Ev i.Ok →
    Ev (t ∈ Regular.times R (i.ruling R) δ r) → Room R i t r

lemma neighborhoods (R : Region) (hd : Bad.Room δ) :
    ∃ r, Fourth.Margin r ∧ Cv r 0 ∧ Suitable R δ r := by
  refine Fourth.Margin.saturate (by sati) ?_
  intro r _ hr i t hi ht
  have f := Fleck.zero_iff.mpr hr
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp ht
  obtain ⟨during, hu⟩ := Ev.and_iff.mp hu
  obtain ⟨safe, near⟩ := Ev.and_iff.mp hu
  have line : Line R i u := ⟨hi, during, clear hd safe⟩
  have dt := fleck_of_dist f near
  have new : Line R i t := ⟨hi, line.warm.times _ dt, line.clear.fleck (line_fleck hi dt)⟩
  exact ⟨new, fun d g => new.zone (g.trans (fleck_of_dist f d))⟩

omit [Data] in
lemma Zone.projects (h : Zone R i x) : Ev (R.projects x) := by
  cases R
  · exact .all trivial
  · exact .all trivial
  · exact (h.exterior rfl).mono fun hx =>
      ⟨lt_of_lt_of_le (by norm_num) hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩

/-- Clearance through tape encounter: realize its tick on a nearby nominal ruling. -/
lemma spot {a : ℋ ℝ} (h : Room R i (q 0) r)
    (d : Ev (dist (j.place a q) ((i.ruling R).pt (q 0)) ≤ r))
    (time : Ev (j.place a q 0 = q 0))
    (move : ∀ y : ℋ (X 4), Fleck y q → Fleck (j.place a y) (j.place a q))
    (stage : Clear R (j.place a q) → Stage R j a q) :
    Spot R j a (on i) q := by
  have home := h.zone d (.refl _)
  refine ⟨stage home.clear, home.exterior, fun z g k w hk bw loc => ?_⟩
  let y : ℋ (X 4) := j.place a z
  have f : Fleck y (j.place a q) := move z g
  have here := h.zone d f
  obtain ⟨_, hd, safe⟩ := here.clear
  obtain ⟨s, stamp, near⟩ := Data.deck R _ hd y safe here.projects k w hk bw loc
  have fy : Fleck y ((k.ruling R).pt s) :=
    Fleck.of_not_lo (by dominance only [near, Fleck.zero_iff.mp Tariff.narrow])
  have fx := fy.symm.trans f
  have eq := here.alone hk (stamp.mono fun h => h.1) fy
  have dt : Fleck s (q 0) := (fx.coord 0).trans (.of_eq time)
  exact ⟨eq.mono fun e => ⟨rfl, e.symm⟩, s, dt, stamp.mono fun h => h.2⟩

lemma regular (R : Region) (j : Task) (δ : ℋ ℝ)
    (hj : j = .crossing ∨ j = .sweep) (hδ : Margin δ) :
    (∀ q : ℋ (X 4), Ev (R.safeAt δ q) → Permit R j 0 q) ∧
    ∃ r, Margin r ∧ ∀ (i : ℋ Lens) (l : ℋ Ruling),
      Ev i.Ok → Ev (l = i.ruling R) → RegularPost R j i l δ r := by
  have reg : j.tail = false := by rcases hj with rfl | rfl <;> rfl
  have hd : Bad.Room δ := ⟨hδ.2, hδ.1.2⟩
  refine ⟨fun q safe => (regular_stage reg (clear hd safe)).toPermit, ?_⟩
  obtain ⟨r, hr, _, room⟩ := neighborhoods R hd
  refine ⟨r, ⟨hr.mag, hr.pos⟩, ?_⟩
  intro i l hi hl
  have venue (t : ℋ ℝ) (ht : Ev (t ∈ Regular.times R l δ r)) : Room R i t r := by
    apply room hi
    evt [ht, hl] with ht e
    rwa [← e]
  refine ⟨fun t ht => (venue t ht).line.warm, fun q hq => ?_⟩
  apply spot (venue _ (hq.mono fun h => h.1))
  · evt [hq, hl] with hq e
    rw [regular_place reg, ← e, dist_eq_norm, Ruling.pt]
    have : q - X.cons (q 0) (l.x (q 0)) =
        X.cons (q 0 - q 0) (X.tail q - l.x (q 0)) := by rw [X.cons_sub]; simp
    rw [this, X.norm_cons, sub_self, norm_zero, max_eq_right (norm_nonneg _), ← dist_eq_norm]
    exact hq.2
  · exact .all (by intro; rw [regular_place reg])
  · simpa only [regular_place, reg] using fun _ => id
  · simpa only [regular_place, reg] using regular_stage (q := q) (R := R) reg

/-! ## Narrow -/

variable {a : ℋ ℝ}

lemma narrow_stage (depth' : K.Mag 0 (depth rates a (x 0))) (b : ordinary.Dom (X.tail x) 1)
    (move : ∀ y : ℋ (X 4), Fleck y x → Fleck (Task.narrow.place a y) (Task.narrow.place a x))
    (small : Cv (depth rates a (x 0)) 0) (h : Clear .interior (Task.narrow.place a x)) :
    Stage .interior .narrow a x := by
  refine ⟨⟨?_, fun _ => ⟨rfl, ?_, b⟩, ?_⟩, h.visible⟩
  · change K.g.Dom (depth rates a (x 0))⁻¹ (H.val ^ (100 : ℝ))
    dominance only [depth']
  · change Deep 1 (depth rates a (x 0))
    exact fun n => by simpa
  obtain ⟨r, hr, _, cover⟩ := Fourth.Margin.saturate (P := fun r =>
    ∀ y : ℋ (X 4), Ev (dist y x ≤ r) → Clear .interior (Task.narrow.place a y)) (by sati)
    fun _ _ f _ d => h.fleck (move _ (fleck_of_dist (Fleck.zero_iff.mpr f) d))
  exact ⟨r, hr.mag, hr.pos, fun y dy => halo a (cover y dy)⟩

omit [Data] in
lemma early_depth (pos : 0 < rates.κ) (h : ∀ c : ℝ, Ev (t < a - c)) :
    Cv (depth rates a t) 0 := by
  have bot : Follows (rates.κ * (t - a)) atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    change Ev (rates.κ * (t - a) ≤ b)
    evt [h (-(b/rates.κ))] with h
    rw [mul_comm]
    exact (le_div_iff₀ pos).mp (by price only [h])
  exact Real.tendsto_exp_atBot.comp bot

lemma narrow (i : ℋ Lens) (l : ℋ Ruling) (s e δ : ℋ ℝ)
    (hi : Ev i.Ok) (hl : Ev (l = i.ruling .interior))
    (se : Ev (s ≤ e)) (ht : Ev (Icc s e ⊆ l.times))
    (hδ : Bad.Room δ) (safe : Ev (Bad.tube l s e δ ⊆ Region.interior.safe))
    (past : ∀ c : ℝ, Ev (e < i.t - c)) :
    ∃ r, Margin r ∧ NarrowPost i l s e r := by
  obtain ⟨r, hr, _, venue⟩ := neighborhoods .interior hδ
  have room (t : ℋ ℝ) (h : Ev (t ∈ Narrow.times s e r)) : Room .interior i t r := by
    apply venue hi
    evt [se, ht, hl, safe, h, hr.pos] with se ht hl safe h pos
    obtain ⟨u, hu, near⟩ : ∃ u ∈ Icc s e, dist t u ≤ r := by
      refine ⟨max s (t-r), ⟨le_max_left .., max_le se (by price only [h.2])⟩, ?_⟩
      have upper : max s (t-r) ≤ t+r :=
        max_le (by price only [h.1]) (by price only [pos])
      rw [Real.dist_eq, abs_le]
      exact ⟨by price only [upper], by price only [le_max_right s (t-r)]⟩
    rw [← hl]
    exact ⟨u, ht hu, fun _ dx => safe ⟨u, hu, dx⟩, near⟩
  have time (t : ℋ ℝ) (h : Ev (t ∈ Narrow.times s e r)) :
      TailTime i i.t t ∧ K.Mag 0 (depth rates i.t t) := by
    have g := (room t h).line
    obtain ⟨o, e⟩ := g.open_i
    refine ⟨⟨o, ?_, early_depth Data.good.pos fun c => ?_, e⟩, g.live_i.mag⟩
    · simp only [sub_self]
      dominance only
    · evt [past (c + 1), h, hr.1] with p h b
      price only [p, h.2, b.2]
  refine ⟨r, ⟨hr.mag, hr.pos⟩, time, fun q h b move dist => ?_⟩
  obtain ⟨tail', m⟩ := time _ h
  exact spot (room _ h) (by evt [hl, dist] with e d; rwa [← e]) (.all rfl)
    move (narrow_stage m b move tail'.depth)

/-! ## Sector labels

The first underspill (for sector width): testing at power-small width,
normalize at ρ ≈ 1 to transport label separation across anchors.
-/

variable {b e : ℋ (X 2)} {c : ℋ Mild.Center} {w ζ : ℋ ℝ}

lemma rho_cv {y : X 2} (hb : Cv b y) : Cv (rho rates b) (rho rates y) :=
  hb.post Data.good.weights.rho_reg.continuous.continuousAt

def Angular (b : ℋ (X 2)) : Prop :=
  ∃ y : X 2, Cv b y ∧ 0 < rho rates y

omit [Epoch] [Data] in
lemma same_limit {y : X 2} (he : Cv e y) (h : Cv (b - e) 0) : Cv b y := by
  simpa using h.add he

omit [Data] in
lemma Angular.fleck (he : Angular e) (h : Fleck b e) : Angular b := by
  obtain ⟨_, he, p⟩ := he
  exact ⟨_, same_limit he h.cv, p⟩

lemma Angular.ratio (hb : Angular b) (he : Angular e)
    (move : Ev (e = adil rates (depth rates a t) b)) :
    ordinary.Dom (t - a) 1 := by
  obtain ⟨_, lb, pb⟩ := hb
  obtain ⟨_, le, pe⟩ := he
  have lim := ((rho_cv le).log pe.ne').sub ((rho_cv lb).log pb.ne') |>.div_const rates.κ
  apply Cv.dom (Cv.congr_ev lim _)
  evt [move, (rho_cv lb).ev (lt_mem_nhds pb)] with m p
  rw [m, Data.good.weights.rho_adil (depth_pos _ _ _).le,
    Real.log_mul (depth_ne _ _ _) p.ne', add_sub_cancel_right,
    depth, Real.log_exp, mul_div_cancel_left₀ _ Data.good.pos.ne']

lemma center_bd (hc : Ev c.ok) : ordinary.Dom c.y 1 := by
  refine .pi fun j => ?_
  have : Ev (|c.y j| ≤ 1) := by
    evt [hc] with hc
    simpa only [show rho rates c.y = 1 from hc, Real.one_rpow] using
      Data.good.weights.coord_le c.y j
  dominance only [this]

lemma normalized (hc : Ev c.ok) (hw : Cv w 0) {k : ℝ} (d : Ev (dist b c.y ≤ k * w)) :
    Angular b ∧ Cv (rho rates b) 1 := by
  obtain ⟨y, hy⟩ := (center_bd hc).exists_cv
  have val : rho rates y = 1 := tendsto_nhds_unique (rho_cv hy)
    (cv_const.congr_ev (hc.mono fun h => (show rho rates c.y = 1 from h).symm))
  simp only [dist_eq_norm] at d
  have near : Cv (b - c.y) 0 := Gauge.Dom.cv_zero (by dominance only [d]) hw
  have hb := same_limit hy near
  exact ⟨⟨_, hb, by simp [val]⟩, val ▸ rho_cv hb⟩

omit [Data] in
lemma transport (bd : ordinary.Dom (t - a) 1) (f : Fleck b e) :
    Fleck (adil rates (depth rates a t) b) (adil rates (depth rates a t) e) := by
  have mag : K.Mag 0 (depth rates a t) := (exp_firm bd).2
  refine .pi fun k => ?_
  simp only [adil_apply]
  exact .smul_left (f.coord k) (by dominance only [mag, Ev.all (depth_pos rates a t)])

lemma key (hi : Ev i.Ok) :
    Fleck (uSeedOn tuned i).y (X.tail (rail i).key.1) := by
  have h := ((Data.install .interior).rig i hi).loaded.base.key 0 (by
    apply Ev.all
    intro
    change |(0 : ℝ)| ≤ 16 * shutter
    price only [shutter_pos])
  simpa [Ribbon.Seed.label, Region.path] using h.fst.tail

lemma seed_angular (hi : Ev i.Ok) : Angular (uSeedOn tuned i).y := by
  have s := Data.shop.per hi
  obtain ⟨y, hy⟩ := s.key.1.fst.tail.exists_cv
  refine Angular.fleck ⟨_, hy, Data.good.weights.rho_pos.mpr ?_⟩ (key hi)
  rintro rfl
  exact cv_zero_iff.mp hy s.label.1

def host [Cur] (w : ℝ) (c : Mild.Center) (i : Lens) : Prop :=
  i.Ok ∧ dist (label c.time i) c.y ≤ 3 * w

lemma anchor (hc : Ev c.ok) (hw : Cv w 0) (h : Ev (host w c i)) :
    ordinary.Dom (c.time - i.t) 1 := by
  obtain ⟨hi, d⟩ := Ev.and_iff.mp h
  exact (seed_angular hi).ratio (normalized hc hw d).1 (.all rfl)

lemma cast_near (hc : Ev c.ok) (fw : Fleck w 0) (h : Ev (host w c i)) :
    Fleck (adil rates (depth rates i.t c.time) (Cast.rule i).y) c.y := by
  have less := anchor hc (by simpa using fw.cv) h
  obtain ⟨hi, d⟩ := Ev.and_iff.mp h
  have seed := (key hi).trans (Data.shop.per hi).label.2
  exact (transport less seed.symm).trans (fleck_of_dist
    (Fleck.zero_iff.mpr (by dominance only [Fleck.zero_iff.mp fw])) d)

lemma unique {k : ℋ Lens} (hc : Ev c.ok) (fw : Fleck w 0)
    (hi : Ev (host w c i)) (hk : Ev (host w c k)) : Ev (i = k) := by
  have sep := anchor hc (by simpa using fw.cv) hi
  have back : ordinary.Dom (i.t - c.time) 1 := by
    simpa using sep.neg
  have f := transport back ((cast_near hc fw hi).trans (cast_near hc fw hk).symm)
  have seq (a b c : ℝ) : depth rates b c * depth rates a b = depth rates a c := by
    rw [mul_comm, depth_mul]
  simp only [adil_adil (depth_pos _ _ _).le (depth_pos _ _ _).le,
    seq, depth_self, adil_one] at f
  by_contra e
  apply fleck_dist_iff.mp f
  apply Data.space.deep.y (Ev.and_iff.mp hi).1 (c := .rule k) (Ev.and_iff.mp hk).1
  refine Ev.and_iff.mpr ⟨sober, ?_⟩
  evt [Ev.not_iff.mpr e] with e
  exact fun eq => e (Cast.rule.inj eq).symm

def resolved [Cur] (w : ℝ) :=
  ∀ c : Mild.Center, c.ok → ∀ i k, host w c i → host w c k → i = k

structure Width (w : ℋ ℝ) : Prop where
  margin : Fourth.Margin w
  small : Cv w 0
  resolved : Ev (resolved w)

lemma width : ∃ w, Width w := by
  obtain ⟨w, hw, s, res⟩ := Fourth.Margin.saturate_ev (P := resolved) (by
    intro w _ f
    simp only [resolved, Ev.forall_iff, Ev.imp_iff]
    exact fun _ hc _ _ => unique hc (Fleck.zero_iff.mpr f))
  exact ⟨w, hw, s, res⟩

/-! ## Clearing labels along a sector

The second underspill (for sector depth): test an internal assertion giving
the venue and segregation in a slightly enlarged raw sector. We give this in
terms of the aligned spatial position and a putative depth d. Thus the
places we clear need not have exactly the time used in d (useful for the
negligible halo), except in the segregation test itself.
-/

abbrev D [Cur] := drum 58

section
variable [Cur]

def range (ζ d : ℝ) := 0 < d ∧ 0.5 * Mild.threshold ^ 2 ≤ d ∧ d ≤ 2 * ζ

def lipFloor : ℝ := H.val ^ (-Epoch.big 47_120_000)

def raw (ζ w : ℝ) (c : Mild.Center) (d : ℝ) (v : X 3) (y : X 4) :=
  c.ok ∧ range ζ d ∧ |v 0| ≤ 0.56 * rimWidth ∧ dist (X.tail v) c.y ≤ 11 * w ∧
    D.rel (chartInv y) = dil rates d v

def venue (d : ℝ) (y : X 4) :=
  let z := chartInv y
  y ∈ interior (tube 1) ∧ y ∈ Region.interior.visible ∧
  z ∈ D.wedge ∩ D.punct ∧ D.ρ z ∈ Icc (0.99 * d) (1.01 * d) ∧
  lipFloor ≤ D.ρ z ∧ -0.6 * rimWidth * D.ρ z ≤ D.v z

def placed (i : Lens) (s y : X 4) :=
  i.Ok ∧ s ∈ (album i).box ∧ album.place Region.interior.tapes i s = y

def joint (ζ w : ℝ) :=
  ∀ c d v y, raw ζ w c d v y → venue d y ∧
    (dist (X.tail v) c.y ≤ 2.5 * w → d = c.d (y 0) →
      ∀ i s, placed i s y → host w c i)

end

lemma prices : Ev (
    K.val ^ (-α * p / 10) ≤ lipFloor ∧
    lipFloor ≤ 0.99 * (0.5 * Mild.threshold ^ 2) ∧
    H.val ^ (-Epoch.big 47_140_000) ≤ Mild.threshold ^ 2) := by
  unfold lipFloor Mild.threshold
  have : Ladder := Data.scale
  refine Ev.and_iff.mpr ⟨by dominance only, Ev.and_iff.mpr ⟨?_, by dominance only⟩⟩
  dominance only [show (0 : ℝ) < 0.99 by norm_num, show (0 : ℝ) < 0.5 by norm_num]

omit [Epoch] [Data] in
lemma barrier_num {ρ d width s loss : ℝ} (hd : 0 < d) (hw : 100 ≤ width)
    (lo : 0.99 * d ≤ ρ) (bound : |s| ≤ 0.56 * width) (one : loss ≤ 1) :
    -0.6 * width * ρ ≤ d * s ∧ d * s ≤ ρ * (1e-2 * 58 * width - loss) := by
  obtain ⟨l, r⟩ := abs_le.mp bound
  have rp : 0 ≤ ρ := by price
  constructor
  · calc
      _ ≤ -0.6 * width * (0.99 * d) :=
        mul_le_mul_of_nonpos_left lo (by price)
      _ = d * (-0.594 * width) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by price) hd.le
  · calc
      d * s ≤ d * (0.5643 * width) := mul_le_mul_of_nonneg_left (by price) hd.le
      _ = (0.99 * d) * (0.57 * width) := by ring
      _ ≤ _ := mul_le_mul lo (by price) (by price) rp

variable {v : ℋ (X 3)}

lemma collapse (fd : Fleck d 0) (pos : Ev (0 < d))
    (bound : Ev (|v 0| ≤ 0.56 * rimWidth)) (ang : Angular (X.tail v)) :
    Fleck (dil rates d v) 0 := by
  obtain ⟨_, h, _⟩ := ang
  refine .pi fun k => Fleck.zero_iff.mpr ?_
  have bv : K.Bd 0 (v k) := by
    refine Fin.cases ?_ (fun i => ?_) k
    · dominance! only [bound, Data.rim.widthMag]
    · change K.Bd 0 (X.tail v i)
      dominance only [h.dom.coord i]
  simp only [dil_apply]
  dominance only [Fleck.zero_iff.mp fd, pos, bv, (Data.good.weights.wt_mem k).1]

lemma access (hz : Fleck ζ 0) (hw : Width w)
    (h : Ev (raw ζ w c d v y)) :
    Fleck (D.rel (chartInv y)) 0 ∧ Ev (venue d y) := by
  simp only [raw, range, Ev.and_iff] at h
  obtain ⟨hc, ⟨pos, floor', top⟩, bound, near, rel⟩ := h
  obtain ⟨ang, lim⟩ := normalized hc hw.small near
  have fd : Fleck d 0 := Fleck.zero_iff.mpr
    (by dominance only [Fleck.zero_iff.mp hz, pos, top])
  have f := (Fleck.of_eq rel).trans (collapse fd pos bound ang)
  refine ⟨f, ?_⟩
  have tiny : Ev (‖D.rel (chartInv y)‖ ≤ 0.25 ∧ ‖D.rel (chartInv y)‖ ≤ 20 * rimTail) := by
    rw [Ev.and_iff]
    constructor
    · dominance only [Fleck.zero_iff.mp f, show (0 : ℝ) < 0.25 by norm_num]
    · dominance only [Fleck.zero_iff.mp f, Data.rim.tailMag, Data.rim.tailPos]
  have mid : Ev (rho rates (X.tail v) ∈ Icc 0.99 1.01) :=
    lim.ev (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨_, g⟩ := Data.rim.geom
  have weights := Data.good.weights
  evt [pos, floor', bound, rel, mid, g, tiny, prices,
    Data.rim.widthLarge 100] with pos floor' bound rel mid g tiny prices width
  -- At this depth the raw rho label is within one percent; hence
  -- positive, and we clear both floors in the venue test.
  let z := chartInv y
  have eq : D.ρ z = d * rho rates (X.tail v) := by
    change rho rates (X.tail (D.rel (chartInv y))) = _
    rw [rel, tail_dil, weights.rho_adil pos.le]
  have lo : 0.99 * d ≤ D.ρ z := by rw [eq, mul_comm, mul_le_mul_iff_right₀ pos]; exact mid.1
  have hi : D.ρ z ≤ 1.01 * d := by
    rw [eq, mul_comm _ d]
    exact mul_le_mul_of_nonneg_left mid.2 pos.le
  have rp : 0 < D.ρ z := lt_of_lt_of_le (by positivity) lo
  have paid : lipFloor ≤ D.ρ z := prices.2.1.trans (le_trans
    (mul_le_mul_of_nonneg_left floor' (by norm_num)) lo)
  -- Both plays have the same barrier condition. Get a two-sided
  -- estimate using the longitudinal slack.
  have v0 : D.v (chartInv y) = d * v 0 := by rw [Drum.v, rel, dil_first]
  have lv : (58 : ℝ) ∈ levels := by level
  have s : D.Sound := (g.play g.station_near _ lv).sturdy.toSound
  have away : D.ρ z ≤ ‖D.rel z‖ := s.ρ_le_rel tiny.1
  have one : D.ρ z ≤ 1 := away.trans (tiny.1.trans (by norm_num))
  have ends := barrier_num pos width lo bound
    (Real.rpow_le_one rp.le one weights.barrierExp_pos.le)
  rw [← v0] at ends
  have punct : z ∈ D.punct := sub_ne_zero.mp (norm_pos_iff.mp (rp.trans_le away))
  -- Full domains: within the common cove.
  have sp : (play chart 58).Sound := (g.play g.near _ lv).sturdy.toSound
  have cove := s.mem_cove tiny.1 tiny.2
  have pf := interior_subset (sp.cove_full cove)
  refine ⟨?_, ⟨?_, (prices.1.trans paid).trans away⟩,
    ⟨⟨interior_subset (s.cove_full cove), fun _ => ends.2⟩, punct⟩, ⟨lo, hi⟩, paid, ends.1⟩
  · rw [tube_interior]
    have small := (g.work _ lv).small (((g.level _ lv).full y).mpr pf)
    change rad y < 1
    exact lt_of_le_of_lt (tube_mem.mp small) (by norm_num)
  · exact g.mono lv (by level) (by norm_num)
      (((g.level _ lv).wedge_mem y).mpr ⟨pf, fun _ => ends.2⟩)

def sight [Cur] (i : Lens) (y : X 4) : X 2 :=
  X.tail (X.tail (uncom focus rates i.t (chartInv y)))

variable {s : ℋ (X 4)}

lemma footprint (h : Ev (placed i s y)) :
    Fleck (y 0) (s 3 + i.t) ∧
    (Fleck (D.rel (chartInv y)) 0 → Fleck (sight i y) (uSeedOn tuned i).y) := by
  simp only [placed, Ev.and_iff] at h
  obtain ⟨hi, box, eq⟩ := h
  have rig := (Data.install .interior).rig i hi
  have inner := Data.shop.inner hi (rig.inner rfl) rig.loaded
  let x : ℋ (X 4) := album.place Region.interior.tapes i s
  have box : On (rail i) s := by
    evt [box] with box
    have hz : 0 ≤ R0 := Real.rpow_nonneg H.pos.le _
    exact ⟨box.1, box.2.1, box.2.2.trans (sub_le_self _ (Real.rpow_nonneg hz _))⟩
  obtain ⟨_, fit, _, time⟩ := inner.placed box
  refine ⟨((Fleck.of_eq eq).symm.coord 0).trans time, fun f => ?_⟩
  have ice : Frost (rail i) (s 3) := by
    have fx : Fleck (D.rel (chartInv x)) 0 := (Fleck.of_eq
      (eq.mono fun e => congrArg (D.rel ∘ chartInv) e)).trans f
    by_contra cold
    exact Fleck.zero_iff.mp fx (fit.warm cold)
  apply Fleck.trans (y := sight i x)
  · exact .of_eq (eq.mono fun e => congrArg (sight i) e.symm)
  · exact ((inner.footprint box).ice ice).tail.tail.trans (key hi).symm

lemma joint_small (hw : Width w) (hz : Fleck ζ 0) : Ev (joint ζ w) := by
  simp only [joint, Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
  intro c d v y h
  obtain ⟨f, venue⟩ := access hz hw h
  refine ⟨venue, ?_⟩
  intro near depth' i s plate
  have fs := (footprint plate).2 f
  have hi := (Ev.and_iff.mp plate).1
  simp only [raw, Ev.and_iff] at h
  obtain ⟨hc, _, _, _, rel⟩ := h
  have move : Ev (X.tail v = adil rates (depth rates i.t c.time) (sight i y)) := by
    evt [rel, depth'] with rel d
    rw [sight, tail_uncom]
    change X.tail v = adil _ _ (X.tail (dil _ (depth rates i.t (y 0))⁻¹ (D.rel (chartInv y))))
    rw [← tail_dil, dil_dil (depth_pos _ _ _).le (inv_pos.mpr (depth_pos _ _ _)).le,
      depth_inv, mul_comm, depth_mul, rel, d, Mild.Center.d, ← depth_inv rates c.time,
      dil_inv_dil (depth_pos _ _ _)]
  have dt := ((seed_angular hi).fleck fs).ratio (normalized hc hw.small near).1 move
  have label' : Fleck (label c.time i) (X.tail v) :=
    ((Fleck.of_eq move).trans (transport dt fs)).symm
  evt [hi, fleck_limit label' (half hw.margin), near] with hi close near
  exact ⟨hi, (dist_triangle _ (X.tail v) _).trans (by price only [close, near])⟩

/-! ## Using the opened sectors -/

structure Opened (ζ w : ℋ ℝ) (c : ℋ Mild.Center) : Prop where
  ok : Ev c.ok
  width : Width w
  climate : Sector.Climate ζ w
  clears : Ev (joint ζ w)

abbrev Slab (c : ℋ Mild.Center) (ζ t : ℋ ℝ) := Ev (t ∈ Sector.times ζ c)

omit [Data] in
lemma dpos (c : ℋ Mild.Center) (t : ℋ ℝ) : Ev (0 < c.d t) := .all (depth_pos _ _ _)

omit [Data] in
lemma ddeep (g : Opened ζ w c) (h : Slab c ζ t) : Deep rimWidth (c.d t) := by
  have le := (Ev.and_iff.mp h).2
  exact fun n => Gauge.Dom.cv_zero (by dominance only [le, dpos c t]) (g.climate.rim n)

lemma pay (h : Slab c ζ t) :
    K.g.Dom (c.d t)⁻¹ (H.val ^ Epoch.big 47_140_000) := by
  dominance only [(Ev.and_iff.mp h).1,
    (Ev.and_iff.mp (Ev.and_iff.mp prices).2).2, dpos c t]

lemma past (hi : Ev i.Ok) (h : Cv (depth rates i.t t) 0) (f : Fleck u t) :
    Ev (u ≤ (album i).hi + i.t) := by
  evt [(Data.shop.per hi).terminal, h.ev (gt_mem_nhds (Real.exp_pos (-rates.κ))),
    f.ev one_pos] with pos d near
  have dt := Real.exp_lt_exp.mp d
  have : t - i.t < -1 := (mul_lt_mul_iff_right₀ Data.good.pos).mp (by simpa)
  price only [pos.2, this, (abs_lt.mp near).2]

lemma time (g : Opened ζ w c) (h : Slab c ζ t) (hit : Ev (host w c i)) :
    TailTime i c.time t := by
  have hi := (Ev.and_iff.mp hit).1
  have bound := anchor g.ok g.width.small hit
  have firm : ordinary.Dom (depth rates i.t c.time) 1 ∧ K.Mag 0 (depth rates i.t c.time) :=
    exp_firm bound
  have eq : Ev (depth rates i.t c.time * c.d t = depth rates i.t t) :=
    .all (depth_mul _ _ _ _)
  have cv : Cv (c.d t) 0 := by simpa using ddeep g h 0
  have cv' := Gauge.Dom.cv_zero (x := depth rates i.t t)
    (by dominance only [eq, firm.1]) cv
  obtain ⟨o, e⟩ := early hi (by dominance only [eq, firm.2, pay h, dpos c t])
    (fun _ => past hi cv')
  exact ⟨o, bound, cv', e⟩

omit [Data] in
lemma extend (h : Slab c ζ t) (cv : Cv (u - t) 0) : Ev (range ζ (c.d u)) := by
  have lim : Cv (depth rates t u) 1 := by
    simpa [depth] using (cv.const_mul rates.κ).rexp
  evt [h, dpos c t, dpos c u,
    lim.ev (Icc_mem_nhds (show (0.5 : ℝ) < 1 by norm_num) one_lt_two)] with h p p' b
  have eq : c.d u = depth rates t u * c.d t := by rw [mul_comm]; exact (depth_mul ..).symm
  refine ⟨p', ?_, ?_⟩
  · rw [eq]
    exact mul_le_mul b.1 h.1 (sq_nonneg _) (depth_pos ..).le
  · rw [eq]
    exact mul_le_mul b.2 h.2 p.le (by norm_num)

lemma back {z : ℋ (X 4)} (hy : K.Negl (y - chartNiceOn tuned z)) :
    K.Negl (chartInv y - z) := by
  obtain ⟨C, g⟩ := Data.rim.geom
  have nice : K.Negl (chartNiceOn tuned z - chart z) :=
    ((Data.book _ (.all tuned_norm)).smooth.chart z).bound [] (by simp)
  have raw : K.Negl (y - chart z) := by simpa using hy.add nice
  have : Ev (‖chartInv y - z‖ ≤ C * ‖y - chart z‖) := by
    evt [g] with g
    have lip : dist (chartInv y) (chartInv (chart z)) ≤ C * dist y (chart z) :=
      (g.fits g.near).inv_lip y (chart z)
    rwa [g.left, dist_eq_norm, dist_eq_norm] at lip
  dominance only [this, raw]

lemma locate (tail : j.tail) (h : Ev (range ζ (c.d (x 0))))
    (hy : K.Negl (y - j.place c.time x)) :
    ∃ v : ℋ (X 3), Ev (D.rel (chartInv y) = dil rates (c.d (x 0)) v) ∧
      Fleck v (X.tail x) := by
  let d : ℋ ℝ := c.d (x 0)
  let err : ℋ (X 4) := chartInv y - com focus rates c.time x
  have small : K.Negl err := back (by simpa only [Task.place, ite_eq_left tail, Function.comp_apply] using hy)
  change Ev (range ζ d) at h
  simp only [range, Ev.and_iff] at h
  obtain ⟨pos, lo, _⟩ := h
  have modt : K.Modt d⁻¹ := by
    unfold Mild.threshold at lo
    dominance only [lo, pos, show (0 : ℝ) < 0.5 by norm_num]
  refine ⟨X.tail x + dil rates d⁻¹ (X.tail err), ?_, ?_⟩
  · evt [pos] with pos
    change X.tail (chartInv y) - focus = dil rates d _
    rw [dil_add, dil_dil_inv pos]
    unfold err
    rw [X.tail_sub, tail_com]
    change _ = _ + (_ - (focus + dil rates d _))
    abel
  · have f : Fleck (dil rates d⁻¹ (X.tail err)) 0 := by
      refine .pi fun k => Fleck.zero_iff.mpr ?_
      have bd : Ev (‖X.tail err k‖ ≤ ‖err‖) := .all (norm_le_pi_norm err k.succ)
      simp only [dil_apply]
      dominance only [bd, small, modt, pos, (Data.good.weights.wt_mem k).1]
    simpa using (Fleck.refl (X.tail x)).add f

omit [Epoch] [Data] in
lemma tail_dist {n : ℕ} (x y : X (n+1)) : dist (X.tail x) (X.tail y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← X.tail_sub]
  exact X.norm_tail_le _

omit [Epoch] [Data] in
lemma angles {q : X 4} {v : X 3} {b : X 2} {r t u : ℝ}
    (hv : dist v (X.tail q) ≤ r) (hq : dist (X.tail (X.tail q)) b ≤ t) (h : r + t ≤ u) :
    dist (X.tail v) b ≤ u :=
  (dist_triangle _ _ _).trans ((add_le_add ((tail_dist _ _).trans hv) hq).trans h)

omit [Epoch] [Data] in
lemma quarter (hw : Fourth.Margin w) : Fourth.Margin (0.25 * w) :=
  hw.mul (by norm_num) (by norm_num)

abbrev broad (ζ w : ℋ ℝ) (c : ℋ Mild.Center) (q : ℋ (X 4)) :=
  Ev (q ∈ Sector.space ζ (5 * w) c)

lemma visit (g : Opened ζ w c) (tail : j.tail)
    (h : broad ζ w c q) (near : Ev (dist x q ≤ 0.25 * w))
    (hy : K.Negl (y - j.place c.time x)) :
    Ev (venue (c.d (x 0)) y ∧
      (q ∈ Sector.space ζ w c → y 0 = x 0 →
        ∀ i s, placed i s y → host w c i)) := by
  have cv : Cv (x 0 - q 0) 0 := by
    simp only [dist_eq_norm] at near
    have bd : Ev (‖x 0 - q 0‖ ≤ ‖x - q‖) := .all (norm_le_pi_norm (x-q) 0)
    exact Gauge.Dom.cv_zero (by dominance only [bd, near]) g.width.small
  have r := extend (Ev.and_iff.mp h).1 cv
  obtain ⟨v, rel, f⟩ := locate tail r hy
  have margin := g.width.margin
  evt [h, near, g.ok, r, rel, fleck_limit f (quarter margin), margin.1,
    Data.rim.widthLarge 100, g.clears] with h near ok r rel close mw width clear
  have d : dist v (X.tail q) ≤ 0.5 * w :=
    (dist_triangle _ _ _).trans
      ((add_le_add close ((tail_dist _ _).trans near)).trans (by price only))
  have bound : |v 0| ≤ 0.56 * rimWidth := by
    rw [dist_eq_norm] at d
    have d0 : |v 0 - q 1| ≤ 0.5 * w := (norm_le_pi_norm (v - X.tail q) 0).trans d
    calc
      |v 0| ≤ |v 0 - q 1| + |q 1| := by simpa using abs_add_le (v 0 - q 1) (q 1)
      _ ≤ _ := (add_le_add d0 h.2.1).trans (by price only [mw.2, width])
  obtain ⟨venue, tape⟩ := clear c (c.d (x 0)) v y
    ⟨ok, r, bound, angles d h.2.2 (by price only [mw.1]), rel⟩
  exact ⟨venue, fun inner eq =>
    tape (angles d inner.2.2 (by price only)) (by rw [eq])⟩

lemma sees (pos : Ev (0 < d)) (h : Ev (venue d y)) :
    let z : ℋ (X 4) := chartInv y
    Ring z ∧
      (Profile.bulk z ∨ (Profile.front z ∧ K.g.Dom (D.ρ z) d ∧ K.g.Dom d (D.ρ z))) := by
  intro z
  simp only [venue, mem_Icc, Ev.and_iff] at h
  obtain ⟨_, _, ring', ⟨lo, hi⟩, low, above⟩ := h
  refine ⟨ring', ?_⟩
  have wedge' := (Ev.and_iff.mp ring').1
  by_cases big : K.Lo 0 ‖D.rel z‖
  · exact .inl ⟨wedge', big⟩
  refine .inr ⟨⟨big, Ev.and_iff.mpr ⟨wedge', Ev.and_iff.mpr ⟨low, above⟩⟩⟩, ?_, ?_⟩
  · have rp : Ev (0 ≤ D.ρ z) := .all (Data.good.weights.rho_nonneg _)
    dominance! only [rp, hi]
  · dominance! only [lo, pos, show (0 : ℝ) < 0.99 by norm_num]

lemma size (g : Opened ζ w c) (h : broad ζ w c q) :
    ordinary.Dom (X.tail q) rimWidth := by
  obtain ⟨long, trans⟩ := Ev.and_iff.mp (Ev.and_iff.mp h).2
  have b : ordinary.Dom (X.tail q 0) rimWidth := by
    change ordinary.Dom (q 1) rimWidth
    dominance! only [long]
  simp only [dist_eq_norm] at trans
  have e : ordinary.Dom (X.tail (X.tail q) - c.y) 1 := by
    dominance only [trans, g.width.small.dom]
  have s : ordinary.Dom (X.tail (X.tail q)) 1 := by simpa using e.add (center_bd g.ok)
  have s' : ordinary.Dom (X.tail (X.tail q)) rimWidth := by
    dominance only [s, Data.rim.widthPos]
  simpa using b.cons s'

lemma stage (g : Opened ζ w c) (tail : j.tail) (mild : j.mild) (h : broad ζ w c q) :
    Stage .interior j c.time q := by
  have ht := (Ev.and_iff.mp h).1
  have r := quarter g.width.margin
  refine ⟨⟨?_, fun _ => ⟨rfl, ?_, ?_⟩, ⟨_, r.mag, r.pos, ?_⟩⟩, ?_⟩
  · simp only [Task.d, Task.heavy, ite_eq_left tail, ite_eq_left mild]
    exact pay ht
  · simp only [Task.d, Task.N, ite_eq_left tail, ite_eq_left mild]
    exact ddeep g ht
  · simp only [Task.N, ite_eq_left mild]
    exact size g h
  · intro x near y hy
    have a := (Ev.and_iff.mp (visit g tail h near hy)).1
    obtain ⟨ring', regime⟩ := sees (dpos _ _) a
    simp only [Task.d, ite_eq_left tail]
    exact ⟨(Ev.and_iff.mp a).1, fun _ => ⟨ring'.inside, regime⟩⟩
  · have a := visit g tail h (x := q) (r.pos.mono fun e => by simpa using e.le)
      (y := j.place c.time q) (by simp only [sub_self]; dominance only)
    exact a.mono fun e => e.1.2.1

open Classical in
def tag [Cur] (w : ℝ) (c : Mild.Center) : Tag :=
  if h : ∃ i, host w c i then on h.choose else ⟨false, default⟩

lemma post (g : Opened ζ w c) (tail : j.tail) (mild : j.mild) :
    SectorPost j ζ w c (tag w c) := by
  refine ⟨?_, fun _ => stage g tail mild, ?_⟩
  · intro q hq
    have h : broad ζ w c q := by
      evt [hq, g.width.margin.pos] with h p
      exact ⟨h.1, h.2.1, h.2.2.trans (by price only [p])⟩
    refine ⟨stage g tail mild h, by simp, ?_⟩
    intro x f k s hk hs loc
    have plate : Ev (placed k s (j.place c.time x)) :=
      Ev.and_iff.mpr ⟨hk, Ev.and_iff.mpr ⟨hs, loc⟩⟩
    have a := visit g tail h (fleck_limit f (quarter g.width.margin))
      (y := j.place c.time x) (by simp only [sub_self]; dominance only)
    have ti : Ev (j.place c.time x 0 = x 0) :=
      .all (by intro; rw [Task.place, ite_eq_left tail]; rfl)
    have hit : Ev (host w c k) := by
      evt [hq, a, ti, plate] with h a ti plate
      exact a.2 h ti _ _ plate
    have chooses : Ev ((tag w c).active = true ∧ k = (tag w c).lens) := by
      evt [hit, g.width.resolved, g.ok] with hit res ok
      have pick := Exists.intro k hit
      rw [tag, dite_eq_left pick]
      exact ⟨rfl, res c ok k _ hit pick.choose_spec⟩
    have stamp := (time g (Ev.and_iff.mp hq).1 hit).stamp
    have tick := (footprint plate).1.symm.trans ((Fleck.of_eq ti).trans (f.coord 0))
    exact ⟨chooses, _, tick, by simpa only [add_sub_cancel_right] using stamp _ tick⟩
  · intro active
    have hi : Ev (host w c (tag w c).lens) := by
      evt [active] with act
      by_cases h : ∃ i, host w c i
      · rw [tag, dite_eq_left h]
        exact h.choose_spec
      · rw [tag, dite_eq_right h] at act
        contradiction
    exact ⟨hi, anchor g.ok g.width.small hi, fun _ ht => time g ht hi⟩

lemma sector : ∃ ζ w, Sector.Climate ζ w ∧
    ∀ j : Task, (j = .short ∨ j = .wide) →
      ∃ tag : ℋ (Mild.Center → Tag),
        ∀ c : ℋ Mild.Center, Ev c.ok → SectorPost j ζ w c (tag c) := by
  obtain ⟨w, hw⟩ := width
  obtain ⟨ζ, hz, _, dw, dr, openings⟩ := Fourth.Margin.saturate
    (P := fun ζ => Deep w⁻¹ ζ ∧ Deep rimWidth ζ ∧ Ev (joint ζ w))
    (by simp only [Deep, cv_zero_iff]; sati) (by
      intro ζ _ f
      refine ⟨fun n => cv_zero_iff.mpr ?_, fun n => cv_zero_iff.mpr ?_,
        joint_small hw (Fleck.zero_iff.mpr f)⟩
      all_goals dominance only [f, hw.margin.mag, Data.rim.widthMag])
  have cl : Sector.Climate ζ w :=
    ⟨⟨hz.mag, hz.pos⟩, ⟨hw.margin.mag, hw.margin.pos⟩, hw.small, dw, dr⟩
  refine ⟨ζ, w, cl, fun j h => ⟨tag w, fun _ ok => post ⟨ok, hw, cl, openings⟩ ?_ ?_⟩⟩ <;>
    rcases h with rfl | rfl <;> rfl

end
end Make

-- end internal

public theorem posts : Usually Posts := /-impl-/
  Usually.mono Make.Data.usually fun _ => ⟨Make.regular, Make.narrow, Make.sector⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clearance

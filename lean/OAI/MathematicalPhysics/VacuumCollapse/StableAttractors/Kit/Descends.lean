module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Limit
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Linework -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCompareAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit

-- internal

/-!
# Certifying the nominal installation: limiting launches

Second implementation file for certifying the nominal installation;
here we use limits, especially for lenses (producing `Kit.descent`);
see also `AtlasAPI` (completing the atlas).

Through-limit jets are compared using a transition at a fixed
strict-overlap time before inner flight ends; unlike inner end time
it needn't move when the launch moves.
Every lens launch after recentering limits to a launch of the same kind.
Aimed and rank certificates apply at such limits, up to the limit of
the actual stop times.

Useful also:

* `Ep.station_wideZoom` for label
  convergence including through the infinite past.
* `ThroughLimit.jet` for convergence of through-ray derivatives.
* `Leg.Converges` for convergence on fans.

Points in the proof below:

* After echo recentering we can pass radius and (away from
  the pole) horizon gaps to limits. Tests against *nonnegative*
  thresholds work even at the pole.
* `lens_at`: the cable supplies a short limiting leg, giving a
  ruling with the full aiming certificate past the limiting
  stop. Indeed, at the aimed time of the limit we have crossed
  strictly, so by through convergence even actual stop times
  are bounded by this test time. Then finite convergence passes
  the exact stop gap (which separates from the aimed gap).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false

-- begin internal

section
open scoped Accelerate
open Filter Topology Set

section
namespace Linework
open Ep Ray Passage Shop
open Cyl hiding radial

section
variable [Epoch] [Supply]

/-! ## Through-limit comparisons -/

lemma far : (3 : ℕ∞) ≤ Station.farLevel cfg := by
  have h : cfg.Ready := by infer_instance
  norm_cast
  unfold Station.farLevel
  cases h
  omega

section
omit [Supply] [Epoch]

lemma cons_cv {n} {t : ℋ ℝ} {a : ℝ} {x : ℋ (X n)} {b : X n}
    (ht : Cv t a) (hx : Cv x b) : Cv (X.cons t x) (X.cons a b) :=
  Cv.post (ht.prodMk_nhds hx) (X.contDiff_cons (n := 0)).continuous.continuousAt

lemma tail_cv {n} {x : ℋ (X (n+1))} {a} (hx : Cv x a) : Cv (X.tail x) (X.tail a) :=
  hx.post (X.contDiff_tail (n := 0)).continuous.continuousAt

lemma coord_cv {n} {x : ℋ (X n)} {a} (hx : Cv x a) (i : Fin n) : Cv (x i) (a i) :=
  hx.post (continuous_apply i).continuousAt
end

section
variable {x : ℋ (X 4)} {y : X 4} (s : Side)

lemma metJet (h : Cv x y) :
    CvJet 3 (station.wide s) x (flatStation.wide s) y :=
  (StationBounds.wide_cv _ _ _ h).lower far

lemma horJet (h : Cv x y) (ne : 0 < rad y) :
    CvJet 2 (station.H s) x (flatStation.H s) y := by
  have t : Cv (x 0 - 0) (y 0) := by simpa using coord_cv h 0
  have g := Supply.limit.hor Supply.fixed Supply.good s t (tail_cv h) (rad_pos.mp ne)
  simp only [X.cons_tail] at g
  exact g.lower (by have := many; norm_cast; omega)

variable {i : ℋ ℤ}

omit [Supply] in
lemma recenter {k : ℕ∞} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {g : X 4 → E}
    (jet : CvJet k f (x - X.cons (echoTime s i) 0) g y)
    (per : Ev (Periodic f (mark i))) : CvJet k f x g y := by
  apply (CvJet.translate_iff (Ev.all (sub_add_cancel _ (X.cons (echoTime s i) 0)))).mp
  refine jet.congr ?_ .rfl
  evt [per]
  cases s
  · exact .of_forall per
  · exact .of_forall per.neg

lemma recMet (h : Cv (x - X.cons (echoTime s i) 0) y) :
    CvJet 3 (station.wide s) x (flatStation.wide s) y :=
  recenter s (metJet s h) (solid.mono fun g => g.per s _)

lemma recHor (h : Cv (x - X.cons (echoTime s i) 0) y) (ne : 0 < rad y) :
    CvJet 2 (station.H s) x (flatStation.H s) y :=
  recenter s (horJet s h ne) (solid.mono fun g => g.hper s _)
end

lemma recenters (s : Side) (i : ℋ ℤ) :
    RayCmp (station.wide s) (echoTime s i) (flatStation.wide s) := by
  refine MetCmp.ray (s := s) ?_
    (solid.mono fun g => (g.good.of_le (by decide)).side _)
    ((fixed.good.of_le (by decide)).side _)
  intro t t₀ x x₀ ht hx _
  exact (recMet s (i := i) (by simpa only [← X.cons_sub, sub_zero] using cons_cv ht hx)).lower
    (by decide)

end

variable [Epoch]

/-! The through ray factors locally as inner march then switch
at a fixed inner time in the strict-overlap interval (`Bridge`),
then an outer march from that crossing time to the desired time.
Each step preserves convergence of jets by composition. -/

abbrev Triple := ℝ × ℝ × Phase 3
def march (g : Pair) (s : Side) (p : Triple) := through g s p.1 p.2.1 p.2.2
def mid (g : Pair) (r : ℝ) (p : Triple) := through g .inner p.1 r p.2.2

def turn (g : Pair) (r : ℝ) (p : Triple) : Triple :=
  let w := mid g r p
  (cross .inner (event r w) 0, p.2.1, jump .inner (g .inner (event r w)) w)

def pass (G : GField) (p : Triple) := flow G 0 p.1 p.2.1 p.2.2

structure Bridge (g : Pair) (p : Triple) (r : ℝ) : Prop where
  exits : Exits g p.1 p.2.2
  lt : rimTime g 0.5 p.1 p.2.2 < r
  gt : r < endTime g p.1 p.2.2

namespace Bridge
omit [Epoch]
variable {g : Pair} {p : Triple} {r : ℝ}

lemma exists_bridge (he : Exits g p.1 p.2.2) (hg : Cyl.Good 3 g) :
    ∃ r, Bridge g p r := by
  have h : (0.5 : ℝ) ∈ Icc 0.5 1 := ⟨le_rfl, by norm_num⟩
  have t := (he.rimTime_mem hg h).2
  obtain ⟨r, a, b⟩ := exists_between (lt_of_le_of_ne t fun e => by
    have w := (he.len_eq_iff hg h le_rfl).mpr e.symm
    exact (by norm_num : (1 : ℝ) ≠ 0.5) (he.rim.symm.trans w))
  exact ⟨_, he, a, b⟩

lemma nhds (b : Bridge g p r) (hg : Cyl.Good 3 g) :
    ∀ᶠ q in 𝓝 p, Bridge g q r := by
  have t := continuousAt_fst (p := p) |>.prodMk continuousAt_snd.snd
  have l := (b.exits.reg_rim hg (R := 0.5) (by constructor <;> norm_num)).continuousAt
  have u := (b.exits.reg_rim hg (R := 1) (by constructor <;> norm_num)).continuousAt
  filter_upwards [t.eventually (b.exits.eventually hg),
    (l.tendsto.comp t).eventually (gt_mem_nhds b.lt),
    (u.tendsto.comp t).eventually (lt_mem_nhds b.gt)] with q e a c
  exact ⟨e, a, c⟩

lemma over (b : Bridge g p r) (hg : Cyl.Good 3 g) :
    event r (mid g r p) ∈ over := by
  have lo := b.exits.len_lt_iff hg ⟨le_rfl, by norm_num⟩ b.gt.le
  have hi := b.exits.len_lt_iff hg ⟨by norm_num, le_rfl⟩ b.gt.le
  exact over_mem.mpr ⟨le_of_not_gt (lo.not.mpr b.lt.asymm), (hi.mpr b.gt).le⟩

lemma switch (b : Bridge g p r) (hg : Cyl.Good 3 g) :
    (turn g r p).2.2 = through g .outer p.1 (turn g r p).1 p.2.2 := by
  have e := (b.exits.cross_through hg (s := .inner) b.gt.le (b.over hg)).2
  rw [jump_eq] at e
  exact e.symm

end Bridge

lemma Solid.switch [cfg.Ready] {S : Station cfg} (h : Solid S) {p r}
    (b : Bridge S.wide p r) :
    march S.wide .outer =ᶠ[𝓝 p] pass (S.wide .outer) ∘ (turn S.wide r) := by
  filter_upwards [b.nhds h.good] with q d
  rw [Function.comp_apply, pass, d.switch h.good]
  exact ((h.track d.exits .outer).eq _ _).symm

section
variable [Supply] {u : ℋ ℝ} {a : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

lemma exitLim {i : ℋ ℤ} (hu : Cv (u - mark i) a) (hz : Cv z z₀)
    (he : Exits flatStation.wide a z₀) :
    Ev (Exits station.wide u z) ∧
    (∀ R ∈ Icc 0.5 1, Cv (rimTime station.wide R u z - mark i)
      (rimTime flatStation.wide R a z₀)) ∧
    Cv (birth station.wide u z + mark i) (birth flatStation.wide a z₀) :=
  have hg : Ev (Cyl.Good 3 station.wide) := solid.mono fun h => h.good
  have r := recenters .inner i
  ⟨he.ev hg fixed.good hu hz r,
   fun _ => he.cv_rim hg fixed.good hu hz r,
   he.cv_birth hg fixed.good hu hz r⟩

variable {p : ℋ Triple} {q : Triple} {r : ℝ}

lemma bridgeLim (b : Bridge flatStation.wide q r) (h : Cv p q) :
    Ev (Bridge station.wide p r) := by
  obtain ⟨e, g, _⟩ := exitLim (i := 0) (u := p.1)
    (by simpa [mark_zero] using h.fst_nhds) h.snd_nhds.snd_nhds b.exits
  simp only [mark_zero, sub_zero] at g
  evt [e, (g 0.5 ⟨le_rfl, by norm_num⟩).ev (gt_mem_nhds b.lt),
    (g 1 ⟨by norm_num, le_rfl⟩).ev (lt_mem_nhds b.gt)] with x y z
  exact ⟨x, y, z⟩

lemma pass_lim (s : Side) (h : Cv p q) (ne : q.2.2.2 ≠ 0) :
    CvJet 2 (pass (station.wide s)) p (pass (flatStation.wide s)) q := by
  obtain ⟨_, g⟩ := fixed.reg s
  refine (flowCv_near (g.flows _ _ ne) h.fst_nhds h.snd_nhds.fst_nhds
    h.snd_nhds.snd_nhds (fun _ _ => .of_forall fun _ _ h => ?_)).flow
  refine ⟨?_, metJet s h, .fixed contDiffAt_const h⟩
  evt [solid] with d
  obtain ⟨_, f⟩ := d.reg s
  exact ⟨(f _).1, contDiffAt_const⟩

-- Writing compositions inner-map-first to help unification.

lemma turn_lim (b : Bridge flatStation.wide q r) (h : Cv p q) :
    CvJet 2 (turn station.wide r) p (turn flatStation.wide r) q := by
  have e := CvJet.id (k := 2) h
  have first := e.fst.prodMk ((CvJet.fixed (f₀ := fun _ => r)
    contDiffAt_const h).prodMk e.snd.snd)
  have raw := Function.swap CvJet.comp first (pass_lim .inner first.val (fixed.ne b.exits))
  have m : CvJet 2 (mid station.wide r) p (mid flatStation.wide r) q := raw
  have x := m.smooth (g₀ := event r) (show ContDiffAt .. from
    (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_fst)).contDiffAt)
  have hx := (over_rad (b.over fixed.good)).1
  have t := x.smooth (cross_cAt (s := .inner) hx)
  have g := Function.swap CvJet.comp x ((metJet .inner x.val).lower (by decide : (2 : ℕ∞) ≤ 3))
  obtain ⟨_, f⟩ := fixed.reg .inner
  have j := (g.prodMk m).smooth ((jump_reg .inner
    (f _).1.eventually_temporal.self_of_nhds (b.over fixed.good)
    ((fixed.track b.exits .inner).ne _)).of_le (by decide))
  exact (t.apply 0).prodMk (e.snd.fst.prodMk j)

lemma march_lim (he : Exits flatStation.wide q.1 q.2.2)
    (s : Side) (h : Cv p q) :
    CvJet 2 (march station.wide s) p (march flatStation.wide s) q := by
  cases s
  · exact pass_lim .inner h (fixed.ne he)
  obtain ⟨r, b⟩ := Bridge.exists_bridge he fixed.good
  have t := turn_lim b h
  have ne : (turn flatStation.wide r q).2.2.2 ≠ 0 := by
    rw [b.switch fixed.good]; exact (fixed.track he .outer).ne _
  have j := Function.swap CvJet.comp t (pass_lim .outer t.val ne)
  refine j.congr ?_ (fixed.switch b)
  evt [solid, bridgeLim b h] with S B
  exact S.switch B
end

lemma throughLimit [Supply] : ThroughLimit where
  metric := fun s _ _ _ => recMet s
  hor := fun s _ _ _ => recHor s
  times := by
    intro i u z a b ht hz e
    obtain ⟨_, r, l⟩ := exitLim ht hz e
    exact ⟨r 1 ⟨by norm_num, le_rfl⟩, l⟩
  jet := by
    intro i u z a b hu hz e s t v ht
    let p : ℋ Triple := (u - mark i, t - echoTime s i, z)
    let d : ℋ Triple := (mark i, echoTime s i, 0)
    have eq : Ev (p + d = (u, t, z)) := by
      evt []
      simp [p, d]
    have c : Cv p (a, v, b) := hu.prodMk_nhds (ht.prodMk_nhds hz)
    have ex : Ev (Exits station.wide p.1 p.2.2) :=
      (exitLim (i := 0) (by simpa [p, mark_zero] using hu) hz e).1
    apply (CvJet.translate_iff eq).mp
    refine (march_lim e s c).congr ?_ .rfl
    evt [solid, ex] with h f
    filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.snd).eventually
      (f.eventually h.good)] with q g
    change through _ s (_+mark i) (_+echoTime s i) (q.2.2+0) = through ..
    rw [add_zero, show echoTime s i = Cyl.offset s (mark i) by cases s <;> rfl]
    exact Ride.through_shift ⟨g, h.good⟩ (h.per _ i) (h.per _ i)

end Linework
end

/-! ## Compactness after echoes -/

namespace Linework
open scoped Price
open Ep Ray Passage Shop
open Cyl hiding radial

lemma tend_lt {x y : ℋ ℝ} {a b} (h : Cv x a) (g : Cv y b) (lt : a < b) :
    Ev (x < y) := h.eventually_lt g lt

lemma tend_le {x y : ℋ ℝ} {a b} (h : Cv x a) (g : Cv y b) (lt : a < b) :
    Ev (x ≤ y) := (tend_lt h g lt).mono fun e => e.le

lemma len_box {x : ℋ (X 3)} {r} (h : Ev (len x ≤ r)) :
    ∃ a, Cv x a := by
  have : Ev (x ∈ Metric.closedBall 0 r) := by
    evt [h]; simpa using (norm_le_len _).trans h
  obtain ⟨a, -, c⟩ := exists_cv_mem (isCompact_closedBall _ _) this
  exact ⟨a, c⟩

lemma len_cv {x : ℋ (X 3)} {a} (h : Cv x a) :
    Cv (len x) (len a) := h.post continuous_len.continuousAt

lemma dir_cv {x : ℋ (Phase 3)} {a} (h : Cv x a) (ne : a.2 ≠ 0) :
    Cv (dir x) (dir a) :=
  h.fst_nhds.prodMk_nhds (face_cv h.snd_nhds ne)

variable [Epoch]

lemma rec_time (t : ℋ ℝ) :
    ∃ i : ℋ ℤ, ∃ v, Cv (t - mark i) v :=
  cv_echo t Δ_pos

def Focus (s : Side) (i : ℋ ℤ) (x : ℋ (X 4)) (a : X 4) :=
  Cv (x - X.cons (echoTime s i) 0) a

namespace Focus

variable {s : Side} {i : ℋ ℤ}

lemma cons {t : ℋ ℝ} {x : ℋ (X 3)} {b a}
    (ht : Cv (t - echoTime s i) b) (hx : Cv x a) :
    Focus s i (X.cons t x) (X.cons b a) :=
  (cons_cv ht hx).congr_ev (by evt []; rw [← X.cons_sub, sub_zero])

variable {x y : ℋ (X 4)} {a} (h : Focus s i x a)
include h

lemma close (g : Cv (dist x y) 0) :
    Focus s i y a :=
  Tendsto.congr_dist h (g.congr_ev (by evt []; simp))

lemma tail : Cv (X.tail x) (X.tail a) :=
  (tail_cv h).congr_ev (by evt []; rw [X.tail_sub, X.tail_cons, sub_zero])

lemma radius : Cv (rad x) (rad a) := len_cv h.tail

variable [Supply]

lemma gap_cv (ne : 0 < rad a) :
    Cv (gap (station.H s) x) (gap (flatStation.H s) a) :=
  h.radius.sub (throughLimit.hor s h ne).val

lemma gap_le {r : ℝ} (p : 0 ≤ r) (g : Ev (gap (station.H s) x ≤ r)) :
    gap (flatStation.H s) a ≤ r := by
  by_cases ne : 0 < rad a
  · exact le_of_tendsto_of_tendsto (h.gap_cv ne) cv_const g
  · unfold gap
    price only [le_of_not_gt ne, (fixed.range s a).1, p]

lemma gap_lt {r : ℋ ℝ} {b} (c : Cv r b) (p : 0 ≤ b)
    (lt : gap (flatStation.H s) a < b) :
    Ev (gap (station.H s) x < r) := by
  by_cases ne : 0 < rad a
  · exact tend_lt (h.gap_cv ne) c lt
  · have l : Ev (rad x - 0.24 < r) := tend_lt (h.radius.sub cv_const) c
      (by price only [le_of_not_gt ne, p])
    evt [solid, l] with t l
    unfold gap
    price only [l, (t.range s x).1]

end Focus

lemma focus_in {x : ℋ (X 4)} {r} (h : Ev (rad x ≤ r)) :
    ∃ i : ℋ ℤ, ∃ a, Focus .inner i x a := by
  obtain ⟨i, b, t⟩ := rec_time (x 0)
  obtain ⟨a, c⟩ := len_box h
  have : Focus .inner i (X.cons (x 0) (X.tail x)) (X.cons b a) := Focus.cons t c
  simp only [X.cons_tail] at this
  exact ⟨i, _, this⟩

variable [Supply]

abbrev box := fixed.room.wide
lemma delta_pos : 0 < design.δ := box.buffer

/-! ### Limits of exterior stops -/

section

variable {l : ℋ Lens} {i : ℋ ℤ} {u} {z : Phase 3}
  (hl : Lit l) (ht : Cv (l.t - mark i) u) (hz : Cv l.z z)
  (he : Exits flatStation.wide u z)
  {v} (a : Aimed cfg.count flatStation.wide flatStation.H flatStation.wideZoom design u z v)

include ht hz he a

lemma outer_focus {t : ℋ ℝ} {b} (c : Cv (t + mark i) b)
    (g : b ∈ Icc (birth flatStation.wide u z) v) :
    Cv (gapOut station.wide station.H l.t l.z t)
      (gapOut flatStation.wide flatStation.H u z b) := by
  have e : Cv (t - echoTime .outer i) b := by simpa [echoTime]
  refine (Focus.cons e (throughLimit.jet ht hz he .outer e).val.fst_nhds).gap_cv ?_
  simpa [rad] using (show (0:ℝ) < 0.2 by norm_num).trans (a.outer b g).2.1

lemma outer_bound : Ev (l.stop + mark i ≤ v) := by
  let t : ℋ ℝ := v - mark i
  have c : Cv (t + mark i) v := by simp [t]
  have d : Ev (l.entry + mark i ≤ t + mark i) :=
    tend_le (throughLimit.times ht hz he).2 c a.after
  have e := tend_le (outer_focus ht hz he a c ⟨a.after.le, le_rfl⟩)
    cv_const (a.gap.trans (by price only [delta_pos] : -design.δ < -(design.δ/2)))
  evt [d, e]
  exact le_sub_iff_add_le.mp (csInf_le (s := Scene.lost l)
    ⟨_, fun _ h => h.1⟩ ⟨by simpa using d, e⟩)

omit ht hz he a in
lemma outer_hit (hl : Lit l) : Ev (l.entry < l.stop ∧
    gapOut station.wide station.H l.t l.z l.stop = -(design.δ/2)) := by
  evt [hl, field] with hl e
  obtain ⟨_, a⟩ := e.aim hl
  exact ⟨(e.stop_hit hl a).1, (e.stop_hit hl a).2.2⟩

include hl

lemma outer_stop : ∃ T, Cv (l.stop + mark i) T ∧ T < v ∧
    gapOut flatStation.wide flatStation.H u z T = -(design.δ/2) := by
  let r := birth flatStation.wide u z
  have entry : Cv (l.entry + mark i) r := (throughLimit.times ht hz he).2
  have le : Ev (l.entry + mark i ≤ l.stop + mark i) :=
    (outer_hit hl).mono fun e => by simpa using e.1.le
  have : Ev (l.stop + mark i ∈ Icc (r-1) v) := by
    evt [le, outer_bound ht hz he a, tend_le cv_const entry (sub_one_lt _)] with le hi lo
    exact ⟨lo.trans le, hi⟩
  obtain ⟨T, ⟨-, hi⟩, c⟩ := exists_cv_mem isCompact_Icc this
  have lim := outer_focus ht hz he a c ⟨le_of_tendsto_of_tendsto entry c le, hi⟩
  have hit := lim.mem_closed (s := {-(design.δ/2)}) isClosed_singleton
    ((outer_hit hl).mono fun e => e.2)
  refine ⟨T, c, hi.lt_of_ne ?_, hit⟩
  rintro rfl
  rw [mem_singleton_iff] at hit
  price only [hit, a.gap, delta_pos]

end

lemma lens_at {l : ℋ Lens} (hl : Lit l) {i : ℋ ℤ} {u} (c : Cv (l.t - mark i) u) :
    ∃ o z T, Lens.Descends l i o z T := by
  have c' : Cv (l.t + mark (-i)) u := by simpa only [mark_neg, sub_eq_add_neg] using c
  obtain ⟨o, h⟩ := hl.image c'.dom
  have shift : Leg.Converges (l.leg.shift (-mark i)) o := by
    simpa only [mark_neg] using h.cv
  have ht : Cv (l.t - mark i) o.t := shift.t
  let z := dir (mast o flatI)
  have ev : event o.t z = o.event flatI := event_mast _ _
  obtain ⟨ne, unit, r⟩ := rule_base h.short box.ok
  have rule : design.Rule (event o.t z) z.2 := ev.symm ▸ r
  have hz : Cv l.z z := dir_cv (h.pos.prodMk_nhds h.ruling) ne
  have he := (box.exits o.t z (ev.symm ▸ subset_closure (bend_region h.short)) unit).1
  obtain ⟨-, -, v, a⟩ := box.aim o.t z unit rule
  obtain ⟨T, stop, lt, gap⟩ := outer_stop hl ht hz he a
  obtain ⟨finish, entry⟩ := throughLimit.times ht hz he
  exact ⟨o, z, T, {
    ok := hl
    shift := shift
    short := h.short
    time := ht
    z := hz
    z_eq := rfl
    unit := unit
    rule := rule
    guide := fun θ hθ => ev.symm ▸ (sweep_base h.short box.ok hθ).2.2
    sweep := h.sweep
    finish := finish
    entry := entry
    stop := stop
    exits := he
    run := box.run _ _ unit (.inr rule)
    gap := gap
    aim := ⟨v, lt, a⟩
  }⟩

lemma desc : Descent where
  toThroughLimit := throughLimit
  lens {l} hl := by
    obtain ⟨i, u, c⟩ := rec_time l.t
    exact ⟨i, lens_at hl c⟩
  lens_at hl _ _ c := lens_at hl c

end Linework
end

-- end internal

open scoped Tactic.Generic

/-- Convergence of through-ray geometry after recentering,
and descent of lenses to the limit with aiming certificates. -/
public theorem descent : Usually Descent := /-impl-/ by
  generic ep =>
    let := demand% Linework.stock
    exact Linework.desc

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

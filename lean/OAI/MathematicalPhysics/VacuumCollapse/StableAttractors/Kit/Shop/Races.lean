module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Contests
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Descends
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

/-!
# Ruling races

Late inner or outer meetings are between rulers, where we can use
the cheap sweep (no enemy fan variable). At such
times the position response to varying the pole may have rank only
one; we show this is enough to beat a single nuisance variable
(time), by contact-form pairing. Recall from `Contests`:

* Put the meeting at equal time, distinct angles in residue.
  Vary pole and time, opponent's pole stationary. In the pair
  of meeting witnesses, pair with focal covector to show time is
  stationary; hence the positions even at **fixed** time are
  stationary too (`Meeting.freeze`).

Here:

* `Witness.exclude`: use rank at the ordinary limit to pick
  one effective angular variable. We'd get such a second meeting
  when varying this angle and time; now impossible.
* `Clash.false`: finish inner exclusion. A clash must already
  be late (earlier times handled in `Contests`), forcing high gap,
  hence the other cast is a ruler too. Inner directions already
  separate in residue by the null-link tests.
* Outer fronts: jet convergence for the full switched ray map.
  For contact along a front use exact preservation for the
  vertical derivative, with the quadratic error controlled by
  jet convergence. Short shifts in outer time are handled entirely
  using outer flow; hence harmless if just before entry.
* `Witness.aligned`: aligned outer meeting would rewind to
  an inner meeting. Thus outer angles differ in residue too,
  concluding exclusion.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped EvRW Tactic.Generic VDom
open Filter Topology Ep Cyl Ray

/-- Resources for ordinary rank tests. -/
class Lab [Epoch] : Prop extends Aero where
  limit : Descent
  wide : Ev (Cyl.Good 3 station.wide)
  flat_wide : Cyl.Good 3 flatStation.wide
  hor (x : X 4) : 0 < flatStation.H .inner x

theorem wide_good [Epoch] [cfg.Ready] (S : Station cfg) (h : S.Good) :
    Cyl.Good 3 S.wide := by
  have g := h.bg.geometry.geo
  have strong : Cyl.Good (↑(3 : ℕ)) S.G := g.good.of_le (by
    have n : 10 ^ 20 ≤ cfg.M := Source.Config.Ready.large
    norm_cast
    omega)
  exact CoreModel.wide_good strong g.pos g.periodic

theorem Lab.usually : Usually Lab := by
  generic[5] ep =>
    have : Aero := demand% Aero.usually
    have : cfg.Ready := demand% ready
    have g := demand% station_good
    have f := demand% flatStation_good
    exact ⟨demand% descent, g.mono fun h => wide_good _ h, wide_good _ f,
      fun x => lt_trans (by norm_num) ((f.bg.geometry.geo.horizon _).range x trivial).1⟩

variable [Epoch] [Lab]
variable {l k : ℋ Lens} {t r s : ℋ ℝ}

theorem Lit.descends (h : Lit l) (win : Ev (Window l.t)) :
    ∃ o z T, Lens.Descends l 0 o z T := by
  obtain ⟨u, c⟩ := (compact_time win).exists_cv
  exact Lab.limit.lens_at h 0 u (by simpa using c)

omit [Lab] [Epoch] in
theorem cv_between {a b : ℝ} (h : Cv t a) (g : Cv s b) (p : Ev (t ≤ r)) (q : Ev (r ≤ s)) :
    ∃ c, Cv r c ∧ a ≤ c ∧ c ≤ b := by
  have m : r ≲ₒ 1 := by vdom [p, q, h.dom, g.dom]
  obtain ⟨_, j⟩ := m.exists_cv
  exact ⟨_, j, le_of_tendsto_of_tendsto h j p, le_of_tendsto_of_tendsto j g q⟩

/-- Here: witness to rank at least one. Ordinary limit data of a point
(or near-point) on a ruler trace. -/
structure Witness (i : Side) (l : ℋ Lens) (t : ℋ ℝ) (a : ℝ) (z : Phase 3) (b : ℝ) : Prop where
  lit : Lit l
  start : Cv l.t a
  pose : Cv l.z z
  exits : Exits flatStation.wide a z
  time : Cv t b
  window : Cyl.Window flatStation.wide i a b z
  rank : Projects 1 (relay flatStation.wide i a b z vertPlane)

def steer [Cur] (i : Side) (l : Lens) (t : ℝ) := through station.wide i l.t t

namespace Witness

variable {i : Side} {a b : ℝ} {z : Phase 3} (w : Witness i l t a z b)
include w

theorem jet {d : ℝ} (ct : Cv r d) :
    JetNear 2 (steer i l r) (through flatStation.wide i a d) z := by
  intro x cx
  have launch : CvJet 2 (fun y => (l.t, r, y)) x (fun y => (a, d, y)) z :=
    (CvJet.const w.start).prodMk ((CvJet.const ct).prodMk (CvJet.id cx))
  have cu : Cv (l.t - mark 0) a := by simpa using w.start
  have cr : Cv (r - echoTime i 0) d := by cases i <;> simpa [echoTime] using ct
  have j := Lab.limit.jet cu cx w.exits i cr
  exact CvJet.comp (f := fun y => (l.t, r, y)) (f₀ := fun y => (a, d, y)) j launch

theorem event_cv {d : ℝ} (ct : Cv r d) :
    Cv (here i (.rule l) r) (event d (through flatStation.wide i a d z)) := by
  have x := (w.jet ct _ w.pose).val.post continuous_fst.continuousAt
  exact X.continuous_cons.continuousAt.tendsto.comp (ct.prodMk_nhds x)

/-! ## A single angular variable -/

/-- Spatial response to varying the initial momentum. -/
def vertical (f : Phase 3 → Phase 3) (z : Phase 3) : X 3 →ₗ[ℝ] X 3 :=
  LinearMap.fst ℝ _ _ ∘ₗ (fderiv ℝ f z).toLinearMap ∘ₗ LinearMap.inr ℝ _ _

def beam [Cur] (i : Side) (l : Lens) (t : ℝ) :=
  vertical (steer i l t) l.z

/-- Discard a radial component (which won't affect final position). -/
def skim (p q : X 3) : X 3 := p - (q ⬝ᵥ p) • q

/-- Some motion p is effective spatially; no need for two
effective angular motions when excluding ruler vs ruler. -/
theorem motion :
    ∃ p, vertical (through flatStation.wide i a b) z (skim p z.2) ≠ 0 := by
  let M := vertical (through flatStation.wide i a b) z
  obtain ⟨u, mem, independent⟩ := w.rank
  obtain ⟨⟨x, p⟩, vert, m⟩ := mem 0
  change x = 0 at vert
  subst x
  have u' : M p = (u 0).1 := congrArg Prod.fst m
  have r : M z.2 = 0 := congrArg Prod.fst (w.exits.radial Lab.flat_wide w.window)
  refine ⟨p, ?_⟩
  change M _ ≠ _
  rw [skim, map_sub, map_smul, u', r, smul_zero, sub_zero]
  exact independent.ne_zero _

theorem wish :
    ∃ p : ℋ (X 3), Wish l (fun v : X 2 => v 1 • p) ∧
      (1 : ℋ ℝ) ≲ₒ ‖beam i l t p‖ := by
  obtain ⟨p, n⟩ := w.motion
  have c : Continuous (fun x : Phase 3 => skim p x.2) := by
    unfold skim dotProduct; fun_prop
  have cp := w.pose.post c.continuousAt
  refine ⟨_, ⟨play_axis 1 cp.dom.of_ordinary, ?_⟩, ?_⟩
  · evt [w.lit.unit] with h
    intro v
    rw [dotProduct_smul, skim, dotProduct_sub, dotProduct_smul, ← len_sq_dot, h]
    simp
  · have m := (w.jet w.time _ w.pose).fderiv_cv (by decide)
    have d := (m.clm_apply ((cv_const (a := 0)).prodMk_nhds cp)).post continuous_fst.continuousAt
    exact cv_lo d n

theorem move {s : Step} {u p : ℋ (X 3)} (m : Move s l.z.2 p u) :
    Move s (wave i (.rule l) l.z.2 t).1 (wave i (.rule l) p t).1 (beam i l t u) := by
  have a := (w.jet w.time).move w.pose ((Move.fixed s l.z.1).prod m)
  exact a.fst

/-- A meeting away from the launch and with distinct final directions
cannot be stable under our pole variations. -/
theorem exclude (g : Contest l (.rule k)) (joint : Meeting i l (.rule k) t) : False := by
  -- One angular motion + time, against time.
  obtain ⟨p, wish, lo⟩ := w.wish
  have e := g.spot_test i swung t (parm (.rule k))
  simp only [roll_angle, pivot_roll] at e
  obtain ⟨test, t', ⟨hd, tilt⟩, m, base, new⟩ :=
    (Test.ticket (lucky.spot i) g.index.1 g.index.2).run (g.spin wish)
      w.time.dom.of_ordinary (joint.hit.tiny.congr (e.mono Eq.symm)) (play_coord 0)
  specialize tilt 0 (Step.same _ 0)
  obtain ⟨zero, small⟩ := joint.freeze tilt m (base.congr e)
    (new.congr (g.spot_test i hd t' 0))
  have d := (w.move tilt.focal).zero_iff.mpr small.tail
  simp only [map_smul] at d
  have one : test.v (1 : Fin 2) ≺ₚ 1 := by vdom [d, lo]
  refine toss_zero (n := 1) test zero (Strict.pi fun j => one.congr ?_)
  evt []
  rw [show j = (0 : Fin 1) by exact Subsingleton.elim _ _]
  rfl

end Witness

/-! ## Late inner meetings -/

theorem gap_test {x : ℋ (X 4)} {x₀ : X 4} (cx : Cv x x₀)
    (high : design.δ < gap (flatStation.H .inner) x₀) :
    Ev (design.δ / 2 < gap (station.H .inner) x) := by
  have p := Material.flat.wide.buffer
  have pos := (Lab.hor x₀).trans (sub_pos.mp (p.trans high))
  have cx' : Cv (x - X.cons (echoTime .inner 0) 0) x₀ := by
    simpa [echoTime] using cx
  have c : Cv (gap (station.H .inner) x) (gap (flatStation.H .inner) x₀) :=
    (cx.post continuous_rad.continuousAt).sub (Lab.limit.hor _ cx' pos).val
  exact c.ev (lt_mem_nhds ((half_lt_self p).trans high))

variable {c : ℋ Cast}

derive_ev Clash

theorem Clash.false (h : Clash l c t r) : False := by
  obtain ⟨o, z, T, d⟩ := h.lens.descends h.win
  have ca : Cv l.t o.t := by simpa using d.time
  have cf : Cv l.finish (endTime flatStation.wide o.t z) := by simpa using d.finish
  have fin := finish h.live.toHere
  obtain ⟨b, cb, late, f⟩ := cv_between (ca.add (cv_const (a := design.τ))) cf
    (h.late.mono fun e => le_sub_iff_add_le'.mp e.le) fin
  have ne : b ≠ o.t := ((lt_add_of_pos_right _ tau_pos).trans_le late).ne'
  obtain ⟨_, _, aim⟩ := d.aim
  have w : Witness .inner l t o.t z b :=
    ⟨h.lens, ca, d.z, d.exits, cb, f, (aim.inner b f).1 ne⟩
  -- High gap forces the other cast to be a ruler too.
  have other : Ev c.Rule := by
    have e : c.pt r =ₚ here .inner (.rule l) t := h.hit.symm
    have g : Ev (design.δ / 2 < gap (station.H .inner) (c.pt r)) := by
      apply gap_test (cv_offset (w.event_cv cb) e.tiny)
      apply lt_of_not_ge
      intro low
      have early := (Material.flat.wide.aim _ _ d.unit d.rule).2.1 b f low
      linarith only [late, early, tau_pos]
    evt [g, h.rival.has] with g has
    exact Classical.byContradiction fun n => g.not_ge (has.gap n)
  obtain ⟨k, e⟩ := Ev.exists_iff.mp other
  evrw [e] at h
  exact w.exclude h.race h.meeting

/-- With differing casts, an inner meeting with a ruler can only occur at its launch. -/
theorem cut
    (h : Cast.Live (.rule l) t) (g : Cast.Live c s)
    (n : Ev (c ≠ .rule l)) (e : (Cast.rule l).pt t =ₚ c.pt s) :
    t =ₚ l.t := by
  have a := light h.toHere
  have b := light g.toHere
  have near := nearby h g e
  obtain ⟨j, z⟩ := matchup (l := l) a b n near
  have f : t + mark j =ₚ (l.shift j).t := by
    refine Classical.byContradiction fun d =>
      Clash.false ⟨z, live_shift h j, live_shift g j, ?_, d⟩
    change ((Cast.rule l).shift j).pt _ =ₚ _
    evrw [a.shift_pt t j, b.shift_pt s j]
    exact e.add .refl
  evrw [Lit.copy_time (l := l) a j] at f
  simpa only [upTo_iff, add_sub_add_right_eq_sub] using f

theorem at_origin (h : Cast.Live (.rule l) t) (g : Cast.Here c s)
    (n : Ev (c ≠ .rule l)) (e : (Cast.rule l).pt t =ₚ c.pt s) :
    Hop c.knot (.bend l) c.z.2 (c.dir l.t) := by
  have u := cut h (everyone_live h (rule_np _) g e) n e
  have f : Lit l := h.ok
  exact at_knot g f.ripe (e.symm.trans ((f.light.glide u).trans (.of_eq f.light.base)))

omit [Lab] [Epoch] in
theorem rule_ne (n : ¬ Ev (l = k)) : Ev (Cast.rule k ≠ .rule l) :=
  (Ev.not_iff.mpr n).mono fun d e => d (Cast.rule.inj e.symm)

theorem inner_eq (h : Cast.Live (.rule l) t) (g : Cast.Here (.rule k) s)
    (e : (Cast.rule l).pt t =ₚ (Cast.rule k).pt s) : Ev (l = k) := by
  by_contra n
  exact n ((Hop.from_rule (at_origin h g (rule_ne n) e)).1.mono fun z => Knot.bend.inj z)

/-! ## Outer traces -/

theorem Lit.exits (h : Lit l) : Ev (Exits station.wide l.t l.z) := by
  evt [h.light.flight] with f
  have g := f.knot.escape f.unit (by rfl)
  exact g.1

namespace Witness

variable {a b : ℝ} {z : Phase 3} (w : Witness .outer l t a z b)
include w

theorem shell {x : ℋ (Phase 3)} {d : ℝ} (ct : Cv r d)
    (time : birth flatStation.wide a z ≤ d) (cx : Cv x z) :
    Shell (steer .outer l r x).2 :=
  ⟨_, (w.jet ct _ cx).val.post continuous_snd.continuousAt,
    len_pos.mp (w.exits.freq_pos Lab.flat_wide (s := .outer) time)⟩

theorem birth_cv {x : ℋ (Phase 3)} (cx : Cv x z) :
    Cv (birth station.wide l.t x) (birth flatStation.wide a z) := by
  have ca : Cv (l.t - mark 0) a := by simpa using w.start
  simpa using (Lab.limit.times ca cx w.exits).2

theorem born {x : ℋ (Phase 3)} (cx : Cv x z) :
    Shell (newborn station.wide l.t x).2 := by
  simpa only [steer, through, flow_self] using w.shell (w.birth_cv cx) le_rfl cx

theorem lip {p : ℋ (X 3)} (cx : Cv (l.z.1, p) z) :
    steer .outer l t (l.z.1, p) - steer .outer l t l.z ≲ₚ ‖p - l.z.2‖ := by
  have dx : (l.z.1, p) - l.z ≲ₚ ‖p - l.z.2‖ := by
    change (_, _) ≲ₚ _
    exact prod_dom (by vdom) .self_norm
  have j : JetNear 1 (steer .outer l t) (through flatStation.wide .outer a b) z :=
    fun x cx => (w.jet w.time x cx).lower (by decide)
  exact (j.lip w.pose cx).of_ordinary.trans dx.norm

theorem front : Front .outer (.rule l) t := by
  intro p e
  change p =ₚ l.z.2 at e
  let x : ℋ (Phase 3) := (l.z.1, p)
  let new : ℋ (Phase 3) := steer .outer l t x
  let base : ℋ (Phase 3) := steer .outer l t l.z
  have dx : x =ₚ l.z := UpTo.refl.prod e
  have cx := cv_offset w.pose dx.tiny
  have shNew := w.shell w.time w.window cx
  have shBase := w.shell w.time w.window w.pose
  have d : new - base ≲ₚ ‖p - l.z.2‖ := w.lip cx
  refine ⟨?_, shNew.face, ?_, ?_⟩
  · change X.cons t new.1 - X.cons t base.1 ≲ₚ _
    simp only [← X.cons_sub]
    exact cons_dom (by vdom) (fst_dom d)
  · have q : new.2 - base.2 ≺ₚ 1 := (e.tiny.norm.smaller d).snd
    exact (q.norm.smaller (face_lip shBase shNew).of_ordinary).upTo
  · intro u
    let y : ℋ (X 4) := Ray.event (birth station.wide l.t x) (newborn station.wide l.t x)
    have h := (side_reg .outer).continue_land y (w.born cx) t u
    -- Help defeq by reducing (tail (event _ z), z.2) to z.
    simp only [land, bearing, run, y, Ray.event, X.cons_zero, X.tail_cons, Prod.mk.eta] at h
    exact h

theorem taut (time : Ev (l.entry ≤ t)) (u : ℋ (X 3)) :
    Ev (toward .outer (.rule l) t ⬝ᵥ beam .outer l t u = 0) := by
  evt [Lab.wide, w.lit.exits, time] with g e time
  have h := e.taut_through g (s := .outer) (t := t) time (0, u)
  change (l.line .outer t).2 ⬝ᵥ beam .outer l t u = l.z.2 ⬝ᵥ 0 at h
  change face (l.line .outer t).2 ⬝ᵥ _ = _
  rw [face, smul_dotProduct, h, dotProduct_zero, smul_zero]

theorem contact (time : Ev (l.entry ≤ t)) : Contact .outer (.rule l) t := by
  intro s p u m
  apply (dot_strict w.front.faces.shell.bound.of_ordinary (w.move m).rem).congr
  evt [w.taut time u] with e
  change _ = X.cons _ _ ⬝ᵥ (X.cons t _ - X.cons t _)
  rw [dotProduct_sub, dotProduct_smul, e, ← X.cons_sub, X.dot_cons, sub_self,
    mul_zero, zero_add, smul_zero, sub_zero]
  rfl

/-! ## Rewinding outer rulers -/

theorem rewind (u : ℋ ℝ) :
    Ev (here .outer (.rule l) u =
      land (station.wide .outer) (here .outer (.rule l) t) (toward .outer (.rule l) t) u) :=
  ((w.front .refl).along u).mono Eq.symm

theorem close (e : r =ₚ t) :
    here .outer (.rule l) r =ₚ here .outer (.rule l) t := by
  evrw [w.rewind r]
  have d := (side_reg .outer).land_along (here .outer (.rule l) t) w.front.faces.shell
    ((here .outer (.rule l) t) 0) r
  simp only [land_self] at d
  exact (e.tiny.smaller d.of_ordinary).upTo

/-- Transfer a meeting back to the inner tube. -/
theorem inward {x : ℋ (X 4)} {x₀ : X 4} (cx : Cv x x₀) (rim : rad x₀ = 1)
    (time : Ev (l.entry ≤ r)) (d : here .outer (.rule l) r =ₚ x) :
    ∃ u : ℋ ℝ, Cast.Live (.rule l) u ∧ (Cast.rule l).pt u =ₚ cross .outer x := by
  let y : ℋ (X 4) := here .outer (.rule l) r
  let yIn : ℋ (X 4) := cross .outer y
  have cy : Cv y x₀ := cv_offset cx d.tiny
  have near : Ev (0.5 < rad y) :=
    (cy.post continuous_rad.continuousAt).ev (lt_mem_nhds (by rw [rim]; norm_num))
  have step : Ev ((Cast.rule l).Has (yIn 0) ∧ (Cast.rule l).pt (yIn 0) = yIn) := by
    evt [time, Lab.wide, w.lit.exits, near] with time g e near
    change Cyl.Window _ .outer l.t r l.z at time
    obtain ⟨f, p⟩ := e.cross_through g time ⟨near.le, e.mem g time⟩
    refine ⟨⟨f, (fun n => (n ⟨_, rfl⟩).elim), by rintro ⟨_, _, eq⟩; cases eq⟩, ?_⟩
    have tail : (l.line .inner (yIn 0)).1 = X.tail yIn := congrArg Prod.fst p
    change X.cons (yIn 0) (l.line .inner (yIn 0)).1 = yIn
    rw [tail]; simp
  obtain ⟨has, eq⟩ := Ev.and_iff.mp step
  have loc : Cast.Here (.rule l) (yIn 0) := ⟨w.lit, has⟩
  have c := cross_cAt (s := .outer) (k := 1) (x := x₀) (by rw [rim]; exact one_pos)
  refine ⟨_, (live loc).mpr (Span.short ?_), (UpTo.of_eq eq).trans ?_⟩
  · exact (proj_dom (cy.post c.continuousAt).dom 0).sub w.start.dom
  · exact (d.tiny.norm.smaller (post_lip cx cy c c.continuousAt).of_ordinary).upTo

/-- If positions and angles agree in residue at time t, rewind to the
later outer entry. Both points there are in the overlap, so this
would give an inner meeting in residue too. -/
theorem aligned {a' b' : ℝ} {z' : Phase 3} (g : Witness .outer k t a' z' b')
    (order : Ev (k.entry ≤ l.entry))
    (hit : here .outer (.rule l) t =ₚ here .outer (.rule k) t)
    (angle : toward .outer (.rule l) t =ₚ toward .outer (.rule k) t) :
    Ev (l = k) := by
  have ce : Cv l.entry (birth flatStation.wide a z) := w.birth_cv w.pose
  have d : here .outer (.rule l) l.entry =ₚ here .outer (.rule k) l.entry := by
    have span := Span.short (P := K.g) (ce.dom.sub w.time.dom)
    evrw [w.rewind l.entry, g.rewind l.entry]
    exact (side_reg _).land_close w.front.faces.shell span hit angle .refl
  have cx := w.event_cv ce
  have rim := (w.exits.birth_iff Lab.flat_wide le_rfl).mpr rfl
  obtain ⟨_, u, e⟩ := w.inward cx rim (Ev.all le_rfl) .refl
  obtain ⟨_, v, e'⟩ := g.inward cx rim order d.symm
  exact inner_eq u v.toHere (e.trans e'.symm)

end Witness

/-! ## Exclusion on the outside -/

namespace Outer

abbrev Far (l : ℋ Lens) (t : ℋ ℝ) := Ev (l.Ok ∧ t ∈ l.lineTimes .outer)

omit [Lab] in
theorem Far.lit (h : Far l t) : Lit l := (Ev.and_iff.mp h).1

omit [Lab] in
theorem Far.after (h : Far l t) : Ev (l.entry ≤ t) := h.mono fun g => g.2.1

theorem Far.age (h : Far l t) : Ev (|t - -l.t| ≤ design.B) := by
  evt [h, h.lit.under] with h g
  obtain ⟨_, b, k⟩ := g.aimed
  rw [sub_neg_eq_add]
  exact (k.outer t ⟨h.2.1, h.2.2.trans b⟩).1

theorem Far.shift (h : Far l t) (j : ℋ ℤ) :
    Far (l.shift j) (t - mark j) := by
  evt [h, book] with h b
  have k := b.lens_echo h.1 j
  refine ⟨k.ok, ?_⟩
  rw [Lens.lineTimes, k.entry, k.stop]
  exact ⟨sub_le_sub_right h.2.1 _, sub_le_sub_right h.2.2 _⟩

theorem Far.pt (h : Far l t) (j : ℋ ℤ) :
    Ev (here .outer (.rule (l.shift j)) (t - mark j) =
      here .outer (.rule l) t - X.cons (mark j) 0) := by
  evt [h, book] with h b
  change X.cons _ ((l.shift j).line .outer (t - mark j)).1 =
    X.cons t (l.line .outer t).1 - _
  rw [(b.lens_echo h.1 j).line, ← X.cons_sub, sub_zero]

theorem Far.witness (h : Far l t) (win : Ev (Window l.t)) (e : r =ₚ t) :
    ∃ a z b, Witness .outer l r a z b := by
  obtain ⟨o, z, T, d⟩ := h.lit.descends win
  have ce : Cv l.entry (birth flatStation.wide o.t z) := by simpa using d.entry
  have cs : Cv l.stop T := by simpa using d.stop
  obtain ⟨b, cb, low, high⟩ := cv_between ce cs h.after (h.mono fun g => g.2.2)
  obtain ⟨_, room, aim⟩ := d.aim
  have c : Cv l.t o.t := by simpa using d.time
  exact ⟨_, _, _, h.lit, c, d.z, d.exits, cv_offset cb e.tiny, low,
    (aim.outer b ⟨low, high.trans room.le⟩).2.2.1⟩

theorem exclude (z : Matchup l (.rule k)) (a : Far l t) (b : Far k s)
    (hit : here .outer (.rule l) t =ₚ here .outer (.rule k) s) : False := by
  have n : ¬ Ev (l = k) := fun e => Ev.not_iff.mp z.ne (e.mono fun f => congrArg _ f.symm)
  have e : t =ₚ s := hit.proj 0
  obtain ⟨_, _, _, w⟩ := a.witness z.win .refl
  obtain ⟨_, _, _, g⟩ := b.witness z.win' e
  have hit' := hit.trans (g.close e.symm)
  refine w.exclude z.race ⟨w.front, w.contact a.after, g.front, hit', fun angle => n ?_⟩
  have order : Ev (k.entry ≤ l.entry ∨ l.entry ≤ k.entry) := Ev.all (le_total ..)
  rcases Ev.or_iff.mp order with h | h
  · exact w.aligned g h hit' angle
  · exact (g.aligned w h hit'.symm angle.symm).mono Eq.symm

theorem eq (h : Far l t) (g : Far k s)
    (e : here .outer (.rule l) t =ₚ here .outer (.rule k) s) : Ev (l = k) := by
  by_contra ne
  have d : t =ₚ s := e.proj 0
  have n : Nearby l.t k.t := by
    evt [h.age, g.age, tight d tau_pos] with a b c
    have age := chain (rev a) (chain c.le b)
    rw [neg_sub_neg, abs_sub_comm] at age
    exact age.trans (by linarith only [Δ_huge, Δ_pos, tau_pos])
  obtain ⟨j, z⟩ := matchup h.lit g.lit.light (rule_ne ne) n
  apply exclude (k := (k.shift j)) z (h.shift j) (g.shift j)
  evrw [h.pt j, g.pt j]
  exact e.sub .refl

end Outer

/-! ## All ruling exclusions -/

theorem silence : Silence where
  knot h g e := (Hop.from_rule (at_knot h g e)).1
  inner := inner_eq
  outer := Outer.eq
  cast h g n e := by
    have a := everyone_live h (rule_np _) g e
    exact ⟨cut h a n e,
      Classical.byContradiction fun w => Ev.not_iff.mp n (ruler_angle h a e w)⟩
  probe {l _ _ _ _} h g := by
    apply Classical.byContradiction
    intro e
    exact Hop.no_probe (at_origin h g (Ev.all (by intro _ w; cases w)) e) (light g)

variable {w : ℋ (X 4)}

theorem dead (h : Mimic (.rule l) t w) (g : Mimic c s w)
    (d : ¬ Cast.Live (.rule l) t) (np : Plain c) :
    Ev (c = .rule l) := by
  by_contra n
  have f : Lit l := light h.toHere
  exact label_test f (light g.toHere) np (Ev.not_iff.mpr n) (mimic_y h g (rule_np l) np d)

theorem deep : Deep where
  y h g n := by
    simp only [Cast.d, adil_eq]
    apply Classical.byContradiction
    obtain ⟨a, b⟩ := Ev.and_iff.mp n
    exact label_test h g a b
  dead := dead
  probe {l a j t s x} h g := by
    have np : Plain (.probe a j) := by
      evt []; rintro ⟨_, _, e, _⟩; cases e
    by_cases d : Cast.Live (.rule l) t
    · exact mimic_meet h g (rule_np l) np (silence.probe d g.toHere)
    · exact Ev.const_iff.mp (by evt [dead h g d np] with e; cases e)

omit [Epoch] [Lab] in
public theorem usually_clear : Usually (Silence ∧ Deep) :=
  Lab.usually.mono fun _ => ⟨silence, deep⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

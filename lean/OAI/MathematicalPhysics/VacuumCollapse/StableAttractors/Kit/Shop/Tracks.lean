module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Altitude
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI

/-!
# Crossings of tracks

Meetings of different tracks must be at vertices; see `traffic`. We use:

* The hop test (Hops).
* A stroke-crossing variation.
* Spacing of Seats.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped EvRW
open Ep Ray

variable [Epoch] [Aero] {l m : ℋ Lens}

/-! ## Crossing test

Draw an internal (bend-bend) edge from `l` to `m`, i.e. a stroke in either
orientation. Its geometry at the winning roll is in Rails. We also need to
aim along the stroke elsewhere in the seed ball (`Draw.lands`).
-/

section
variable {d : ℋ Dice}

abbrev Draw (l m : ℋ Lens) (b : ℋ ℝ) := Ev (Stroke l m b)

theorem Lit.edge (h : Lit (next l)) (hd : Fair d) :
    Edge (atLens d l) (atLens d (next l)) :=
  (h.peg.adjacent hd).shift _

def fanDir [Cur] (d : Dice) (l : Lens) (b : ℝ) := (launch d (.fan l b)).2

omit [Aero] in
theorem picture_fan [Cur] (d : Dice) (l : Lens) (b u : ℝ) :
    picture .inner d (.fan l b) u =
      land stationI (loc d (.bend l)) (fanDir d l b) u := by
  rw [picture, land, run]
  have e : X.tail (loc d (.bend l)) = (launch d (.fan l b)).1 := eye_tail (atLens d l)
  rw [e]
  rfl

theorem Lit.fan_aim (h : Lit l) (hd : Fair d) (b : ℋ ℝ) :
    Aim (fanDir d l b) := by
  evt [(h.runs hd).ok] with ok
  exact len_face (ok.live.sweep_ne b)

theorem Lit.fan_zero (h : Lit l) (hd : Fair d) :
    Ev (fanDir d l 0 = come (atLens d l)) := by
  evt [(h.runs hd).ok] with ok
  rw [fanDir, launch, ok.live.sweep_zero]; rfl

theorem reverse_land {y : ℋ (X 4)} {p : ℋ (X 3)} {u : ℋ ℝ} (hp : Aim p) :
    Ev (land stationI (land stationI y p u) (bearing stationI y p u) (y 0) = y) := by
  simpa only [land_self] using reg.continue_land y hp.shell u (y 0)

/-- A test opponent stationary (to first order) during motion targeting `o`. -/
structure Still (o : ℋ Lens) (c : ℋ Cast) : Prop where
  mem : Ev (c ∈ casts)
  fixed {t : Toss 3} {x : ℋ (X 4)} : Act t o x →
    ∀ {u u' : ℋ ℝ}, u ≲ₒ 1 → u' - u ≺ₚ t.s.h →
      picture .inner t.d c u' - picture .inner roll c u ≺ₚ t.s.h

variable {c : ℋ Cast} {u : ℋ ℝ}

-- For stems and probes.

theorem Light.still (h : Light c) (w : Ev (Window c.u))
    (e : Ev (tune c 0 = c))
    (g : Ev (∀ d u, picture .inner d c u = c.pt u)) : Still l c := by
  have mem := tune_zero_mem c h w
  evrw [e] at mem
  refine ⟨mem, ?_⟩
  intro t _ _ u u' _ du
  evrw [g.mono fun g => g t.d u', g.mono fun g => g roll u]
  exact du.smaller (h.lip u u').of_ordinary

namespace Draw

variable {b : ℋ ℝ}
variable (h : Draw l m b)
include h

section
omit [Aero]

theorem start : Lit l := h.mono fun g => g.start
theorem stop : Lit m := h.mono fun g => g.stop

theorem split : (Ev (b = 1) ∧ Ev (m = next l)) ∨ (Ev (b = 0) ∧ Ev (l = next m)) := by
  simpa only [Ev.or_iff, Ev.and_iff] using h.mono fun g => g.step

theorem ne : Ev (m.index ≠ l.index) := by
  evt [h]
  rcases h.step with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e, next]

theorem pair : Pairing (.fan l b) (.fan m (1 - b)) := h.mono fun g => g.rail

end

theorem mem (w : Ev (Window l.t)) : Ev (Cast.fan l b ∈ casts) :=
  tune_mem (.fan l b) h.pair.light w b (h.mono fun g => (g.step.imp And.left And.left).symm)

theorem lands (hd : Fair d) :
    Ev (land stationI (loc d (.bend l)) (fanDir d l b) (date d (.bend m)) =
      loc d (.bend m)) := by
  rcases h.split with ⟨a, e⟩ | ⟨a, e⟩
  · have g := h.stop
    evrw [e] at g
    evrw [a, e]
    exact (g.edge hd).reaches
  · have g := h.start
    evrw [a, g.fan_zero hd, e]
    evrw [e] at g
    have j := g.edge hd
    have w := reverse_land (y := eye (atLens d m)) (u := eye (atLens d (next m)) 0)
      j.a.outgoing
    evrw [j.arrives, j.reaches] at w
    exact w

theorem lands_roll :
    Ev (land stationI l.pt (fanDir roll l b) m.t = m.pt) := by
  simpa only [roll_date, roll_loc] using! h.lands lucky.ball

theorem fires : Sharp stationI K.g l.pt m.t :=
  h.pair.sharp

theorem still {o : ℋ Lens}
    (el : Ev (Apart o l)) (em : Ev (Apart o m))
    (w : Ev (Window l.t)) : Still o (.fan l b) := by
  refine ⟨h.mem w, ?_⟩
  intro t x a u u' bu du
  have dl := a.apart h.start el
  have dm := a.apart h.stop em
  have hp := h.start.fan_aim lucky.ball b
  have hq := h.start.fan_aim t.fair b
  have dq := h.fires.strict (t' := date t.d (.bend m)) hp hq dl (by
    evrw [h.lands_roll, h.lands t.fair]; exact dm)
  simp only [picture_fan, roll_loc]
  have span' : Span K.g (l.pt 0) u := Span.short (bu.sub (compact_time w))
  exact reg.land_strict hp.shell hq.shell span' dl dq du

/-- If a still test opponent meets this stroke's ray, it's at the
starting lens. We vary second lens laterally; to keep first lens
still we play its time as an extra nuisance. -/
theorem encounter (w : Ev (Window l.t))
    (time : Ev (|u - l.t| ≤ design.τ))
    (free : Ev (Free m)) (enemy : Still m c)
    (hit : (Cast.fan l b).pt u =ₚ c.pt u) :
    u =ₚ l.t := by
  apply Classical.byContradiction
  intro e
  have sky : Sharp stationI K.g l.pt u := h.start.ripe.sharp time e
  have gap : u - l.t ≲ₒ 1 := ⟨design.τ, by simpa using time⟩
  have bl := compact_time w
  have bu : u ≲ₒ 1 := by simpa using gap.add bl
  have bd : (u, l.t) ≲ₚ 1 := (prod_dom bu bl).of_ordinary
  have err : errWalk (.fan l b) c roll (u, l.t) ≺ₚ 1 := by
    simp only [errWalk, errSpot, roll_picture, roll_date]
    exact hit.tiny.prod Strict.refl₁
  obtain ⟨t, v, a, mv, L, R⟩ := (Test.ticket lucky.walk (h.mem w) enemy.mem).run
    (plan_free h.stop free play_self.spatial).can bd err Play.zero
  unfold errWalk errSpot at L R
  -- Still at first lens. Still at meeting.
  have dl := a.lock h.start h.ne (R.snd.join mv.stop.snd)
  have dy := R.fst.join ((enemy.fixed a bu mv.stop.fst).join L.fst.flip)
  simp only [picture_fan, roll_loc] at dy
  have hp := h.start.fan_aim lucky.ball b
  have hq := h.start.fan_aim t.fair b
  have dq := sky.strict hp hq dl dy
  -- But then second lens would also be still.
  have mt : date t.d (.bend m) - m.t ≺ₚ t.s.h := by
    have f := a.self.proj 0
    simp only [X.cons_zero] at f
    exact f.stop
  have g := reg.land_strict hp.shell hq.shell h.fires.span dl dq mt
  evrw [h.lands_roll, h.lands t.fair] at g
  apply t.absurd
  simpa only [X.tail_cons] using (a.self.zero_iff.mpr g).tail

end Draw

end

variable {i j : ℋ ℤ} {c d : ℋ Cast} {t s : ℋ ℝ}
variable {o o' : ℋ Port} {θ : ℋ ℝ}

/-!
## Tracks

To use `Draw.encounter` we classify a point of a track as
either on one of the associated stems or on an internal stroke.
-/

def Shapes [Cur] (q : Port) (j : ℤ) (c : Cast) (t : ℝ) : Prop :=
  (∃ p i, (Cast.stem p i).Ok ∧ Tag p i q j ∧ c.pt t = (Cast.stem p i).pt t ∧
    c.dir t = (Cast.stem p i).dir t ∧ Brief t (tick i)) ∨
  (∃ l m b, Stroke l m b ∧ Free m ∧ (l.track = q ∧ l.epoch = j) ∧
    c.pt t = (Cast.fan l b).pt t ∧ Brief t l.t ∧ Brief t m.t)

theorem brief_of {t u v : ℝ} (h : |t - u| ≤ design.τ / 100)
    (g : |u - v| ≤ design.τ / 4) : Brief t u ∧ Brief t v := by
  refine ⟨h.trans ?_, (chain h g).trans ?_⟩
  · exact div_le_div_of_nonneg_left tau_pos.le (by norm_num) (by norm_num)
  · linarith only [tau_pos]

namespace Sheet
variable [Cur] (S : Sheet)
include S
variable {q : Port} {j : ℤ} {c : Cast} {t : ℝ} {l m : Lens} {b : ℝ}

theorem slice (h : Stroke l m b)
    (pt : c.pt t = (Cast.fan l b).pt t)
    (age : |t - l.t| ≤ design.τ / 100) :
    Shapes l.track l.epoch c t := by
  obtain ⟨a, a'⟩ := brief_of age (S.rail_step h.rail.symm).2
  rcases S.free_end h with f | f
  · exact .inr ⟨_, _, _, h.rev, f, h.rev.color, pt.trans (S.same_pt h.rail t), a', a⟩
  · exact .inr ⟨_, _, _, h, f, ⟨rfl, rfl⟩, pt, a, a'⟩

theorem side
    (h : (∃ m, Stroke l m b) ∨ ∃ p i, Pin l b p i)
    (age : |t - l.t| ≤ design.τ / 100) :
    Shapes l.track l.epoch (.fan l b) t := by
  rcases h with ⟨_, r⟩ | ⟨_, _, r⟩
  · exact S.slice r rfl age
  · exact .inl ⟨_, _, S.lit r.rail.symm, r.tag, S.same_pt r.rail t,
      S.same_dir r.rail t, (brief_of age (S.rail_step r.rail.symm).2).2⟩

theorem any_stroke (h : l.Ok) : ∃ m b, Stroke l m b := by
  rcases into h with ⟨_, r⟩ | ⟨_, _, r⟩
  · exact ⟨_, _, r⟩
  rcases away h with ⟨_, s⟩ | ⟨_, _, s⟩
  · exact ⟨_, _, s⟩
  have n := S.size _ h.1
  have z := (r.endpt.resolve_right fun k => zero_ne_one k.1).2.1
  have k := (s.endpt.resolve_left fun k => one_ne_zero k.1).2.1
  omega

theorem shapes (h : OnTrack q j c t) : Shapes q j c t := by
  obtain ⟨ok, _, a⟩ := S.track h
  cases h with
  | launch p => exact .inl ⟨_, _, ok, .inl ⟨p, rfl, rfl⟩, rfl, rfl, a⟩
  | arrive p => exact .inl ⟨_, _, ok, .inr ⟨p, rfl, rfl⟩, rfl, rfl, a⟩
  | @bend _ θ l g x y st =>
    subst q j
    have age : |t - l.t| ≤ design.τ / 100 := by
      have f := (S.lens g).leg
      rw [← Real.dist_eq, ← S.span]
      exact (Real.dist_le_of_mem_Icc st.1 ⟨f.lt₁.le, f.lt₂.le⟩).trans f.length_lt.le
    rcases lt_trichotomy t l.t with lt | rfl | gt
    · rw [st.2.2.1 lt]
      exact S.side (into g) age
    · obtain ⟨m, b, r⟩ := S.any_stroke g
      exact S.slice r ((S.flight ok).base.trans (S.flight (S.lit r.rail)).base.symm) age
    · rw [st.2.2.2 gt]
      exact S.side (away g) age

end Sheet

section

omit [Aero]
variable [Cur]
variable {p q : Port} {i j : ℤ}

theorem Tag.visit (h : Tag p i q j) (w : board.NoLoop) :
    Visits q j p.birth i := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact ⟨h.at_birth, ite_eq_left rfl⟩
  · refine ⟨h.at_dst, ?_⟩
    simp [Port.birth, w _ h]

theorem Tag.print (h : Tag p i q j) (w : board.WF)
    {late : Bool} (z : board.Prints p late) :
    Visits q j (.print late) i := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · refine ⟨Board.at_print.mpr z, ?_⟩
    simp [Port.birth, Board.shift_of_print z.2]
  · exact ((h.dst w).regular w |>.2 z.printing).elim

end

variable {p q : ℋ Port} {k : ℋ ℤ} {x : ℋ Addr}

abbrev Trek (p : ℋ Port) (i : ℋ ℤ) (c : ℋ Cast) (t : ℋ ℝ) :=
  Ev (OnTrack p i c t)

/-- On the stem `(o,k)` of track `(p,i)`, including direction. -/
@[mk_iff] structure Reed (p : ℋ Port) (i : ℋ ℤ) (c : ℋ Cast) (t : ℋ ℝ)
    (o : ℋ Port) (k : ℋ ℤ) : Prop where
  light : Light (.stem o k)
  tag : Ev (Tag o k p i)
  pt : Ev (c.pt t = (Cast.stem o k).pt t)
  dir : Ev (c.dir t = (Cast.stem o k).dir t)
  age : Young t (tick k)

derive_ev Reed

/-- On an internal stroke of that track. Only need position, not direction,
so we can include points of a fan at a bend instant. Stroke oriented to
have second lens free (not a pin). -/
@[mk_iff] structure Cut (p : ℋ Port) (i : ℋ ℤ) (c : ℋ Cast) (t : ℋ ℝ)
    (l m : ℋ Lens) (θ : ℋ ℝ) : Prop where
  stroke : Draw l m θ
  free : Ev (Free m)
  label : Ev (l.track = p ∧ l.epoch = i)
  pt : Ev (c.pt t = (Cast.fan l θ).pt t)
  age : Young t l.t
  next : Young t m.t

theorem Trek.here (h : Trek p i c t) : Cast.Here c t where
  ok := by evt [book, h] with b h; exact (b.track h).1
  has := by evt [book, h] with b h; exact (b.track h).2.1

theorem Trek.age (h : Trek p i c t) : Young t c.u := by
  evt [book, h] with b h; exact (b.track h).2.2

theorem Trek.split (h : Trek p i c t) :
    (∃ o j, Reed p i c t o j) ∨ (∃ l m b, Cut p i c t l m b) := by
  have e : Ev (Shapes p i c t) := by
    evt [sheet, h] with S h; exact S.shapes h
  simpa only [reed_iff, cut_iff, Shapes, Ev.and_iff, Ev.or_iff, Ev.exists_iff] using e

theorem Young.compare {u v : ℋ ℝ} (h : Young t u) (g : Young s v)
    (e : t =ₚ s) : Nearby v u := by
  exact half_of_quarter (g.sync h e.symm)

theorem Light.targets {a : ℋ Knot} (f : Light c) (age : Young t c.u) (g : Ripe a)
    (hit : c.pt t =ₚ a.pt) : Hop c.knot a c.z.2 (c.dir a.t) :=
  f.hop_of_hit g (age.compare (Young.refl a.t) (hit.proj 0)) hit

/-! Tracks visiting knots -/

theorem Reed.visit (h : Reed p i c t o j) : Ev (Visits p i o.birth j) := by
  evt [sheet, h.tag] with S h; exact h.visit S.noLoop

omit [Aero] in
theorem Cut.label' (h : Cut p i c t l m θ) : Ev (m.track = p ∧ m.epoch = i) := by
  evt [h.stroke, h.label] with s h
  rw [← s.color.1, ← s.color.2]
  exact h

theorem Trek.lens (h : Trek p i c t) (g : Lit l) (hit : c.pt t =ₚ l.pt) :
    Ev (l.track = p ∧ l.epoch = i) := by
  rcases h.split with ⟨_, _, f⟩ | ⟨_, _, _, f⟩ <;> evrw [f.pt] at hit
  · obtain ⟨_, n⟩ := Hop.stem (f.light.targets f.age g.ripe hit) f.light
    evt [board_wf, f.tag, n] with w u n; exact n.tag.unique u w
  · have e := Hop.lenses (f.stroke.pair.light.targets f.age g.ripe hit)
    evt [e, f.label] with e r; rw [← e.1, ← e.2]; exact r

theorem Trek.gate (h : Trek p i c t) (g : Gate x) (hit : c.pt t =ₚ gatePt x k) :
    Ev (Visits p i (.gate x) k) := by
  rcases h.split with ⟨_, _, f⟩ | ⟨_, _, _, f⟩ <;> evrw [f.pt] at hit
  · have e := Hop.gates (f.light.targets f.age (g.ripe k) hit)
    evt [e.1, f.visit] with r v; rw [← r.1, ← r.2]; exact v
  · have r := f.stroke.pair
    evrw [r.pt t] at hit
    exfalso
    exact Hop.lock (r.symm.light.targets f.next (g.ripe k) hit).symm (Ev.all trivial) f.free

/-!
## Stroke encounters

The polygon tangent test on fixed rays (`Draw.encounter`) was phrased
within a window. Extend here by periodicity. Once a stroke encounters
an independent ray, the encounter is necessarily at the stroke's
first lens, so the test for hitting a knot applies.
-/

omit [Aero] in
theorem Draw.shift (h : Draw l m θ) (j : ℋ ℤ) :
    Draw (l.shift j) (m.shift j) θ := by
  evt [h]
  refine ⟨h.start, h.stop, ?_⟩
  rcases h.step with ⟨e, g⟩ | ⟨e, g⟩
  · rw [g]; exact .inl ⟨e, rfl⟩
  · rw [g]; exact .inr ⟨e, rfl⟩

theorem Cut.strike (h : Cut p i c t l m θ) (g : Light d)
    (near : Nearby l.t d.u) (hit : c.pt t =ₚ d.pt s)
    (still : ∀ j : ℋ ℤ, Ev (Window (d.shift j).u) → Still (m.shift j) (d.shift j)) :
    c.pt t =ₚ l.pt := by
  have f := h.stroke.pair.light
  evrw [h.pt] at hit
  obtain ⟨j, x, y⟩ := f.window g near
  have tl := h.stroke.start.copy_time j
  have skew : t =ₚ s := hit.proj 0
  have time : t + mark j =ₚ (l.shift j).t := by
    refine (h.stroke.shift j).encounter x ?_ h.free (still j y) ?_
    · evt [tl, h.age] with e a
      rw [e, add_sub_add_right_eq_sub]
      exact a.within
    · change ((Cast.fan l θ).shift j).pt _ =ₚ _
      evrw [f.shift_pt t j, g.shift_pt t j]
      exact (hit.trans (g.glide skew.symm)).add .refl
  evrw [tl] at time
  have tiny := time.tiny
  simp only [add_sub_add_right_eq_sub] at tiny
  evrw [h.pt]
  exact (f.glide tiny.upTo).trans (.of_eq f.base)

theorem color_apart (a : Lit l) (b : Lit m)
    (h : Ev (l.track = p ∧ l.epoch = i)) (g : Ev (m.track = q ∧ m.epoch = j))
    (ne : Ev ((p, i) ≠ (q, j))) (e : Nearby m.t l.t) :
    Ev (Apart l m) := by
  evt [sheet, a, b, h, g, ne, e.symm] with S a b h g ne e
  by_contra n
  have f := (S.neighbors a b e n).color
  rw [h.1, h.2, g.1, g.2] at f
  exact ne (Prod.mk.injEq .. ▸ f)

theorem Cut.track (h : Cut p i c t l m θ) (g : Trek q j d s)
    (ne : Ev ((p, i) ≠ (q, j))) (hit : c.pt t =ₚ d.pt s) : False := by
  have skew : t =ₚ s := hit.proj 0
  have strike : c.pt t =ₚ l.pt := by
    rcases g.split with ⟨_, _, r⟩ | ⟨_, _, _, f⟩
    · evrw [r.pt] at hit
      exact h.strike r.light (r.age.compare h.age skew.symm) hit fun j w =>
        (r.light.shift j).still w (Ev.all rfl) (Ev.all fun _ _ => rfl)
    · have a := color_apart h.stroke.stop f.stroke.start h.label' f.label ne
        (h.next.compare f.age skew)
      have b := color_apart h.stroke.stop f.stroke.stop h.label' f.label' ne
        (h.next.compare f.next skew)
      evrw [f.pt] at hit
      exact h.strike f.stroke.pair.light (f.age.compare h.age skew.symm) hit fun j =>
        (f.stroke.shift j).still a b
  have f := g.lens h.stroke.start (hit.symm.trans strike)
  apply Ev.const_iff.mp
  evt [f, h.label, ne] with f r n
  apply n
  rw [← r.1, ← r.2, f.1, f.2]

theorem Cut.probe (h : Cut p i c t l m θ)
    (g : Light (.probe x j)) (near : Nearby l.t (tick j))
    (hit : c.pt t =ₚ (Cast.probe x j).pt s) : False := by
  have strike := h.strike g near hit fun j w =>
    (g.shift j).still w (Ev.all rfl) (Ev.all fun _ _ => rfl)
  exact Hop.no_probe (g.hop_of_hit h.stroke.start.ripe near (hit.symm.trans strike)) g

theorem Trek.reed (h : Trek p i c t) (g : Trek q j d s)
    (ne : Ev ((p, i) ≠ (q, j))) (hit : c.pt t =ₚ d.pt s) :
    ∃ o k, Reed p i c t o k := by
  apply h.split.resolve_right
  rintro ⟨_, _, _, f⟩; exact f.track g ne hit

/-! ## Stem intersections by seat spacing -/

theorem Young.test (h : Young t (tick i)) :
    Ev (|t - mark i - gateTime| ≤ design.τ / 2) := by
  evt [h]
  rw [← sub_add_eq_sub_sub_swap]
  exact h.trans (div_le_div_of_nonneg_left tau_pos.le (by norm_num) (by norm_num))

theorem seat_overlap (g : Light d) (e : Ev (d.u = tick i))
    (hit : (Cast.stem p i).pt t =ₚ d.pt s) :
    ¬ K.Lo 0 ((flow stationI 0 gateTime (t - mark i) (gateZ p)).1 -
      (flow stationI 0 gateTime (t - mark i) d.z).1) := by
  have z : t =ₚ s := hit.proj 0
  have a := (hit.trans (g.glide z.symm)).tail
  simp only [Cast.pt, event, X.tail_cons, Cast.pose] at a
  have f : Ev (flow stationI 0 gateTime (t - mark i) = flow stationI 0 (tick i) t) := by
    evt [desk] with D
    conv_lhs => rw [← flow_periodic (D.period i)]
    rw [sub_add_cancel, tick]
  evrw [e] at a
  evrw [f]
  exact a.deny

omit [Aero] in
theorem exact_age (h : ¬ K.Lo 0 (t - mark i - s)) : t =ₚ s + mark i := by
  simp only [UpTo, dist_eq_norm, sub_add_eq_sub_sub_swap]
  exact fun g => h g.of_norm

namespace Reed

variable (h : Reed p i c t o k)
include h

theorem print {late : ℋ Bool} (g : Ev (board.Prints o late)) :
    Ev (Visits p i (.print late) k) := by
  evt [board_wf, h.tag, g] with w h g; exact h.print w g

theorem birth (e : t =ₚ tick k) : c.pt t =ₚ nominal o.birth k := by
  evrw [h.pt]; exact (h.light.glide e).trans (.of_eq h.light.base)

theorem distinct (g : Reed q j d s o' k) (ne : Ev ((p, i) ≠ (q, j))) :
    Ev (o ≠ o') := by
  evt [board_wf, h.tag, g.tag, ne] with w h g n
  intro e; rw [e] at h
  obtain ⟨a, b⟩ := h.unique g w
  exact n (by rw [a, b])

theorem angle (g : Reed q j d s o' k) (ne : Ev ((p, i) ≠ (q, j))) (hit : c.pt t =ₚ d.pt s) :
    ¬ c.dir t =ₚ d.dir s := by
  evrw [h.pt, g.pt] at hit
  evrw [h.dir, g.dir]
  intro z
  have u := h.light.hop_of_align g.light (Nearby.of .refl) h.age.span hit z
  obtain ⟨k, z₁⟩ := Hop.gates u
  exact (Ev.not_iff.mp (h.distinct g ne)) (stem_angle h.light g.light (Ev.and_iff.mp k).1 z₁)

theorem meet (g : Reed q j d s o' k) (ne : Ev ((p, i) ≠ (q, j)))
    (hit : c.pt t =ₚ d.pt s) :
    ∃ v : ℋ Vertex, Ev (Visits p i v k ∧ Visits q j v k) ∧ c.pt t =ₚ nominal v k := by
  evrw [h.pt, g.pt] at hit
  have m := seat_overlap g.light (Ev.all rfl) hit
  rcases Seated.stem_meet h.light g.light (h.distinct g ne) h.age.test
      m with ⟨a, b⟩ | ⟨late, a, b⟩
  · refine ⟨o.birth, h.visit.and ?_, h.birth (exact_age b)⟩
    evt [a, g.visit] with e v; rw [Port.birth, e]; exact v
  · obtain ⟨x, y⟩ := Ev.and_iff.mp a
    refine ⟨.print late, (h.print x).and (g.print y), ?_⟩
    evrw [h.pt]
    refine (h.light.glide (exact_age b)).trans (.of_eq ?_)
    evt [x, book] with x B
    exact (B.arrival x k).hit

theorem probe (g : Light (.probe x k)) (hit : c.pt t =ₚ (Cast.probe x k).pt s) :
    K.Lo 0 (dist (c.dir t) ((Cast.probe x k).dir s)) ∧
    Ev (Visits p i (.gate x) k) ∧ c.pt t =ₚ nominal (.gate x) k := by
  evrw [h.pt] at hit
  have m := seat_overlap g (Ev.all rfl) hit
  obtain ⟨a, b⟩ := Seated.probe_meet h.light g h.age.test m
  constructor
  · evrw [h.dir]
    apply Classical.byContradiction
    intro z
    have u := h.light.hop_of_align g (Nearby.of .refl) h.age.span hit z
    exact probe_angle h.light g a (Hop.gates u).2
  · evrw [← a]; exact ⟨h.visit, h.birth (exact_age b)⟩

end Reed

theorem Trek.meet (h : Trek p i c t) (g : Trek q j d s)
    (ne : Ev ((p, i) ≠ (q, j))) (hit : c.pt t =ₚ d.pt s) :
    K.Lo 0 (dist (c.dir t) (d.dir s)) ∧
    ∃ (v : ℋ Vertex) (k : ℋ ℤ), Ev (Visits p i v k ∧ Visits q j v k) ∧
      c.pt t =ₚ nominal v k := by
  obtain ⟨o, k, r⟩ := h.reed g ne hit
  obtain ⟨o', k', r'⟩ := g.reed h (ne.mono fun e => e.symm) hit.symm
  evrw [(r.age.compare r'.age (hit.proj 0)).tick] at r'
  obtain ⟨v, a, b⟩ := r.meet r' ne hit
  exact ⟨Classical.byContradiction (r.angle r' ne hit), v, k, a, b⟩

theorem Young.nearby {u v : ℋ ℝ} (h : Young t u) (g : Young t s)
    (e : Ev (|s - v| ≤ Δ / 4)) : Nearby u v := by
  evt [h, g, e]
  exact (chain (chain (rev h) g) e).trans (by linarith only [huge, Δ_pos])

theorem Trek.probe (h : Trek p i c t) (g : Cast.Live (.probe x k) s)
    (hit : c.pt t =ₚ (Cast.probe x k).pt s) :
    K.Lo 0 (dist (c.dir t) ((Cast.probe x k).dir s)) ∧
    Ev (Visits p i (.gate x) k) ∧ c.pt t =ₚ nominal (.gate x) k := by
  have near := depth_law.meet ((live h.here).mpr h.age.span) g hit
  change Ev (|c.u - tick k| ≤ Δ / 4) at near
  have b := light g.toHere
  rcases h.split with ⟨_, _, r⟩ | ⟨_, _, _, f⟩
  · evrw [(r.age.nearby h.age near).tick] at r
    exact r.probe b hit
  · exact (f.probe b (f.age.nearby h.age near) hit).elim

/-! ## Print vertices -/

omit [Aero] in
theorem on_tag [Cur] {p o : Port} {i k : ℤ} {t : ℝ}
    (h : OnTrack p i (.stem o k) t) : Tag o k p i := by
  cases h with
  | launch r => exact .inl ⟨r, rfl, rfl⟩
  | arrive r => exact .inr ⟨r, rfl, rfl⟩

variable {a : ℋ Knot} {z : ℋ Bool}

theorem stamp_diff {w : ℋ Bool} (e : stampTime z i =ₚ stampTime w j) :
    Ev (z = w ∧ i = j) := by
  have f := (stamp_anchor z i).anchored (stamp_anchor w j) (Nearby.of e)
  refine Ev.and_iff.mpr ⟨?_, f⟩
  evrw [f] at e
  by_contra n
  obtain ⟨C, p, g⟩ := Aero.ink
  have k : Ev (|stampTime z j - stampTime w j| = cluster ^ 2) := by
    evt [g, Ev.not_iff.mpr n] with g ne
    rw [stampTime, stampTime, add_sub_add_right_eq_sub]
    revert ne
    cases z <;> cases w <;> simp [g.offset]
  apply e
  simp only [Real.dist_eq]
  evrw [k]
  simpa only [zero_mul] using cluster_mag.lo.pow 2

theorem axis_move {x : ℋ (X 4)} (e : x =ₚ nominal (.print z) i) :
    x 0 =ₚ stampTime z i ∧ x =ₚ axis (x 0) := by
  have a := e.trans (.of_eq (print_axis.mono fun k => k z i))
  have b := a.proj 0
  simp only [axis_time] at b
  exact ⟨b, a.trans (axis_close b.symm)⟩

theorem knot_axis (h : Ripe a) (e : a.pt =ₚ nominal (.print z) i) : False :=
  ((h.level.awake).mpr (Young.refl a.t).span) (axis_move e).2

omit [Aero] [Epoch] in
theorem vertices (v : ℋ Vertex) :
    (∃ x : ℋ Addr, Ev (v = .gate x)) ∨ (∃ z : ℋ Bool, Ev (v = .print z)) := by
  suffices k : Ev ((∃ x, v = .gate x) ∨ (∃ z, v = .print z)) by
    simpa only [Ev.or_iff, Ev.exists_iff] using k
  evt []
  cases v
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem vertex_spacing {v w : ℋ Vertex}
    (h : Ev (board.HasVertex v)) (g : Ev (board.HasVertex w))
    (e : nominal v i =ₚ nominal w j) :
    Ev (v = w ∧ i = j) := by
  revert h g e
  rcases vertices v with ⟨x, a⟩ | ⟨x, a⟩ <;>
    rcases vertices w with ⟨y, b⟩ | ⟨y, b⟩ <;> evrw [a, b] <;> intro h g e
  · have f := Gate.spacing (x := x) (y := y) h g (i := i) (j := j) e
    evt [f]; obtain ⟨k, l⟩ := Knot.gate.inj f
    exact ⟨congrArg _ k, l⟩
  · exact (knot_axis (a := (.gate x i)) h e).elim
  · exact (knot_axis (a := (.gate y j)) g e.symm).elim
  · have a := (axis_move e).1
    evt [stamp_diff (z := x) (i := i) a] with f
    exact ⟨congrArg _ f.1, f.2⟩

theorem Trek.visit {v : ℋ Vertex} (h : Trek p i c t)
    (g : Ev (board.HasVertex v)) (e : c.pt t =ₚ nominal v j) :
    Ev (Visits p i v j) := by
  revert g e
  rcases vertices v with ⟨x, a⟩ | ⟨z, a⟩ <;> evrw [a] <;> intro g e
  · exact h.gate (x := x) g e
  obtain ⟨u, d⟩ := axis_move e
  have pr : Ev c.Printing := by
    by_contra n
    exact ((level h.here (Ev.not_iff.mpr n)).awake.mpr h.age.span) d
  obtain ⟨_, _, _, r⟩ := print_case pr
  have k := stamp_diff (u.symm.trans (r.near_time h.here d))
  evt [k, h, r.stem, r.prints, board_wf] with k h eq f w
  rw [k.1, k.2]
  rw [eq] at h
  exact (on_tag h).print w f

public theorem traffic : Traffic where
  vertex := vertex_spacing
  visit := Trek.visit
  lens := Trek.lens
  meet := Trek.meet
  probe := Trek.probe

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

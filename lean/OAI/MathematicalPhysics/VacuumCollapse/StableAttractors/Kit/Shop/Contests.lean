module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Altitude
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Swivel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Ruling tests

Using Swivel to motion-test meetings against a ruling ray.

* `Contest.spin`: play arbitrary angular motion of the ruler
  (comparison pole fixed to first order), in the language `Can` of
  the lottery.
* `label_test`: no coincidence of angular labels.
* `Meeting.freeze`: when varying the ruler against an opponent
  stationary to first order, the time variation between meeting
  witnesses is zero to first order (assuming contact-form and ray
  estimates and distinct directions at meeting).
* `Clash.late`: early-time exclusion for inner meetings,
  including live backward tails where we need
  to see angular variations at their original scale
  through the radial shrinking.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped EvRW VDom

open Ep Ray

/-! ## Variations against another cast -/

variable [Epoch] [Aero]

/-- A potential opponent for a ruling clearance test,
with launches at most half a period apart and in the test window. -/
structure Matchup (l : ℋ Lens) (c : ℋ Cast) : Prop where
  lens : Lit l
  other : Light c
  win : Ev (Window l.t)
  win' : Ev (Window c.u)
  near : Nearby l.t c.u
  ne : Ev (c ≠ .rule l)

/-- Distinct origins: we can vary the ruler's pole
while keeping the opponent's fixed to first order. -/
structure Contest (l : ℋ Lens) (c : ℋ Cast) : Prop extends Matchup l c where
  knots : Ev (c.knot ≠ .bend l)

variable {l k : ℋ Lens} {c : ℋ Cast} {d : ℋ Dice} {n : ℕ}
  {p q : ℋ (X 3)} {t : ℋ ℝ} {s : Step}

theorem matchup (h : Lit l) (g : Light c) (n : Ev (c ≠ .rule l)) (e : Nearby l.t c.u) :
    ∃ j : ℋ ℤ, Matchup (l.shift j) (c.shift j) := by
  obtain ⟨j, x, y⟩ := h.light.window g e
  refine ⟨j, h, g.shift j, x, y, ?_, shift_ne n j⟩
  evrw [h.copy_time j, g.copy_time j]
  simpa only [Nearby, add_sub_add_right_eq_sub] using e

omit [Aero] in
theorem Matchup.race (h : Matchup l (.rule k)) : Contest l (.rule k) :=
  ⟨h, h.ne.mono fun n e => n (congrArg _ (Knot.bend.inj e))⟩

-- Bend indices distinct even modulo copies: use the half-period restriction.

omit [Aero] in
theorem Contest.fresh (h : Contest l c) (e : Ev (c.knot = .bend k)) :
    Ev (Fresh l k) := by
  evt [e, h.near, h.knots] with e r ne
  rw [e] at ne
  rw [Cast.u, e] at r
  intro tr ix
  have eq : l = k := same_copy tr ix (r.trans_lt (half_lt_self Δ_pos))
  exact ne (congrArg _ eq.symm)

structure Allowed (l : ℋ Lens) (p : ℋ (X 3)) : Prop where
  aim : Aim p
  cone : Ev (design.Admits l.pt p)

theorem Swung.admissible (hd : Swung d) (h : Lit l) : Allowed l (pivot d l) := by
  refine ⟨hd.unit h, ?_⟩
  have g := h.runs hd.fair
  evt [tube, hd.lens h, g.region, g.short] with T a r f
  right
  change design.Rule (eye l.leg) _
  rw [← a.1]
  exact subset_closure ⟨r, T.ok.rulings.smul r f.ruling
    (inv_pos.mpr (len_pos.mpr f.toOk.live.ruling_ne))⟩

theorem Lit.cone_sep (h : Lit l) (g : Allowed l p) :
    Ev (Passage.Separation station.wideZoom design l.t l.z.1 p l.z.2) := by
  evt [tube, h.unit, g.aim, h.light.admits (rule_np l), g.cone] with T a b c d
  exact T.sep _ _ _ _ b a d c

def parm : Cast → ℝ
  | .fan _ θ => θ
  | _ => 0

omit [Epoch] [Aero] in
theorem bend_split (e : Ev (c.knot = .bend k)) :
    Ev (c = .rule k) ∨ Ev (c = .fan k (parm c)) := by
  apply Ev.or_iff.mp
  evt [e]
  revert e
  cases c <;> intro e <;> cases e
  · exact .inr rfl
  · exact .inl rfl

/-- Same origin (necessarily a fan at that lens; can use sky separation directly),
or an actual contest. -/
theorem Matchup.split (h : Matchup l c) :
    (∃ θ : ℋ ℝ, Ev (c = .fan l θ) ∧ Allowed l (Cast.fan l θ).z.2 ∧
      ¬ (Cast.fan l θ).z.2 - l.z.2 ≺ₚ 1) ∨ Contest l c := by
  by_cases e : Ev (c.knot = .bend l)
  · left
    rcases bend_split e with eq | eq
    · exact (Ev.not_iff.mp h.ne eq).elim
    have g : Light (.fan l (parm c)) := by evrw [← eq]; exact h.other
    have np : Plain (.fan l (parm c)) := by
      evt []; rintro ⟨_, _, he, _⟩; cases he
    refine ⟨_, eq, ⟨g.aim, g.admits np⟩, fun d => ?_⟩
    evrw [← eq] at d
    exact Ev.not_iff.mp h.ne (h.lens.diff_rule h.other e d.flip.upTo)
  · exact .inr ⟨h, Ev.not_iff.mpr e⟩

omit [Aero] in
theorem Light.parm_bound (h : Light c) : parm c ≲ₒ 1 := by
  apply Gauge.Dom.of_le
  evt [h]
  revert h
  rw [Real.norm_eq_abs, abs_one]
  cases c with
  | fan => intro h; exact le_trans (abs_of_nonneg h.2.1).le h.2.2
  | _ => simp [parm]

def angle [Cur] (d : Dice) (c : Cast) (θ : ℝ) : X 3 :=
  (launch d (tune c θ)).2

/-- Comparing launch directions in two witnesses:
focal motion `u`, opponent stationary to first order. -/
structure Tilt (l : ℋ Lens) (c : ℋ Cast) (s : Step) (u p q : ℋ (X 3)) : Prop where
  focal : Move s l.z.2 p u
  admissible : Allowed l p
  still : q - c.z.2 ≺ₚ s.h

/-- Play an arbitrary desired variation of the ruler while keeping
the opponent's pole (if any) fixed to first order.
Hence its launch direction stays fixed to first order as well (for
a fan opponent, provided its nuisance is also stationary). -/
theorem Contest.spin {f : ℋ (X n → X 3)} (h : Contest l c) (w : Wish l f) :
    Can n (fun t => Swung t.d ∧ ∀ θ : ℋ ℝ, θ - parm c ≺ₚ t.s.h →
      Tilt l c t.s (f t.v) (pivot t.d l) (angle t.d c θ)) := by
  rcases knot_cases c.knot with ⟨_, _, e⟩ | ⟨k, e⟩
  · obtain ⟨_, hr, a⟩ := tweak_one h.lens w
    refine hr.spin.mono ?_
    rintro t ⟨hd, move⟩
    refine ⟨hd, fun θ _ =>
      ⟨move h.lens a, hd.admissible h.lens, Strict.of_eq ?_ t.s.ne⟩⟩
    evt [e]
    revert e
    cases c with
    | stem | probe => intro; rfl
    | fan | rule => intro e; cases e
  · have g : Lit k := by
      have r := h.other.ripe
      evrw [e] at r
      exact r
    obtain ⟨_, hr, a, b⟩ := tweak_two h.lens g (h.fresh e) w (Wish.zero k)
    refine hr.spin.mono ?_
    rintro t ⟨hd, move⟩
    refine ⟨hd, fun θ dt => ⟨move h.lens a, hd.admissible h.lens, ?_⟩⟩
    have still := (move g b).stop
    rcases bend_split e with eq | eq <;> evrw [eq]
    · exact still
    · exact hd.fan_still g h.other.parm_bound still dt

/-! ## The inputs to the ruling tests

Here we rewrite both label and position errors of `Workshop` in terms
of launch directions. The variations of our choice preserve launch
events exactly, so only the directions are moving.
-/

open Cyl

section

variable [Cur]

def wave (i : Side) (c : Cast) (p : X 3) (t : ℝ) :=
  through station.wide i c.u t (c.z.1, p)

def spot (i : Side) (c : Cast) (p : X 3) (t : ℝ) :=
  event t (wave i c p t)

def tag (c : Cast) (p : X 3) :=
  Passage.yLabel station.wideZoom c.u c.u (c.z.1, p)

end

omit [Aero] in
theorem roll_angle [Cur] (c : Cast) :
    angle roll c (parm c) = c.z.2 := by
  rw [angle, roll_launch]
  cases c <;> rfl

-- First 'tune' puts the opponent into the test index set; second
-- 'tune' is part of evaluating the test error.

theorem Swung.enemy (hd : Swung d) (g : Light c) (θ : ℋ ℝ) :
    Ev (date d (tune (tune c 0) θ).knot = c.u ∧
      launch d (tune (tune c 0) θ) = (c.z.1, angle d c θ)) := by
  evt [hd.loc_eq g.ripe, g.launch] with e x
  rw [show tune (tune c 0) θ = tune c θ by cases c <;> rfl,
    show (tune c θ).knot = c.knot by cases c <;> rfl]
  refine ⟨congrArg (· 0) e, Prod.ext ?_ rfl⟩
  rw [x, ← e]
  cases c <;> rfl

theorem Swung.focal (hd : Swung d) (h : Lit l) :
    Ev (date d (Cast.rule l).knot = l.t ∧
      launch d (.rule l) = (l.z.1, pivot d l)) :=
  hd.enemy h.light 0

theorem Contest.index (h : Contest l c) :
    Ev (Cast.rule l ∈ casts) ∧ Ev (tune c 0 ∈ casts) :=
  ⟨tune_zero_mem (.rule l) h.lens.light h.win, tune_zero_mem c h.other h.win'⟩

theorem Contest.spot_test (i : Side) (h : Contest l c) (hd : Swung d) (t θ : ℋ ℝ) :
    Ev (errSpot i (.rule l) (tune (tune c 0) θ) d t =
      spot i (.rule l) (pivot d l) t - spot i c (angle d c θ) t) := by
  evt [hd.focal h.lens, hd.enemy h.other θ] with a b
  rw [errSpot, picture, picture, a.1, b.1, a.2, b.2]
  rfl

theorem Contest.tag_test (h : Contest l c) (hd : Swung d) (θ : ℋ ℝ) :
    Ev (errDeep (.rule l) (tune c 0) d θ =
      tag (.rule l) (pivot d l) - dial slow (l.t - c.u) (tag c (angle d c θ))) := by
  evt [hd.focal h.lens, hd.enemy h.other θ] with a b
  simp only [errDeep, label, a, b, adil_eq]
  rfl

omit [Epoch] [Aero] in
theorem play_coord (i : Fin n) : Play (fun v : X n => v i) where
  linear := Ev.all ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  bound _ b := proj_dom b _

/-! ## The label test

A label of a ruling remembers its launch direction, in a quantitatively
stable way across the whole allowed competitor cone at the same launch event.
Vary both angular coordinates against the one nuisance coordinate of the
enemy sweep.
-/

theorem Lit.remember (h : Lit l) (g : Allowed l p) :
    p - l.z.2 ≲ₚ ‖tag (.rule l) p - (Cast.rule l).y‖ := by
  refine Gauge.Dom.of_ordinary ⟨design.B, ?_⟩
  evt [h.cone_sep g] with k
  rw [abs_norm, ← dist_eq_norm, ← dist_eq_norm]
  exact k.limit

theorem Light.tag_still (h : Light c) (np : Plain c) (w : Ev (Window c.u))
    (dq : q - c.z.2 ≺ₚ s.h) :
    tag c q - c.y ≺ₚ s.h := by
  obtain ⟨u, z, cu, cz, r, b⟩ := h.base_limit np w
  have j : JetNear 1 station.wideZoom.aim flatStation.wideZoom.aim (u, u, z) := by
    intro y cy
    exact (Aero.follows 0).label (by simpa [Wedge.Zoom.offset] using cy) r b
  have d : ((c.u, c.u, c.z.1, q) - (c.u, c.u, c.z)) ≺ₚ s.h :=
    (s.same _).prod ((s.same _).prod ((s.same _).prod dq))
  have a : Cv (c.u, c.u, c.z) (u, u, z) := cu.prodMk_nhds (cu.prodMk_nhds cz)
  have lip := j.lip a (cv_offset a (d.trans s.tiny.bound))
  have e := d.norm.smaller lip.of_ordinary
  exact e.fst.tail

theorem Matchup.no_label (h : Matchup l c) (np : Plain c)
    (hit : (Cast.rule l).y =ₚ dial slow (l.t - c.u) c.y) : False := by
  rcases h.split with ⟨θ, eq, ok, n⟩ | g
  · evrw [eq] at hit
    change _ =ₚ dial slow (l.t - l.t) _ at hit
    simp only [sub_self, dial_zero] at hit
    exact n (hit.symm.tiny.norm.smaller (h.lens.remember ok))
  -- Vary two angles, replaying the match of labels.
  obtain ⟨_, w, two⟩ := h.lens.two play_self
  have e := g.tag_test swung (parm c)
  simp only [roll_angle, pivot_roll] at e
  obtain ⟨a, θ, ⟨hd, tilt⟩, m, base, new⟩ :=
    (Test.ticket lucky.deep g.index.1 g.index.2).run (g.spin w)
      h.other.parm_bound.of_ordinary (hit.tiny.congr (e.mono Eq.symm)) Play.zero
  specialize tilt θ m.stop
  -- Opponent's label hasn't moved to first order; hence neither
  -- has the ruler's. This forces both variations to vanish.
  have dy := h.other.tag_still np h.win' tilt.still
  have fund := span_fund h.near.span slow
  have dd := dy.norm.smaller fund.diff
  have dx := (new.congr (g.tag_test hd θ)).join (dd.join (base.congr e).flip)
  have dp := dx.norm.smaller (h.lens.remember tilt.admissible)
  exact a.absurd (two _ (tilt.focal.zero_iff.mpr dp))

/-- Angular labels (in common zoom) are separate for rulers
against other non-printing casts. -/
theorem label_test
    (h : Lit l) (g : Light c) (np : Plain c) (n : Ev (c ≠ .rule l))
    (e : (Cast.rule l).y =ₚ dial slow (l.t - c.u) c.y) : False := by
  have a := h.light
  have r := rapid_slow.ages (t := c.u) e (.of_eq (Ev.all (by simp))) (a.label (rule_np l))
    (g.label np)
  have u : Nearby l.t c.u := r.mono fun d => d.le.trans (by linarith only [Δ_pos])
  obtain ⟨j, z⟩ := matchup h g n u
  have shift {c : ℋ Cast} (h : Light c) (p : Plain c) :
      Ev ((c.shift j).y = c.y) := by
    evt [h.echo j, p] with k p; exact k.y p
  apply z.no_label (np.shift j)
  change ((Cast.rule l).shift j).y =ₚ _
  evrw [shift a (rule_np l), shift g np, h.copy_time j, g.copy_time j]
  simpa only [add_sub_add_right_eq_sub] using e

/-! ## The annihilation calculation, in either chart -/

section

variable [Cur]

def compass (i : Side) (c : Cast) (p : X 3) (t : ℝ) :=
  face (wave i c p t).2

def here (i : Side) (c : Cast) (t : ℝ) :=
  spot i c c.z.2 t

def toward (i : Side) (c : Cast) (t : ℝ) :=
  compass i c c.z.2 t

def velAt (i : Side) (c : Cast) (t : ℝ) :=
  tangent (station.wide i) (here i c t) (toward i c t)

def covAt (i : Side) (c : Cast) (t : ℝ) :=
  coat (station.wide i) (here i c t) (toward i c t)

end

structure Raylet (i : Side) (c : ℋ Cast) (t : ℋ ℝ) (p : ℋ (X 3)) : Prop where
  lip : spot i c p t - here i c t ≲ₚ ‖p - c.z.2‖
  aim : Aim (compass i c p t)
  dir : compass i c p t =ₚ toward i c t
  along (t' : ℋ ℝ) :
    Ev (land (station.wide i) (spot i c p t) (compass i c p t) t' = spot i c p t')

/-- Wavefront at t: control for rays starting in nearby directions.
We're using (normalized) directions at t. -/
def Front (i : Side) (c : ℋ Cast) (t : ℋ ℝ) :=
  ∀ ⦃p : ℋ (X 3)⦄, p =ₚ c.z.2 → Raylet i c t p

def Contact (i : Side) (c : ℋ Cast) (t : ℋ ℝ) :=
  ∀ ⦃s : Step⦄ ⦃p u : ℋ (X 3)⦄, Move s c.z.2 p u →
    covAt i c t ⬝ᵥ (spot i c p t - here i c t) ≺ₚ s.h

theorem side_reg (i : Side) : Reg (station.wide i) := StationBounds.wide_regular _

variable {i : Side} {t' : ℋ ℝ}

namespace Front

variable (h : Front i c t)
include h

omit [Aero] in
theorem faces : Aim (toward i c t) := (h .refl).aim

theorem vel : velAt i c t ≲ₚ 1 :=
  ((side_reg i).tangent_bound _ h.faces.shell).of_ordinary

theorem cov : covAt i c t ≲ₚ 1 :=
  ((side_reg i).coat_bound _ h.faces.shell).of_ordinary

theorem drift (hp : p =ₚ c.z.2) (dt : t' - t ≲ₚ s.h) :
    spot i c p t' - spot i c p t - (t' - t) • velAt i c t ≺ₚ s.h := by
  have k := h hp
  have a := (side_reg i).drift k.aim h.faces (hp.tiny.norm.smaller k.lip)
    k.dir.tiny s.tiny s.ne (t := t') dt
  evrw [k.along t'] at a
  exact a

theorem transverse {a : ℋ Cast} (g : Front i a t)
    (e : here i c t =ₚ here i a t) (n : ¬ toward i c t =ₚ toward i a t) :
    (1 : ℋ ℝ) ≲ₚ (covAt i c t ⬝ᵥ (velAt i a t - velAt i c t)) := by
  have null : Ev (covAt i c t ⬝ᵥ velAt i c t = 0) :=
    (side_reg i).null _ h.faces.shell
  simp only [dotProduct_sub]
  evrw [null]
  simp only [sub_zero]
  have lo := (side_reg i).transverse (P := K.g) (here i a t) h.faces g.faces (by vdom [n])
  have d := (side_reg i).coat_strict h.faces.shell h.faces.shell e.tiny .refl₁
  exact dot_stable d g.vel lo

end Front

variable {u : ℋ (X 3)} {v : ℋ ℝ}

structure Meeting (i : Side) (l : ℋ Lens) (c : ℋ Cast) (t : ℋ ℝ) : Prop where
  focal : Front i (.rule l) t
  contact : Contact i (.rule l) t
  opponent : Front i c t
  hit : here i (.rule l) t =ₚ here i c t
  angle : ¬ toward i (.rule l) t =ₚ toward i c t

/-- Compare two meeting witnesses (meeting errors little-oh in power
of the step size). Same launch events; directions varying, but the
opponent's stationary to first order. Then time doesn't move
to first order, nor the focal position even evaluated at fixed time.

Indeed, compare the two displacements: the fixed-time change in
focal position must be given by time shift times *difference* of
velocities. Pair with the focal covector. By contact the pairing
vanishes, so by transversality the time shift is zero (all to
first order). -/
theorem Meeting.freeze (z : Meeting i l c t)
    (r : Tilt l c s u p q) (time : Move s t t' v)
    (base : here i (.rule l) t - here i c t ≺ₚ s.h)
    (next : spot i (.rule l) p t' - spot i c q t' ≺ₚ s.h) :
    v ≺ₚ 1 ∧ spot i (.rule l) p t - here i (.rule l) t ≺ₚ s.h := by
  have h := z.focal
  have g := z.opponent
  have dt := time.bound
  have dp : p =ₚ (Cast.rule l).z.2 := r.focal.close.symm
  have dq : q =ₚ c.z.2 := upTo_iff.mpr (r.still.trans s.tiny.bound)
  have cost := r.still.norm.smaller (g dq).lip
  have along : spot i (.rule l) p t - here i (.rule l) t
      - (t' - t) • (velAt i c t - velAt i (.rule l) t) ≺ₚ s.h := by
    have rel := (g.drift dq dt).sub (h.drift dp dt)
    refine ((rel.add next).add (cost.join base.flip)).congr ?_
    evt []
    rw [smul_sub]
    abel
  have lo := h.transverse g z.hit z.angle
  have tiny := kill_coeff h.cov (z.contact r.focal) along lo
  have dx := along.add (tiny.smul (g.vel.sub h.vel))
  exact ⟨time.zero_iff.mpr tiny, dx.congr (Ev.all (sub_add_cancel ..))⟩

/-! ## Early (or backward), on the inner chart -/

theorem inner_front (g : Light c) (b : Span K.g c.u t) :
    Front .inner c t ∧ Contact .inner c t := by
  let x : ℋ (X 4) := event c.u c.z
  have hp := g.aim.shell
  have span : Span K.g (x 0) t := b
  -- Rewrite as ray estimates.
  have S [Cur] : spot .inner = (fun c => land stationI (event c.u c.z)) := rfl
  have A [Cur] : compass .inner = (fun c => bearing stationI (event c.u c.z)) := rfl
  constructor
  · intro p e
    have q := hp.near e.tiny.ord
    constructor <;> simp only [here, toward, S, A]
    · exact reg.land_lip hp q span (by vdom) .self_norm (by vdom)
    · exact reg.aim x q t
    · exact (reg.bearing_close hp span .refl e.symm .refl).symm
    · exact reg.continue_land x q t
  · intro s p u m
    simp only [covAt, here, toward, S, A]
    exact annihilate reg span hp (s.same x) m.bound (s.same t).bound

/-- An early position remembers the direction (also on the whole
allowed competitor cone at this launch), including far back
as long as we're still live. -/
theorem Lit.remember_early (h : Lit l) (span : Span K.g l.t t)
    (early : Ev (t - l.t ≤ design.τ)) (away : ¬ t =ₚ l.t)
    (g : Allowed l p) :
    p - l.z.2 ≲ₚ ‖spot .inner (.rule l) p t - here .inner (.rule l) t‖ := by
  by_cases short : Ev (|t - l.t| ≤ design.τ)
  · exact (h.ripe.sharp short away).sky h.unit g.aim
  have back : Ev (t ≤ l.t - design.τ) := by
    evt [early, Ev.not_iff.mpr short] with a b
    exact le_sub_comm.mp (le_of_not_ge fun k => b (abs_sub_le_iff.mpr ⟨a, k⟩))
  -- Tail sky controls via comoving position. Pay the dial with Span.
  have y := field_lip (spot .inner (.rule l) p t) (here .inner (.rule l) t)
  refine Gauge.Dom.trans ?_ ((span_fund span.symm pace).diff.trans y.of_ordinary.norm).norm
  refine Gauge.Dom.of_ordinary ⟨design.B, ?_⟩
  evt [h.cone_sep g, back, position] with f b e
  have k := f.tail _ b
  rw [e, e] at k
  rw [abs_norm, ← dist_eq_norm, ← dist_eq_norm]
  exact k

/-- An unwanted meeting, after shifting launches into the test window. -/
structure Clash (l : ℋ Lens) (c : ℋ Cast) (t r : ℋ ℝ) : Prop extends Matchup l c where
  live : Cast.Live (.rule l) t
  rival : Cast.Live c r
  hit : (Cast.rule l).pt t =ₚ c.pt r
  away : ¬ t =ₚ l.t

namespace Clash

variable {r : ℋ ℝ} (h : Clash l c t r)
include h

theorem span : Span K.g l.t t := (lit_span h.live : _)

theorem meeting : Meeting .inner l c t := by
  have time : t =ₚ r := h.hit.proj 0
  obtain ⟨a, b⟩ := inner_front h.lens.light h.span
  have span' := (lit_span h.rival).trans (.short time.tiny.ord.bound)
  refine ⟨a, b, (inner_front h.other span').1, h.hit.trans (h.other.glide time.symm), ?_⟩
  intro e
  have dt := (h.other.aligns h.other (t := t) .refl .refl
    (Span.short (by vdom)) time).2
  exact (Ev.not_iff.mp h.ne) (ruler_angle h.live h.rival h.hit (e.trans dt))

/-- Conclusion from the sweeps: any remaining witness would have to
be on the later part of the ruling, past the early-time tests. -/
theorem late : Ev (design.τ < t - l.t) := by
  by_contra n
  have early := (Ev.not_iff.mpr n).mono le_of_not_gt
  have z := h.meeting
  rcases h.split with ⟨θ, eq, ok, ne⟩ | g
  · have e := z.hit
    evrw [eq] at e
    exact ne (e.symm.tiny.norm.smaller (h.lens.remember_early h.span early h.away ok))
  -- Sweep: two angular motions + time, against fan parameter + time.
  have bt : t ≲ₚ 1 := by vdom [h.span.bound, compact_time h.win]
  obtain ⟨_, w, two⟩ := h.lens.two play_tail
  have e := g.spot_test .inner swung t (parm c)
  simp only [roll_angle, pivot_roll] at e
  obtain ⟨a, y, ⟨hd, tilt⟩, m, base, new⟩ :=
    (Test.ticket lucky.sweep g.index.1 g.index.2).run (g.spin w)
      (prod_dom bt g.other.parm_bound.of_ordinary) (z.hit.tiny.congr (e.mono Eq.symm))
      ((play_coord 0).prod Play.zero)
  specialize tilt y.2 m.snd.stop
  obtain ⟨zero, dx⟩ := z.freeze tilt m.fst (base.congr e)
    (new.congr (g.spot_test .inner hd _ _))
  have dp := dx.norm.smaller (h.lens.remember_early h.span early h.away tilt.admissible)
  exact toss_zero (n := 2) a zero (two _ (tilt.focal.zero_iff.mpr dp))

end Clash

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

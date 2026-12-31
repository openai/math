module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Rails
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI

/-!
# Null links between knots

`Hop` is a free null flight between two knots in residue (at most half
period apart in time). The main results here give:

* Knot and bend-time distinctness (`time_spacing`, `knot_spacing`)
* No unintended null links. `Hop.pair`: every hop between distinct
  knots is exactly an individual edge (in either direction), even
  directions determined. We get case-specific statements too,
  e.g. `Hop.pin`, `Hop.bends`. Use the tangent tests and polygon
  variations to treat attacks — hops to a bend with
  the other knot remote: a gate or non-neighbor (even mod shifts).
  Such attacks must end at pins, and align with their gate
  connections enabling continuation to the gate.
* Input for the wiring test (`link_full`, `link`) and for ruling
  exclusions (`Hop.from_rule`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped Dominance EvRW
open Ep Ray

variable [Epoch] [Studio]
variable {a b : ℋ Knot} {c d : ℋ Cast} {p q : ℋ (X 3)} {t s : ℋ ℝ}
variable {l m : ℋ Lens} {i j : ℋ ℤ}
variable {k : ℋ Knot}

/-! ## Times are distinct for remote knots

For two knots, one a bend and the other remote, times cannot
be equal in residue: if so test time difference, no nuisances.
Play a unit-time motion at this bend ('slide'), keeping the second
knot stationary. Since the test gives equality of times to first
order, this forces the speed to vanish.
-/

theorem remote_time (h : Lit l) (hk : Ripe k)
    (e : Ev (Remote l k)) :
    ¬ l.t =ₚ k.t := by
  intro he
  have e0 : errTime (.bend l) k roll 0 ≺ₚ 1 := by
    simp only [errTime, roll_date]
    exact he.symm.tiny
  obtain ⟨t, _, g, _, el, er⟩ := (tickets h.ripe hk (Nearby.of he.symm)).1.run
    (slide_plan h (0 : Fin 1)).can Gauge.Dom.zero e0 Play.zero
  have m := g.self.proj 0
  simp only [Pi.smul_apply, slide_time, smul_eq_mul, mul_one] at m
  simp only [errTime, roll_date] at el
  have dx : loc t.d (.bend l) 0 - l.pt 0 ≺ₚ t.s.h :=
    er.flip.join (((g.remote hk e).proj 0).join el)
  have d := m.zero_iff.mpr dx
  apply t.absurd
  exact Strict.pi (fun i => d.congr (Ev.all (congrArg t.v (by omega))))

theorem time_spacing (hl : Lit l) (ha : Ripe a) (e : l.t =ₚ a.t) :
    Ev (a = .bend l) := by
  have n : ¬ Ev (Remote l a) := fun g => remote_time hl ha g e
  evt [sheet, ha, hl, Ev.not_iff.mpr n, tight e credit_pos, Nearby.of e] with S ha hl n t r
  revert ha n t r
  cases a with
  | gate => intro _ n; exact (n trivial).elim
  | bend m =>
    intro ha n t r
    rcases S.neighbors hl ha r n with e | ⟨_, g⟩
    · rw [e]
    · exact (t.not_ge (S.rail_step g.rail.symm).1).elim

theorem knot_spacing (ha : Ripe a) (hb : Ripe b) (hit : a.pt =ₚ b.pt) : Ev (a = b) := by
  revert ha hb hit
  rcases knot_cases a with ⟨x, i, e⟩ | ⟨l, e⟩ <;> evrw [e]
  · rcases knot_cases b with ⟨y, j, f⟩ | ⟨l, f⟩ <;> evrw [f] <;> intro x y hit
    · exact Gate.spacing x y hit
    · exact time_spacing y x (hit.symm.proj 0)
  · intro x y hit
    exact (time_spacing x y (hit.proj 0)).mono fun f => f.symm

/-! ## Hops -/

/-- Ray in residue from knot a to knot b, with directions p and q.
Symmetric (can have negative time). -/
structure Hop (a b : ℋ Knot) (p q : ℋ (X 3)) : Prop where
  src : Ripe a
  dst : Ripe b
  short : Nearby b.t a.t
  start : Aim p
  stop : Aim q
  hit : land stationI a.pt p b.t =ₚ b.pt
  angle : bearing stationI a.pt p b.t =ₚ q

derive_ev Hop

namespace Hop
variable (h : Hop a b p q)
include h

theorem continues (span : Span K.g b.t t) :
    land stationI b.pt q t =ₚ land stationI a.pt p t ∧
    bearing stationI b.pt q t =ₚ bearing stationI a.pt p t := by
  evrw [← reg.continue_land a.pt h.start.shell b.t t,
    ← reg.continue_bearing a.pt h.start.shell b.t t]
  exact ⟨reg.land_close h.stop.shell span h.hit.symm h.angle.symm .refl,
    reg.bearing_close h.stop.shell span h.hit.symm h.angle.symm .refl⟩

theorem symm : Hop b a q p := by
  have e := h.continues h.short.symm.span
  refine ⟨h.dst, h.src, h.short.symm, h.stop, h.start, e.1.trans ?_, e.2.trans ?_⟩
  · exact .of_eq (Ev.all (land_self ..))
  · exact .of_eq (h.start.initial stationI a.pt)

theorem zero_time (e : Ev (a.t = b.t)) : Ev (a = b) ∧ p =ₚ q := by
  have x := h.hit
  have z := h.angle
  evrw [← e] at x
  evrw [← e] at z
  exact ⟨knot_spacing h.src h.dst ((UpTo.of_eq (Ev.all (land_self ..))).symm.trans x),
    (UpTo.of_eq (h.start.initial ..)).symm.trans z⟩

theorem join {r q' : ℋ (X 3)} (g : Hop b k q' r) (z : q =ₚ q') (e : Nearby k.t a.t) :
    Hop a k p r := by
  have u : Hop a b p q' := { h with stop := g.start, angle := h.angle.trans z }
  obtain ⟨x, y⟩ := u.continues g.short.span
  exact ⟨h.src, g.dst, e, h.start, g.stop, x.symm.trans g.hit, y.symm.trans g.angle⟩

end Hop

theorem Pairing.hop (h : Pairing c d) : Hop c.knot d.knot c.z.2 d.z.2 where
  src := h.light.ripe
  dst := h.symm.light.ripe
  short := h.young.near
  start := h.light.aim
  stop := h.symm.light.aim
  hit := .of_eq h.lands
  angle := .of_eq h.bears

theorem Pairing.unique (h : Pairing c d) (g : Hop c.knot d.knot p q) : p =ₚ c.z.2 :=
  h.sharp.close g.start h.light.aim .refl (g.hit.trans h.hop.hit.symm)

theorem Light.hop_of_align (f : Light c) (g : Light d)
    (near : Nearby d.u c.u) (span : Span K.g c.u t)
    (hit : c.pt t =ₚ d.pt s) (angle : c.dir t =ₚ d.dir s) :
    Hop c.knot d.knot c.z.2 d.z.2 := by
  have h := f.aligns g hit angle (span.symm.trans near.span) .refl
  evrw [g.base, g.direction, ← f.lands d.u, ← f.bears d.u] at h
  exact ⟨f.ripe, g.ripe, near, f.aim, g.aim, h.1, h.2⟩

theorem Light.hop_of_hit (f : Light c) (g : Ripe b)
    (near : Nearby b.t c.u) (hit : c.pt t =ₚ b.pt) :
    Hop c.knot b c.z.2 (c.dir b.t) := by
  have e : t =ₚ b.t := hit.proj 0
  refine ⟨f.ripe, g, near, f.aim, f.steers _, ?_, .of_eq (f.bears _)⟩
  exact (UpTo.of_eq (f.lands b.t)).trans ((f.glide e.symm).trans hit)

/-! ## Attack: hop to a bend from a remote knot

Use the link test.
Nuisance parameter is launch direction (three coordinates; test error
includes normalization residual). So use four-parameter strategies.
-/

section
open scoped VDom
omit [Epoch] [Studio]
variable {s : Step}

/-- The endpoint displacement has pairing zero to first order. -/
theorem annihilate {G : ℋ (X 4 → Mat 4)} (hg : Reg G)
    {x x' : ℋ (X 4)} {p p' : ℋ (X 3)} {u u' : ℋ ℝ}
    (span : Span K.g (x 0) u) (hp : Shell p)
    (dx : x' - x ≺ₚ s.h) (dp : p' - p ≲ₚ s.h)
    (dt : u' - u ≲ₚ s.h) :
    coat G (land G x p u) (bearing G x p u) ⬝ᵥ
      (land G x' p' u' - land G x p u) ≺ₚ s.h := by
  have c := hg.contact hp span s.tiny dx.bound dp dt
  have src := dot_strict (hg.coat_bound x hp).of_ordinary dx
  have e := (s.tiny.quadratic s.ne c).add src
  simp only [sub_add_cancel, burden, smul_dotProduct, smul_eq_mul] at e
  dominance only [e, hg.charge_lo hp span]

private theorem radial_len {p q : ℋ (X 3)} {a : ℋ ℝ}
    (hp : Aim p) (ha : a ≲ₚ 1)
    (m : Move s p q (a • p)) : Move s (len p) (len q) a := by
  have g : Ev (0 < 1 + s.h * a) := by vdom [ha, s.tiny]
  refine ⟨ha, (m.rem.norm.smaller (len_dom Gauge.Dom.self_norm)).mono ?_⟩
  evt [hp, g]
  rw [Real.norm_eq_abs, hp, sub_sub, smul_eq_mul]
  have u := abs_len_sub_len_le q ((1 + s.h * a) • p)
  rw [len_smul, hp, mul_one, abs_of_pos g, add_smul, one_smul, mul_smul, ← sub_sub q] at u
  exact u.trans (le_abs_self _)

end

variable {o : ℋ Port} {θ : ℋ ℝ}

theorem slide_at_pin (h : Pinned l θ o i) :
    Ev (slide l = tangent stationI l.pt (Cast.fan l θ).z.2) := by
  have hl : Lit l := h.mono fun k => k.ok
  evt [h, sheet, hl.pt, hl.peg.bend.ok] with h S x g
  have r : l.leg = (home l.track l.index).shift (mark l.epoch) := by
    rw [home, job, roll_model]; rfl
  rw [slide, tangent, x, S.period, Cast.z, r, (S.copy g.live _).2.2.1]
  rcases h.endpt with ⟨e, z, -⟩ | ⟨e, z, -⟩
  · rw [ite_eq_left z, e, g.live.sweep_zero]; rfl
  · have a := S.size _ h.ok.1
    rw [ite_eq_right (show l.index ≠ 0 by omega), e]; rfl

namespace Hop
section
variable (h : Hop k (.bend l) p q) (remote : Ev (Remote l k))
include h remote

/-- Given a putative attack, we can play both direction and target;
direction's length and launch location must be stationary,
and the landing must keep up with the target. -/
theorem play
    {f : ℋ (X 4 → X 4)} (hf : Plan l f)
    {g : ℋ (X 4 → X 3)} (hg : Play g) :
    ∃ (t : Toss 4) (p' : ℋ (X 3)) (x : ℋ (X 4)) (u : ℋ ℝ),
      Move t.s p p' (g t.v) ∧
      len p' - len p ≺ₚ t.s.h ∧
      x - k.pt ≺ₚ t.s.h ∧
      Move t.s (land stationI k.pt p l.t) (land stationI x p' u) (f t.v) := by
  have e : errLink k (.bend l) roll p ≺ₚ 1 := by
    simp only [errLink, roll_loc, roll_date]
    exact (UpTo.of_eq h.start).tiny.prod h.hit.tiny
  obtain ⟨t, p', act, dp, b, c⟩ := (tickets h.src h.dst h.short).2.run hf.can
    h.start.shell.bound.of_ordinary e hg
  simp only [errLink, roll_loc, roll_date] at b
  exact ⟨t, p', loc t.d k, date t.d (.bend l), dp, c.fst.join b.fst.flip,
    act.remote h.src remote, act.self.transfer b.snd c.snd⟩

/-- A freely moving bend cannot admit such an attack, even on a scale
much longer than the short-flight window. Vary spatial position and
the radial direction parameter. The latter variation is killed by
length normalization; so the landing can't move (time fixed), thus
the spatial variation vanishes too. -/
theorem lock (free : Ev (Free l)) : False := by
  have hp := h.start.shell
  have hb := hp.bound.of_ordinary (G := K.g)
  obtain ⟨t, p', x, u, dp, dl, dx, dy⟩ :=
    h.play remote (plan_free h.dst free play_tail.spatial) (play_axis 0 hb)
  have h0 := (radial_len h.start (proj_dom t.bound 0) dp).zero_iff.mpr dl
  have du : u - l.t ≺ₚ t.s.h := by
    have m := dy.proj 0
    simp only [land_time, X.cons_zero] at m
    exact m.stop
  have g := dp.zero_iff.mp (h0.smul hb)
  have tip := reg.land_strict hp (hp.near dp.close.symm.tiny.ord) h.short.span dx g du
  have b := (dy.zero_iff.mpr tip).tail
  simp only [X.tail_cons] at b
  exact toss_zero t h0 b

theorem pinned : ∃ θ o i, Pinned l θ o i := by
  have e : Ev (∃ θ o i, Pin l θ o i) := by
    evt [sheet, h.dst, Ev.not_iff.mpr (h.lock remote)] with S g n
    exact (S.pin_or_free g).resolve_left n
  simpa only [Pinned, Ev.exists_iff] using e

/-- At a pin, short attack forces alignment with its gate ray.
Otherwise, vary direction freely and slide the pin. Transversality and pairing
kill the slide, then sky inversion kills the direction variation. -/
theorem force (g : Pinned l θ o i) (time : Ev (|l.t - k.t| ≤ design.τ)) :
    q =ₚ (Cast.fan l θ).z.2 := by
  refine Classical.byContradiction fun ne => ?_
  have sky := h.src.sharp time (remote_time h.dst h.src remote)
  have transverse : (1 : ℋ ℝ) ≲ₚ (coat stationI l.pt q ⬝ᵥ slide l) := by
    evrw [slide_at_pin g]
    refine reg.transverse _ h.stop g.pair.light.aim ?_
    exact Classical.byContradiction fun e => ne (Strict.upTo e)
  obtain ⟨t, p', x, u, dp, dl, dx, dy⟩ := h.play remote (slide_plan h.dst 0) play_tail
  have hp := h.start.shell
  have hs := (Lit.slide_bound h.dst).of_ordinary (G := K.g)
  have h0 : t.v 0 ≺ₚ 1 := by
    have a := (reg.aim k.pt hp l.t).shell
    have lo := dot_stable (reg.coat_strict h.stop.shell a h.hit.tiny h.angle.tiny) hs transverse
    have along := dy.rem
    simp only [← mul_smul] at along
    have dt : u - l.t ≲ₚ t.s.h := by simpa using (dy.proj 0).bound
    have z := annihilate reg h.short.span hp dx dp.bound dt
    have d := kill_coeff (reg.coat_bound _ a).of_ordinary z along lo
    dominance only [d]
  apply toss_zero t h0
  apply dp.zero_iff.mpr
  exact sky.strict_len hp (hp.near dp.close.symm.tiny.ord) dx
    (dy.zero_iff.mp (h0.smul hs)) dl

/-- An attack must continue to a gate along the pin connection. Here the source
is assumed young as well, so the pin is on that same clock. -/
theorem extend (young : Young k.t (tick i)) :
    ∃ (θ : ℋ ℝ) (o : ℋ Port), Pinned l θ o i ∧ Hop k (.gate o.gate i) p (Cast.stem o i).z.2 := by
  obtain ⟨θ, o, j, g⟩ := h.pinned remote
  evrw [g.young.anchored young h.short] at g
  have z := h.force remote g (g.young.both young)
  exact ⟨θ, o, g, h.join g.pair.hop z young.near.symm⟩

end

/-! ## Classification of hops -/

variable {x y : ℋ Addr}

/-! Two gates -/

theorem gates (h : Hop (.gate x i) (.gate y j) p q) :
    Ev (x = y ∧ i = j) ∧ p =ₚ q := by
  obtain ⟨k, u⟩ := h.zero_time ((Nearby.tick h.short).mono fun e => congrArg tick e.symm)
  exact ⟨k.mono fun g => Knot.gate.inj g, u⟩

/-! From gate to bend -/

theorem pin (h : Hop (.gate x i) (.bend l) p q) :
    ∃ (o : ℋ Port) (θ : ℋ ℝ), Pinned l θ o i ∧ Ev (o.gate = x) ∧ p =ₚ (Cast.stem o i).z.2 := by
  obtain ⟨θ, o, g, k⟩ := h.extend (Ev.all trivial) (Young.refl (tick i))
  exact ⟨o, θ, g, k.gates.1.mono (fun e => e.1.symm), k.gates.2⟩

theorem no_probe (h : Hop (.gate x i) (.bend l) (Cast.probe x i).z.2 q)
    (g : Light (.probe x i)) : False := by
  obtain ⟨o, θ, f, e, z⟩ := h.pin
  exact probe_angle f.pair.symm.light g e z.symm

theorem stem (h : Hop (.gate o.gate i) (.bend l) (Cast.stem o i).z.2 q)
    (g : Light (.stem o i)) : ∃ θ, Pinned l θ o i := by
  obtain ⟨r, θ, f, e, z⟩ := h.pin
  evrw [stem_angle f.pair.symm.light g e z.symm] at f
  exact ⟨θ, f⟩

/-! Between bends -/

theorem bends (h : Hop (.bend l) (.bend m) p q) : Ev (Neighbors l m) := by
  by_cases r : Ev (Apart l m)
  · obtain ⟨_, _, i, f⟩ := h.symm.pinned r
    -- First bend pinned; extend to second pin's gate.
    -- Then by the gate-to-bend case, both share that port.
    have r' : Ev (Apart m l) := r.mono fun r e => (r e.symm).symm
    obtain ⟨θ, o, g, k⟩ := h.extend r' f.young
    obtain ⟨_, s⟩ := k.symm.stem g.pair.symm.light
    evt [s, g, board_wf] with s g w
    exact .inl (s.unique g w)
  · evt [sheet, h.src, h.dst, h.short.symm, Ev.not_iff.mpr r] with S x y t n
    exact S.neighbors x y t n

theorem lenses (h : Hop (.bend l) (.bend m) p q) :
    Ev (l.track = m.track ∧ l.epoch = m.epoch) :=
  h.bends.mono fun g => g.color

/-! In general: if not identical, they are joined by a rail. -/

theorem neighbors (h : Hop a b p q) :
    Ev (a = b ∨ ∃ c d, Rail c d ∧ a = c.knot ∧ b = d.knot) := by
  revert h
  rcases knot_cases a with ⟨x, i, e⟩ | ⟨l, e⟩ <;>
    rcases knot_cases b with ⟨y, j, f⟩ | ⟨m, f⟩ <;> evrw [e, f] <;> intro h
  · evt [h.gates.1] with g
    exact .inl (by rw [g.1, g.2])
  · obtain ⟨o, θ, g, z, _⟩ := h.pin
    evt [g, z]; rw [← z]
    exact .inr ⟨_, _, g.rail.symm, rfl, rfl⟩
  · obtain ⟨o, θ, g, z, _⟩ := h.symm.pin
    evt [g, z]; rw [← z]
    exact .inr ⟨_, _, g.rail, rfl, rfl⟩
  · evt [h.bends] with g
    rcases g with eq | ⟨_, g⟩
    · exact .inl (by rw [eq])
    · exact .inr ⟨_, _, g.rail, rfl, rfl⟩

end Hop

theorem Hop.pair (h : Hop a b p q) (ne : ¬ Ev (a = b)) :
    ∃ c d : ℋ Cast, Pairing c d ∧ Ev (a = c.knot) ∧ Ev (b = d.knot) ∧ p =ₚ c.z.2 ∧ q =ₚ d.z.2 := by
  have t := h.neighbors
  simp only [Ev.or_iff, Ev.exists_iff, Ev.and_iff] at t
  obtain ⟨c, d, f, x, y⟩ := t.resolve_left ne
  evrw [x, y] at h
  exact ⟨c, d, f, x, y, Pairing.unique f h, (Pairing.symm f).unique h.symm⟩

/-! ## Corollaries -/

theorem link_full {z w : ℋ (Phase 3)} (h : Hop a b z.2 w.2)
    (e : Ev (a.t ≤ b.t)) (x : z.1 =ₚ X.tail a.pt) (y : w.1 =ₚ X.tail b.pt) :
    (Ev (a = b) ∧ z =ₚ w) ∨
    ∃ r : ℋ Link, Ev (r.Ok ∧ a = r.src ∧ b = r.dst) ∧ z =ₚ r.left.z ∧ w =ₚ r.right.z := by
  by_cases n : Ev (a = b)
  · left; refine ⟨n, ?_⟩
    evrw [n] at x
    exact (x.trans y.symm).prod (h.zero_time (n.mono fun e => congrArg Knot.t e)).2
  right
  obtain ⟨c, d, f, g, k, u, v⟩ := h.pair n
  evrw [g, k] at e
  evrw [g, ← f.light.launch] at x
  evrw [k, ← f.symm.light.launch] at y
  have t : Ev (∃ r : Link, r.Ok ∧ c = r.left ∧ d = r.right) := by
    evt [sheet, f, e] with S f e
    exact S.rail_forward f e
  simp only [Ev.exists_iff, Ev.and_iff] at t
  obtain ⟨r, j, m, m'⟩ := t
  refine ⟨r, ?_, ?_, ?_⟩
  · evt [book, j, g, k, m, m'] with B j g k m m'
    rw [g, k, m, m']
    exact ⟨j, (B.link j).src, (B.link j).dst⟩
  · evrw [← m]; exact x.prod u
  · evrw [← m']; exact y.prod v

theorem link {z : ℋ (Phase 3)}
    (ha : Ripe a) (hb : Ripe b) (e : Ev (a.t ≤ b.t ∧ b.t ≤ a.t + Δ / 2))
    (init : Ev (freq z = 1 ∧ z.1 = X.tail a.pt))
    (hit : (dflow stationI a.t b.t z).1 =ₚ X.tail b.pt) :
    Ev (a = b) ∨
    ∃ r : ℋ Link, Ev (r.Ok ∧ a = r.src ∧ b = r.dst) ∧
      z =ₚ r.left.z ∧ dflow stationI a.t b.t z =ₚ r.right.z := by
  have x := (Ev.and_iff.mp init).2
  refine (link_full ?_ (Ev.and_iff.mp e).1 (.of_eq x) hit).imp_left And.left
  have h : Aim z.2 := (Ev.and_iff.mp init).1
  have k : Ev (dflow stationI a.t b.t z = run stationI a.pt z.2 b.t) := by
    evt [x]
    rw [run, ← x]
    rfl
  evrw [k] at hit
  evrw [k]
  refine ⟨ha, hb, ?_, h, reg.aim _ h.shell _, ?_, .refl⟩
  · evt [e]; rw [abs_of_nonneg (sub_nonneg.mpr e.1)]; exact sub_le_iff_le_add'.mpr e.2
  · refine ((UpTo.refl (x := b.t)).cons hit).trans (.of_eq ?_)
    exact Ev.all (X.cons_tail ..)

theorem Lit.diff_rule (h : Lit l) {d : ℋ Cast} (g : Light d)
    (k : Ev (d.knot = .bend l)) (angle : l.z.2 =ₚ d.z.2) :
    Ev (d = .rule l) := by
  have close : Ev (dist l.z.2 d.z.2 < cost⁻¹) :=
    angle.tiny.cv.norm.eventually (gt_mem_nhds (by simpa using credit_pos))
  evt [h.under, g, k, close] with f g k close
  revert g k close
  cases d with
  | stem | probe => intro _ e; cases e
  | rule => intro _ e _; cases e; rfl
  | fan => intro g e close; cases e; exact (close.not_ge (f.sep g.2)).elim

namespace Hop

theorem from_rule (g : Hop (.bend l) b l.z.2 q) :
    Ev (b = .bend l) ∧ l.z.2 =ₚ q := by
  have e : Ev (Knot.bend l = b) := by
    by_contra n
    obtain ⟨c, d, f, k, _, u, _⟩ := g.pair n
    have hl : Lit l := g.src
    evrw [hl.diff_rule f.light (k.mono fun e => e.symm) u] at f
    exact Ev.const_iff.mp (by
      evt [f]
      rcases f with ⟨r, _, ⟨eq, _⟩ | ⟨eq, _⟩⟩
      · unfold Link.left at eq; split at eq <;> cases eq
      · unfold Link.right at eq; split at eq <;> cases eq)
  exact ⟨e.mono fun e => e.symm, (g.zero_time (e.mono fun e => congrArg Knot.t e)).2⟩

theorem rule_cast (g : Hop (.bend l) d.knot l.z.2 d.z.2) (f : Light d) :
    Ev (d = .rule l) :=
  Lit.diff_rule g.src f g.from_rule.1 g.from_rule.2

end Hop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

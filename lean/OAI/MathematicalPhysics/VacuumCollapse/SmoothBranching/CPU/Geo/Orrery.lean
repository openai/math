module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Harlequin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.WingPorts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Cuts and labels

Cj, Vd. Through itineraries.

* Ordinary classical lemma `Dome.rack`: choose a fixed finite
  menu of rational-times-period slices such that, for each
  seam ray between distinct keys, if unmarked there
  is a cut on that menu where we can pass from one shot
  to the other (both visible, so both in good position
  for `Harlequin`). Use `plane_menu` (caustics in a
  short time interval).
* `Journey.arc`: At a transition seen well inside a track
  through the actual geometry, there is thus a cut on
  a standard finite menu, with clean and actual faces,
  page records, shot data (`Arcade`) seen by the traveler
  (`Illumed`). For a marked limiting transition cut at the
  mark itself; otherwise at one of the rational cuts in
  the menu.
* Tracing. Two inputs:
  * `Matched.carries`: with integral slip, the
    title matching across a passage is exact.
  * `Arcade.script`: unmarked cut is a step in the
    limiting scene; marked cut both titles integral.
    If traced and whole, must be marked. Also peer
    comparison of two such junctions (`Floats.peer`,
    for later use with partial right passages): can
    replace one cut with the other.
* Trains. Re-time the spine to these cuts (`Journey.run`).
  Trace along the train when the slip is integral.
  Thus between whole titles all cuts must be marked
  (`Runs.marked`).

`Orrery` context includes the genericity of the sky and
the menus.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.LocalTactic Ultra.LocalTools
open Ultra Param Code Set Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] makeBadges
open scoped CabinActual Marquee
open Generic

/-! ## A standard menu for unmarked transitions -/

namespace Dome

def rationalTimes (P : ℝ) : Set ℝ :=
  {t | t ∈ Ioo 0 P ∧ ∃ q : ℚ, t = q * P}

lemma often {P : ℝ} (h : 0 < P) : ∃ᶠ t in 𝓝[≠] 0, t ∈ rationalTimes P := by
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨r, hr, b⟩ := Metric.mem_nhdsWithin_iff.mp hu
  obtain ⟨q, a, c⟩ := exists_rat_btwn (div_pos (lt_min hr h) h)
  have pos := mul_pos a h
  have k := lt_min_iff.mp ((lt_div_iff₀ h).mp c)
  exact ⟨_, b ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos pos] using k.1,
      pos.ne'⟩, ⟨pos, k.2⟩, q, rfl⟩

variable {d : Scene}

def pool : Set Phase := {x | rad x ≤ 0.13265} ×ˢ {k | rad k = 1}

lemma lives (h : Dome d) (e : Phase) (k : e ∈ pool) : Lives d.g 0 e 0 := by
  refine lives_refl ⟨h.dag.setting.setup.reg _ ?_, (Sight.Ok.ne (w := ⟨0,e⟩) ⟨k.2,k.1⟩)⟩
  rw [tube_univ]
  rw [shell, mem_ofPred, sp_tx]
  exact ⟨rad_nonneg _, le_trans k.1 (by norm_num [Sector.R])⟩

variable [DAGAPI] [EndAPI] {n m : Node} {e : Phase}

def HeadRay (d : Scene) (s : ℝ) (a : Phase) :=
  ∃ n ∈ d.c.nodes, EndsAt d.g .stable (d.p.bridge n) s a

lemma by_head (h : Dome d) {s : ℝ} (q : HeadRay d s e) (t : ℝ) :
    Through d.g (tube 0.104) s e t ∧ HeadRay d t (pRay d.g s e t) := by
  obtain ⟨n, hn, x⟩ := q
  have g u := (h.dag.whole hn x u).lives
  refine ⟨⟨g t, fun u _ => ?_⟩, n, hn, x.along (g t)⟩
  rw [tube, mem_ofPred, sp_tx]
  exact h.gap (h.dag.within hn (x.along (g u))).le

variable [CellAPI]

lemma curtain (h : Dome d) {x : Shot} {a : End} (mem : x.node ∈ d.c.nodes)
    (vis : x.a.Visible (d.cell x.node) d.P d.g a)
    (q : HeadRay d x.time (d.dir a x)) :
    d.Far a x ∧ Curtain d a x := by
  have k t := (h.by_head q t).1
  refine ⟨⟨mem, vis.valid, ?_⟩, vis, ?_, fun t _ => (k t).mono fun _ r =>
    lt_trans (b := (0.104 : ℝ)) r (by norm_num)⟩
  · have v := (k x.time).start
    rw [tube, mem_ofPred, sp_tx] at v
    exact v.le.trans (by norm_num)
  · rw [Address.within, ← ((h.about mem).valid.facts.good vis.valid.good).seam]
    exact (k _).p_rev.mono fun _ r => lt_trans (b := (0.104 : ℝ)) r (by norm_num)

variable [WingAPI]

lemma choice (h : Dome d) (q : HeadRay d 0 e) (unit : rad e.2 = 1)
    {a : End} (hn : n ∈ d.c.nodes) (z : Peeled d.g a (d.p.bridge n) 0 e) :
    ∃ X : Side →L[ℝ] Phase, Plane e X ∧ ∀ t, Function.Injective (footJac d.g 0 e X t) →
      ∃ x : Shot, d.Far a x ∧ Curtain d a x ∧ x.node = n ∧
        x.time = t ∧ d.dir a x = pRay d.g 0 e t := by
  obtain ⟨i, v, dir⟩ := (z.late_valid (h.about hn)).exists
  rw [normed_eq unit] at dir
  have g := (h.about hn).valid
  obtain ⟨X, p, b⟩ := g.transport_plane v.good
  rw [dir] at p b
  refine ⟨X, p, fun t j => ?_⟩
  let x : Shot := ⟨n, ((d.cell n).decode d.P d.g a i 0 e).atTime t⟩
  obtain ⟨u, k⟩ := h.by_head q t
  have w := (g.facts.good v.good).time (t := t)
  rw [dir] at w
  obtain ⟨good, c⟩ := w u.lives
  have a' := h.curtain (x := x) hn
    ((Address.visible_iff_regularOver ⟨good, v.sign⟩ g).mpr (b t u.lives j))
    (by erw [Scene.dir, c]; exact k)
  exact ⟨x, a'.1, a'.2, rfl, rfl, c⟩

structure Slice (d : Scene) (e : Phase) (n m : Node) (x y : Shot) : Prop where
  left : Curtain d .unstable x
  right : Curtain d .stable y
  step : d.Step .unstable x y
  src : x.node = n
  dst : y.node = m
  ray : d.dir .unstable x = pRay d.g 0 e x.time

structure Rack (d : Scene) (F : Finset ℝ) : Prop where
  range : ∀ t ∈ F, t ∈ Ioo 0 d.P
  seat {e : Phase} {n m : Node} (k : e ∈ pool) (tail : Sight.tail d ⟨0, e⟩ = some n)
    (head : Sight.head d ⟨0, e⟩ = some m) (ne : n ≠ m) (u : ¬ d.Marked 0 e) :
    ∃ x y : Shot, Slice d e n m x y ∧ x.time ∈ F

lemma rack (h : Dome d) (P : 0 < d.P) : ∃ F, Rack d F := by
  obtain ⟨F, r, -, p⟩ := plane_menu Side Side
    ((isCompact_rad_le _).prod (isCompact_rad_eq _)) h.lives (often P)
  refine ⟨F, fun _ k => (r k).1, ?_⟩
  intro e n m k tail head ne u
  obtain ⟨-, x, y⟩ := h.firm.edge (v := ⟨0, e⟩) ⟨k.2, k.1⟩ tail head ne
  have q : HeadRay d 0 e := ⟨m, Firm.key_node head⟩
  obtain ⟨_, X, sx⟩ := h.choice q k.2 (Firm.key_node tail).1 x
  obtain ⟨_, Y, sy⟩ := h.choice q k.2 (Firm.key_node head).1 y
  obtain ⟨t, f, l, i, j⟩ := p e k _ _ X Y
  obtain ⟨x, fx, cx, nx, rfl, dx⟩ := sx t i
  obtain ⟨y, fy, cy, ny, time, dy⟩ := sy _ j
  refine ⟨x, y, ⟨cx, cy, ⟨⟨fx, fy, time.symm, dx.trans dy.symm⟩, ?_, (r f).2,
    cx.visible, cy.visible⟩, nx, ny, dx⟩, f⟩
  rw [dx]
  rintro ⟨a, ha, i, b, v⟩
  exact u ⟨a, ha, i, l.p_iff.mp b, (l.p_comp (l.p_iff.mp b)).symm.trans v⟩

end Dome

variable {n m : Hy Node} {τ : Hy Trial} {i j : Hy ℤ} {l t u r : Hy ℝ}
  {v w : Hy Sight} {f : Hy Track}

/-! ## Repositioning a cut -/

def Within (l r t : Hy ℝ) := Long l t ∧ Long t r

lemma Within.brief (h : Within l r t) (k : Brief t u) : Within l r u :=
  ⟨h.1.brief k, k.symm.long h.2⟩

lemma Within.mem (h : Within l r t) : Ev (t ∈ Icc l r) :=
  h.1.le.and h.2.le

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Cal.DeviceOK]

lemma Floats.reposition (h : Floats l r f) (d : Within l r t)
    (p : View t f i v) (sw : Std YY w) (g : Std YY (j-i))
    (a : Ev (u = w.t + cal.time j))
    (dir : Ev (pRay sky.g v.t v.e (w.t + ↑(j-i) * cal.P) = w.e)) :
    Brief t u ∧ View u f j w := by
  have time : Ev (u-cal.time i = w.t + ↑(j-i) * cal.P) := by
    filter_upwards [a] with _ e; rw [e, Int.cast_sub]; unfold Calendar.time; ring
  have s : Std YY (w.t + ↑(j-i) * cal.P) := by ustd [g, sw, stdP]
  have b : Brief t u :=
    .trans (Brief.symm p.lim) (Budget.Bound.trans (.of_ev_eq time) s.level_bound)
  obtain ⟨z, c⟩ := h.also p (d.brief b).mem b
  have eq := (c.time.close.symm.trans (.of_eq time)).eq c.st s
  refine ⟨b, sw, ?_, c.dir.trans (.of_eq ?_)⟩
  · exact (Dust.Has.of_eq_zero (d := .fine)
      (a.mono (by intro _ e; change u-j*cal.P-w.t=0; rw [e]; unfold Calendar.time; ring)))
  · filter_upwards [h.join d.mem (d.brief b).mem p c, eq, dir] with _ k e g
    rw [← k.dir, e, g]

end

/-! ## Arcs -/

structure Arc where
  l : Foil
  r : Foil
  spark : Spark
  marked : Bool
  deriving Inhabited

namespace Arc

abbrev left (z : Arc) := z.l.still
abbrev right (z : Arc) := z.r.still
abbrev src (z : Arc) := z.spark.link.src
abbrev dst (z : Arc) := z.spark.link.dst
abbrev time (z : Arc) := z.r.time

end Arc
@[local_rule] lemma locSprocket [Scale] : local_pred% YY Sprocket := by
  local_fields; show_local
  · local_fields; show_local
  · local_fields; show_local
  · local_fields; show_local
    local_fields; show_local

variable {z : Hy Arc} {P : Hy Spark}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

def Illumed (f : Hy Track) (z : Hy Arc) := Shows .stable z.right z.time f

@[local_rule] lemma locIllumed : local_pred% YY Illumed := by show_local

variable [Scope] [Colors] [Ribbons] [Scale]

structure Arcade (τ : Hy Trial) (z : Hy Arc) : Prop where
  valid : Valid z.spark
  left : Coat .unstable τ z.src z.l
  right : Coat .stable τ z.dst z.r
  pair : Ev (z.l.pair z.r)
  sync : Ev (z.left.anchor = z.right.anchor)
  sight : Ev (z.left.sight .unstable = z.right.sight .stable)
  time : Ev (z.time = z.right.shot.time + cal.time z.right.anchor)
  marked : Ev z.marked → Golden .unstable τ z.src (sparkLeft z.spark) z.l ∧
    Golden .stable τ z.dst (sparkRight z.spark) z.r
  unmarked : ¬ Ev z.marked → Diptych z.l z.r

omit [Scope] [Colors] [Ribbons] in
@[local_rule] lemma locDiptych : local_pred% YY Diptych := by local_fields; show_local
@[local_rule] lemma locArcade : local_pred% YY Arcade := by local_fields; show_local

namespace Arcade
variable (a : Arcade τ z)
include a

lemma adj : Ev (Adjacent circuit z.src z.dst) :=
  a.valid.mono (fun v => ⟨_, v, rfl, rfl⟩)

lemma show_left (h : Illumed f z) : Shows .unstable z.left z.time f :=
  View.swap h (a.sync.mono Eq.symm) (a.sight.mono Eq.symm)

lemma time_left : Ev (z.l.time = z.time) :=
  a.pair.mono fun h => congrFun h.2.2.2.2.1 0

lemma stamp (h : Ev z.marked) : Ev (z.time = z.spark.time) :=
  (a.marked h).2.face.mono fun e => congrArg (·.center 0) e

end Arcade
end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee] [Scale]

namespace Valid

omit [Scale] in
lemma center (v : Valid P) :
    Ev ((sparkLeft P).face.center = (sparkRight P).face.center) :=
  filter_all _ => (¡RibbonsOK.timing.center_link) _ ¡v _

lemma gilt (v : Valid P) (c : Era P.time τ) :
    ∃ l r : Hy Foil, Golden .unstable τ P.link.src (sparkLeft P) l ∧
      Golden .stable τ P.link.dst (sparkRight P) r :=
  have ⟨_, a⟩ := v.left.golden (c.shift (.of_eq (v.center.mono fun e => congrFun e.symm 0)))
  have ⟨_, b⟩ := v.right.golden c
  ⟨_, _, a, b⟩

lemma pair (v : Valid P) (c : Era P.time τ) {l r : Hy Foil}
    (x : Golden .unstable τ P.link.src (sparkLeft P) l)
    (y : Golden .stable τ P.link.dst (sparkRight P) r) :
    Ev (l.pair r) := by
  have g := ColorsOK.good c.live.tiny
  filter_upwards [x.face, y.face, x.mint.face, y.mint.face, g.timing.center_link,
    (g.at_cycle P.echo).side_link, v.clean_time c.live .unstable, v.clean_time c.live .stable,
    v.center, (RibbonsOK.sharp (v.right.cycle_iff.mpr c.alive)).side_link, v]
    with _ X Y a b d s u w h k v
  unfold Foil.pair Foil.clean Foil.timed Page.time Foil.time
  rw [X, Y, a, b]
  exact ⟨(congrArg (·.center 0) a).trans (u.trans (congrFun h.symm 0)),
    (congrArg (·.center 0) b).trans w, d _ v _, s _ v, h, k _ v⟩

lemma arcade (v : Valid P) (c : Era P.time τ) :
    ∃ l r : Hy Foil, Arcade τ ⟨l, r, P, true⟩ := by
  obtain ⟨x, y, a, b⟩ := v.gilt c
  refine ⟨x, y, v, a.coat, b.coat, v.pair c a b, ?_, ?_, ?_,
    fun _ => ⟨a, b⟩, fun k => (k (.of_forall rfl)).elim⟩
  · exact filter_all _ => (¡a.mint.anchor).trans (¡b.mint.anchor).symm
  · exact filter_all _ => (¡a.mint.motif).trans (¡b.mint.motif).symm
  · filter_upwards [b.face, b.mint.anchor, b.mint.motif, v.time] with _ h e p t
    change y.face.center 0 = (y.page.still.sight .stable).t + cal.time y.page.still.anchor
    rw [h, e, p]; exact t

omit [Scale] in
lemma std (v : Valid P) : Std YY (sparkRight P).sight := by
  have k := v.right.cord
  have s := (Sky.std.map (fun d => (d.c.cords : Set Cord))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) k
  exact Sky.std.map₂ s (fun d x => Sight.mk (d.p.time x) (d.p.ray x))

end Valid
end

structure ShelfMenu (d : Scene) (F : Finset ℝ) : Prop where
  rack : Dome.Rack d F
  socket (e : Link) : e ∈ d.c.links → d.p.linkTime e ∈ F

def Carousel [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] (F : Hy (Finset ℝ)) :=
  Std YY F ∧ Ev (ShelfMenu sky F)

variable {F : Hy (Finset ℝ)}

lemma shelf [EndAPI] [DAGAPI] [CellAPI] [WingAPI] {d : Scene}
    (h : Dome d) (p : 0 < d.P) (range : ∀ e ∈ d.c.links, d.p.linkTime e ∈ Ioo 0 d.P) :
    ∃ F, ShelfMenu d F := by
  obtain ⟨F, a⟩ := h.rack p
  refine ⟨F ∪ d.c.links.image d.p.linkTime, ⟨?_, ?_⟩, fun _ k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ k)⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with k | k
    · exact a.range _ k
    · obtain ⟨e, w, rfl⟩ := Finset.mem_image.mp k
      exact range _ w
  · intro e n m k x y b u
    obtain ⟨_, _, w, z⟩ := a.seat k x y b u
    exact ⟨_, _, w, Finset.mem_union_left _ z⟩

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee] [Scale]

omit [Scale] in
lemma carousel [WingAPI] : ∃ F : Hy (Finset ℝ), Carousel F := by
  have a : Ev (∃ F, ShelfMenu sky F) := by
    filter_upwards [Ceiling.dome, ColorsOK.good_generic.timing.time_face, Marquee.center]
      with _ d t c
    refine shelf d cal.P_pos (fun e k => ?_)
    have v := circuit.link_mem_sockets (s := .stable) |>.mpr k
    have q := t _ v 0
    rw [c _ v, Program.event, tx_zero, Calendar.time_add_one, Calendar.time_zero, zero_add] at q
    exact q
  exact (Std.ev_exists (k := YY) (by ustd [Sky.std])).mp a

omit [Scale] in
lemma Carousel.valid (h : Carousel F) (p : Valid P) : Ev (OnMenu F cal.P P.time) :=
  filter_all _ => ⟨_, (¡h.2).socket _ ¡p, _, ¡(p.time)⟩

namespace Journey

variable (h : Journey τ l r f) (k : Carousel F) (d : Within l r t) (g : View t f i v)
include h k d g

lemma on_mark (m : Ev (sky.Marked v.t v.e)) :
    ∃ z : Hy Arc, Arcade τ z ∧ Illumed f z ∧ Brief t z.time ∧ Ev (OnMenu F cal.P z.time) := by
  unfold Scene.Marked at m
  obtain ⟨e, s, x⟩ := (Std.ev_exists (k := YY) (by ustd [Sky.std, g.std])).mp m
  obtain ⟨j, b, y⟩ := (Std.ev_exists (k := YY) (by ustd [Sky.std, g.std, s])).mp x.right
  let P : Hy Spark := { link := e, echo := i+j }
  have p : Valid P := x.left
  obtain ⟨c, a⟩ := h.floats.reposition d g p.std
    (show Std YY (i+j-i) by simpa using b) p.time (by simpa using! y.right)
  obtain ⟨_, _, arc⟩ := p.arcade (h.through (d.brief c).mem)
  have yes : Ev (true = true) := .of_forall rfl
  have t := arc.stamp yes
  refine ⟨_, arc, (arc.marked yes).2.shows.mp ?_, c.trans (Brief.of_eq (t.mono Eq.symm)), ?_⟩
  · have v : Clips (sparkRight P) P.time f := a
    uswap v
    exact t.mono Eq.symm
  · filter_upwards [t, k.valid p] with _ e v
    rw [e]; exact v

variable [Harlequin] {x y : Hy Shot}

omit k in
lemma pick (sx : Std YY x) (sy : Std YY y) (zero : Ev (v.t = 0))
    (q : Ev (Dome.Slice sky v.e n m x y)) (menu : Ev (x.time ∈ F))
    (adj : Ev (Adjacent circuit n m)) :
    ∃ z : Hy Arc, Arcade τ z ∧ Illumed f z ∧ Brief t z.time ∧ Ev (OnMenu F cal.P z.time) := by
  obtain ⟨a, b, ca, cb, dip, pair, post⟩ := Harlequin.show_pair h.left.live sx sy
    (q.mono Dome.Slice.left) (q.mono Dome.Slice.right) (q.mono Dome.Slice.step) i
  obtain ⟨e, valid⟩ := ev_exists.mp adj
  let z : Hy Arc := ⟨a, b, {link := e, echo := i}, false⟩
  have arc : Arcade τ z := by
    refine ⟨valid.left, ?_, ?_, pair, ?_, ?_, ?_, fun m => ?_, fun _ => dip⟩
    · uswap ca
      exact filter_all _ => (¡q).src.trans (¡valid).2.1.symm
    · uswap cb
      exact filter_all _ => (¡q).dst.trans (¡valid).2.2.symm
    · exact post.mono fun p => p.1.anchor.trans p.2.anchor.symm
    · exact dip.step.mono fun p => Sight.ext p.join.time p.join.dir
    · change Ev (b.time = b.still.shot.time + cal.time b.still.anchor)
      filter_upwards [post] with _ p
      rw [p.2.posts.time, p.2.anchor]; exact p.2.time
    · exact (ev_not.mp (.of_forall Bool.false_ne_true) m).elim
  have c : Ev (b.still.shot.time = x.time ∧
      sky.dir .stable b.still.shot = pRay sky.g v.t v.e x.time) := by
    filter_upwards [q, post, zero] with _ w p e
    rw [p.2.posts.dir, p.2.posts.time, e, ← w.ray]
    exact ⟨w.step.join.time.symm, w.step.join.dir.symm⟩
  have s : Std YY (b.still.anchor - i) :=
    (Std.const 0).congr (post.mono fun p => by rw [p.2.anchor, sub_self])
  obtain ⟨u, w⟩ := h.floats.reposition d g cb.sealed.shows.std s arc.time (by
    change Ev (pRay sky.g v.t v.e (b.still.shot.time + ↑(b.still.anchor-i)*cal.P) =
      sky.dir .stable b.still.shot)
    filter_upwards [c, post] with _ c p
    simp only [c.1, c.2, p.2.anchor, sub_self, Int.cast_zero, zero_mul, add_zero])
  exact ⟨_, arc, w, u, filter_all _ => ⟨_, (¡c).1.symm ▸ ¡menu, _, ¡arc.time⟩⟩

lemma seat (zero : Ev (v.t = 0))
    (tail : Tail t f (some n)) (head : Head t f (some m))
    (adj : Ev (Adjacent circuit n m)) :
    ∃ z : Hy Arc, Arcade τ z ∧ Illumed f z ∧ Brief t z.time ∧ Ev (OnMenu F cal.P z.time) := by
  by_cases b : Ev (sky.Marked v.t v.e)
  · exact h.on_mark k d g b
  have sn := std_node (tail.mem.mono keys_some.mp)
  have sm := std_node (head.mem.mono keys_some.mp)
  have q : Ev (∃ x y : Shot, Dome.Slice sky v.e n m x y ∧ x.time ∈ F) := by
    filter_upwards [k.2, g.ok (h.ride.ok_in_span d.mem), tail.read g, head.read g, zero,
      ev_not.mpr b, adj] with _ a p x y e b adj
    apply a.rack.seat ⟨p.rad,p.unit⟩ _ _ adj.ne (e ▸ b)
    · rw [← e]; exact x
    · rw [← e]; exact y
  obtain ⟨_, sx, w⟩ := (Std.ev_exists (k := YY) (by ustd [Sky.std, g.std, sn, sm, k.1])).mp q
  obtain ⟨_, sy, a⟩ := (Std.ev_exists (k := YY) (by ustd [Sky.std, g.std, sn, sm, k.1, sx])).mp w
  exact h.pick d g sx sy zero a.left a.right adj

omit g in
lemma arc (tail : Tail t f (some n)) (head : Head t f (some m))
    (adj : Ev (Adjacent circuit n m)) :
    ∃ z : Hy Arc, Arcade τ z ∧ Illumed f z ∧ Brief t z.time ∧ Ev (OnMenu F cal.P z.time) := by
  let i : Hy ℤ := cal.cycle t
  have b : Brief t (cal.time i) := (cycle_brief t).symm
  have a := d.brief b
  obtain ⟨_, g⟩ := exists_view (h.ride.ok_in_span a.mem) (i := i) (by
    simp only [Calendar.time, sub_self]; exact (ly).of_bound .zero)
  obtain ⟨_, z, x, c, w⟩ := h.seat k a g
    ((g.time.close.symm.trans (.of_eq (.of_forall (sub_self _)))).eq g.st (.const 0))
    (h.floats.tag_move d.mem a.mem b tail) (h.floats.tag_move d.mem a.mem b head) adj
  exact ⟨_, z, x, b.trans c, w⟩

end Journey
end

/-! ## Exact transfer of title at integral slip -/

variable {e d : End} {x y : Hy Still}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [UIdx]

def Whole (e : End) (x : Still) := ∃ i : ℤ, x.title e = i

/-- Trace role (`d`) and end in the still (`e`). -/
def Tagged (d e : End) (x : Still) :=
  sky.Trace d x.shot.node (sky.label e x.shot)

lemma Whole.tagged {x : Still} (k : Whole e x) (d : End) : Tagged d e x := by
  obtain ⟨i, k⟩ := k
  unfold Tagged
  rw [eq_sub_of_add_eq k, ← Int.cast_sub]
  exact .mark _ _

structure Carries (x y : Still) : Prop where
  node : y.shot.node = x.shot.node
  slip : ∃ i : ℤ, y.title .unstable = x.title .stable + i

namespace Carries
variable {a b : Still} (k : Carries a b)
include k

lemma whole : Whole .unstable b ↔ Whole .stable a := by
  obtain ⟨i, d⟩ := k.slip
  constructor
  · rintro ⟨j, e⟩; exact ⟨j-i, by rw [Int.cast_sub, ← e, d, add_sub_cancel_right]⟩
  · rintro ⟨j, e⟩; exact ⟨j+i, by rw [d, e, Int.cast_add]⟩

lemma tagged (d : End) : Tagged d .unstable b ↔ Tagged d .stable a := by
  obtain ⟨i, e⟩ := k.slip
  let j : ℤ := a.anchor+i-b.anchor
  have l : sky.label .unstable b.shot = sky.label .stable a.shot + j := by
    push_cast [j]
    unfold Still.title at e; linarith only [e]
  unfold Tagged; rw [l, k.node]
  exact ⟨fun t => by simpa using t.add (-j), fun t => t.add j⟩

end Carries

abbrev Arc.Fired (z : Arc) := Tagged .unstable .unstable z.left

structure Script (z : Arc) : Prop where
  marked : z.marked → z.left.title .unstable = z.spark.echo ∧ z.right.title .stable = z.spark.echo
  step : ¬ z.marked → sky.Step .unstable z.left.shot z.right.shot

namespace Script
variable {a b : Arc} (k : Script a)
include k

lemma dye (m : a.marked) : Whole .unstable a.left ∧ Whole .stable a.right :=
  ⟨⟨_, (k.marked m).1⟩, _, (k.marked m).2⟩

lemma forward (t : a.Fired) : Tagged .unstable .stable a.right := by
  by_cases m : a.marked
  · exact (k.dye m).2.tagged _
  · simpa using! Scene.Trace.via (k.step m) t 0

lemma backward (t : Tagged .stable .stable a.right) : Tagged .stable .unstable a.left := by
  by_cases m : a.marked
  · exact (k.dye m).1.tagged _
  · simpa using! Scene.Trace.via (k.step m).flip t 0

lemma forced (t : a.Fired) (h : sky.Tracing) (q : Whole .stable a.right) : a.marked := by
  obtain ⟨j, e⟩ := q
  by_contra m
  apply h.new (k.step m) t (j - a.right.anchor)
  rw [Int.cast_sub]
  exact eq_sub_of_add_eq e

lemma peer (j : Script b) (p : a.Fired) (q : b.Fired) (h : sky.Tracing)
    (node : a.right.shot.node = b.right.shot.node)
    (title : a.right.title .stable = b.right.title .stable) :
    a.marked ∧ b.marked ∧ a.spark.echo = b.spark.echo ∨
    pRay sky.g (a.right.sight .stable).t (a.right.sight .stable).e
      ((b.right.sight .stable).t + ↑(b.right.anchor-a.right.anchor)*cal.P)
      = (b.right.sight .stable).e := by
  by_cases w : Whole .stable a.right
  · have x := k.forced p h w
    have y := j.forced q h (by unfold Whole; rw [← title]; exact w)
    rw [(k.marked x).2, (j.marked y).2] at title
    exact .inl ⟨x, y, Int.cast_injective title⟩
  have s := k.step fun x => w (k.dye x).2
  have t := j.step fun x => w (by unfold Whole; rw [title]; exact (j.dye x).2)
  have eq : sky.label .stable a.right.shot =
      sky.label .stable b.right.shot + ↑(b.right.anchor-a.right.anchor) := by
    rw [Int.cast_sub]
    unfold Still.title at title; linarith only [title]
  have z := (h.unique s t p q node _ eq).2
  rw [s.join.time, t.join.time, s.join.dir, t.join.dir] at z
  exact .inr z

end Script
end

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Sky] [Scope] [Scale]

lemma exact_title (a : Ticket τ n d x) (b : Ticket τ m e y)
    (h : y.title e - x.title d - i ≺[ly] 1) :
    Std YY (y.anchor-x.anchor-i) ∧ Ev (y.title e = x.title d + i) := by
  have s : Std YY (sky.label d x.shot - sky.label e y.shot) := by ustd [Sky.std, a.std, b.std]
  have c : Close .fine (fun [UIdx] => ↑(y.anchor-x.anchor-i)) (sky.label d x.shot - sky.label e y.shot) :=
    Close.of_real (Dust.Has.congr h (.of_forall (by
      intro; unfold Still.title; push_cast; ring)))
  have j := std_int (c.limit s)
  refine ⟨j, ?_⟩
  filter_upwards [c.eq (j.map _) s] with _ e
  push_cast at e
  unfold Still.title; linarith only [e]

lemma Matched.carries (h : Matched τ n x y)
    (a : Ticket τ n .stable x) (b : Ticket τ n .unstable y)
    (k : Slotted τ n) :
    Ev (Carries x y ∧ y.title .unstable = x.title .stable + τ.N n.bank) := by
  obtain ⟨j, e⟩ := ev_exists.mp k
  have c := (exact_title (i := j) a b
    (Dust.Has.congr (d := .fine) h (filter_all _ => by rw [¡e, Int.cast_natCast]))).2
  filter_upwards [c, a.node, b.node, e] with _ c a b e
  exact ⟨⟨b.trans a.symm, _, c⟩, by rw [c, e, Int.cast_natCast]⟩

end

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope] [Colors] [Ribbons] [Scale]

lemma Arcade.script (a : Arcade τ z) : Ev (Script z) := by
  by_cases k : Ev z.marked
  · exact filter_all _ => ⟨fun _ => ⟨¡((a.marked k).1.mint.title), ¡((a.marked k).2.mint.title)⟩,
      fun n => (n ¡k).elim⟩
  · exact filter_all _ => ⟨fun y => ((¡(ev_not.mpr k)) y).elim, fun _ => ¡((a.unmarked k).step)⟩

variable [Sky] [EndAPI]

lemma Arcade.src (a : Arcade τ z) (k : Illumed f z) : Tail z.time f (some z.src) :=
  a.left.sealed.ticket.tag (a.show_left k)

lemma Arcade.dst (a : Arcade τ z) (k : Illumed f z) : Head z.time f (some z.dst) :=
  a.right.sealed.ticket.tag k

def OneLink [UIdx] (n : Node) :=
  ∀ x ∈ circuit.links, x.dst = n → ∀ y ∈ circuit.links, y.dst = n → x = y

lemma Floats.peer [Cal.DeviceOK] [ClearDay] {w : Hy Arc} (h : Floats l r f)
    (a : Arcade τ z) (b : Arcade τ w) (p : Ev z.Fired) (q : Ev w.Fired)
    (k : Ev (z.dst = w.dst ∧ OneLink z.dst))
    (title : Close .fine (w.right.title .stable) (z.right.title .stable))
    (d : Within l r z.time) (see : Illumed f z) :
    Brief z.time w.time ∧ Illumed f w ∧ Ev (z.src = w.src) := by
  obtain ⟨s, e⟩ := exact_title (i := 0) a.right.sealed.ticket b.right.sealed.ticket
    (by simpa using! title.real)
  simp only [sub_zero] at s
  simp only [Int.cast_zero, add_zero] at e
  have raw := filter_all _ => (¡a.script).peer ¡b.script ¡p ¡q (¡ClearDay.clear).toTracing
    ((¡a.right.sealed.ticket.node).trans ((¡k).1.trans (¡b.right.sealed.ticket.node).symm))
    (¡e).symm
  rcases ev_or.mp raw with m | dir
  · have spark : Ev (z.spark = w.spark) := by
      filter_upwards [m, a.valid, b.valid, k] with _ m av bv k
      exact congrArg₂ Spark.mk (k.2 _ av rfl _ bv k.1.symm) m.2.2
    have eq : Ev (z.time = w.time) :=
      filter_all _ => by rw [¡(a.stamp m.left), ¡(b.stamp m.right.left), ¡spark]
    refine ⟨Brief.of_eq eq, (b.marked m.right.left).2.shows.mp ?_, ?_⟩
    · uswap (a.marked m.left).2.shows.mpr see
      exact filter_all _ => by rw [¡eq, ¡spark]
    · exact spark.mono fun g => congrArg (·.link.src) g
  · obtain ⟨u, c⟩ := h.reposition d see b.right.sealed.shows.std s b.time dir
    exact ⟨u, c,
      ((h.tag_move d.mem (d.brief u).mem u (a.src see)).eq (b.src c)).mono Option.some.inj⟩

end

/-! ## The train

A path through its arcades, with those seams set at cut times. -/

structure Train extends Spine where
  arc : ℕ → Arc
  deriving Inhabited

variable {k : Hy ℕ} {p : Hy Spine} {s : Hy Train}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

namespace Path
variable (a : Path l r f p)
include a

lemma mem (h : Ev (k ≤ p.n+1)) : Ev (p.seam k ∈ Icc l r) := by
  filter_upwards [h, a.rising, a.left, a.right] with _ h g x y
  rw [← x, ← y]
  exact ⟨g.monotoneOn (Nat.zero_le _) h (Nat.zero_le _), g.monotoneOn h self_mem_Iic h⟩

lemma fst (h : Ev (k ≤ p.n)) : Ev (p.seam k ∈ Icc l r) :=
  a.mem (h.mono fun e => e.trans (Nat.le_succ _))

lemma snd (h : Ev (k ≤ p.n)) : Ev (p.seam (k+1) ∈ Icc l r) :=
  a.mem (h.mono Nat.succ_le_succ)

lemma next (h : Ev (k < p.n)) : Mid (p.seam (k+1)) (p.seam (k+1+1)) f (some (p.node (k+1))) :=
  a.mid h

lemma within (h : Ev (k < p.n)) : Within l r (p.seam (k+1)) :=
  have b := h.mono le_of_lt
  ⟨(a.mid b).long.before (a.fst b).left, (a.next h).long.after (a.snd h).right⟩

lemma bank [BuiltOK] (h : Ev (k ≤ p.n)) : Ev ((p.node k).bank = (p.node 0).bank) := by
  have w : Ev (∀ i < p.n, Adjacent circuit (p.node i) (p.node (i+1))) :=
    ev_forall.mpr fun _ => ev_imp.mpr a.adj
  filter_upwards [h,w,circuit_valid] with _ e w cv
  generalize k = j at *
  induction j with
  | zero => rfl
  | succ j ih => exact ((w j e).reaches.bank cv).symm.trans (ih (le_of_lt e))

end Path

variable [Scope] [Colors] [Ribbons] [Annual] [Drum] [Scale]

structure Runs (τ : Hy Trial) (l r : Hy ℝ) (f : Hy Track) (s : Hy Train) : Prop where
  path : Path l r f s.toSpine
  journey : Journey τ l r f
  arcade {k : Hy ℕ} : Ev (k < s.n) → Arcade τ (s.arc k)
  see {k : Hy ℕ} : Ev (k < s.n) → Illumed f (s.arc k)
  time {k : Hy ℕ} : Ev (k < s.n) → Ev ((s.arc k).time = s.seam (k+1))

end

def Times [Cal.Device] (F : Hy (Finset ℝ)) (s : Hy Train) :=
  ∀ {k : Hy ℕ}, Ev (k < s.n) → Ev (OnMenu F cal.P (s.seam (k+1)))

def cut (p : Spine) (a : ℕ → Arc) : ℕ → ℝ
  | 0 => p.seam 0
  | k+1 => if k < p.n then (a k).time else p.seam (k+1)

def issue (p : Spine) (a : ℕ → Arc) : Train :=
  ⟨{ p with seam := cut p a }, a⟩

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee] [Scale]

lemma Journey.run [Harlequin] (h : Journey τ l r f) (c : Carousel F) (a : Path l r f p) :
    ∃ s : Hy Train, Runs τ l r f s ∧ Times F s := by
  let Q (k : Hy ℕ) (z : Hy Arc) :=
    Arcade τ z ∧ Illumed f z ∧ Brief (p.seam (k+1)) z.time ∧ Ev (OnMenu F cal.P z.time)
  obtain ⟨w, g⟩ := Local.choose (k := YY) Q (by show_local)
  have x {k : Hy ℕ} (e : Ev (k < p.n)) : Q k (w k) :=
    g k (a.std.of_le (e.mono le_of_lt)) (h.arc c (a.within e)
      (a.mid (e.mono le_of_lt)).tail (a.next e).head (a.adj e))
  have eq {k : Hy ℕ} (e : Ev (k < p.n)) : Ev ((w k).time = cut p w (k+1)) :=
    e.mono fun t => (ite_eq_left t).symm
  have move {k : Hy ℕ} (e : Ev (k ≤ p.n+1)) :
      Brief (p.seam k) (cut p w k) ∧ Ev (cut p w k ∈ Icc l r) := by
    by_cases z : Ev (0 < k ∧ k ≤ p.n)
    · have t : Ev (k-1 < p.n) := z.mono fun _ => by omega
      have b := ((x t).2.2.1.trans (Brief.of_eq (eq t)))
      have m := ((a.within t).brief b).mem
      constructor
      · uswap b; exact z.mono fun q => by rw [Nat.sub_add_cancel q.1]
      · filter_upwards [m,z] with _ m z; rwa [Nat.sub_add_cancel z.1] at m
    · have t : Ev (p.seam k = cut p w k) := by
        filter_upwards [ev_not.mpr z] with _ g
        cases e : k
        · rfl
        · rw [cut, ite_eq_right (by omega)]
      exact ⟨Brief.of_eq t, filter_all _ => ¡t ▸ ¡(a.mem e)⟩
  refine ⟨issue p w, ⟨⟨a.std, a.left, ?_, ?_, a.adj⟩, h, fun e => (x e).1,
    fun e => (x e).2.1, eq⟩, ?_⟩
  · change Ev (cut p w (p.n+1) = r)
    simpa [cut] using! a.right
  · intro k e
    change Ev (k ≤ p.n) at e
    obtain ⟨b, m⟩ := move (e.mono fun t => t.trans (Nat.le_succ _))
    obtain ⟨d, n⟩ := move (e.mono Nat.succ_le_succ)
    exact ⟨(b.symm.long (a.mid e).long).brief d, h.floats.tag_move (a.fst e) m b (a.mid e).head,
      h.floats.tag_move (a.snd e) n d (a.mid e).tail⟩
  · intro k e
    change Ev (OnMenu F cal.P (cut p w (k+1)))
    exact filter_all _ => ¡(eq e) ▸ ¡((x e).2.2.2)

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons]

class Orrery : Prop where
  marquee : Marquee
  clear : ClearDay
  carousel : ∃ F : Hy (Finset ℝ), Carousel F
  run [Scale] {τ : Hy Trial} {l r : Hy ℝ} {f : Hy Track} {F : Hy (Finset ℝ)} {p : Hy Spine} :
    Journey τ l r f → Carousel F → Path l r f p →
    ∃ s : Hy Train, Runs τ l r f s ∧ Times F s

theorem makeOrrery [Marquee] [ClearDay] [WingAPI] [Harlequin] : Orrery :=
  ⟨inferInstance, inferInstance, carousel, Journey.run⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeOrrery

end

namespace Orrery
attribute [scoped instance] marquee clear
end Orrery

open scoped Orrery

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Journey.train (h : Journey τ l r f) (d : Long l r) (x : Head l f (some n)) :
    ∃ s : Hy Train, Runs τ l r f s :=
  have ⟨_, c⟩ := Orrery.carousel
  have ⟨_, a⟩ := h.floats.spine d x
  have ⟨_, b, _⟩ := Orrery.run h c a
  ⟨_, b⟩
end

/-! ## Scans -/

section
variable {b : Hy ℕ}

lemma ev_zero_le (k : Hy ℕ) : Ev (0 ≤ k) := .of_forall (Nat.zero_le _)

lemma ev_refl {X : Type*} [Preorder X] (x : Hy X) : Ev (x ≤ x) := .of_forall le_rfl

lemma ev_lt_le {X : Type*} [Preorder X] {x y : Hy X} (h : Ev (x < y)) : Ev (x ≤ y) :=
  h.mono le_of_lt

lemma scan_up (s : Std YY b) (Q : Hy ℕ → Prop) (loc : Local YY Q)
    (q : Q 0) (step : ∀ j : Hy ℕ, Ev (j < b) → Q j → Q (j+1))
    (e : Ev (k ≤ b)) : Q k := by
  have a : Local YY (fun j : Hy ℕ => Ev (j ≤ b) → Q j) := .imp (by show_local) loc
  exact a.induction (fun _ => q) (fun j _ ih t => step j t (ih (ev_lt_le t)))
    k (s.of_le e) e

lemma scan_down (s : Std YY b) (Q : Hy ℕ → Prop) (loc : Local YY Q)
    (q : Q b) (step : ∀ j : Hy ℕ, Ev (j < b) → Q (j+1) → Q j)
    (e : Ev (k ≤ b)) : Q k := by
  obtain ⟨r, -, h⟩ := loc.standardize
  have a : Ev (∀ j < b, r (j+1) → r j) :=
    ev_forall.mpr fun j => ev_imp.mpr fun g => ev_imp.mpr fun ih =>
      (h j (s.of_le (ev_lt_le g))).mp (step j g ((h _ (s.of_le g)).mpr ih))
  apply (h k (s.of_le e)).mpr
  exact filter_all _ => Nat.decreasingInduction ¡a ¡((h _ s).mp q) ¡e

end

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope] [Scale]

def Seat (τ : Hy Trial) (n : Hy Node) (t : Hy ℝ) (f : Hy Track) (e : End) (x : Hy Still) :=
  Ticket τ n e x ∧ Shows e x t f

def Booth (τ : Hy Trial) (n : Hy Node) (t : Hy ℝ) (f : Hy Track) (e : End) (a : Hy Foil) :=
  Coat e τ n a ∧ Shows e a.still t f

variable {a : Hy Foil}

lemma Booth.seat (h : Booth τ n t f e a) : Seat τ n t f e a.still :=
  ⟨h.1.sealed.ticket, h.2⟩

lemma Booth.opened (h : Booth τ n t f e a) : Opened a.still :=
  h.1.sealed.opened

lemma Seat.swap (h : Seat τ n t f e x) (e' : Ev (n = m)) (g : Ev (t = u)) :
    Seat τ m u f e x := by
  unfold Seat at *
  constructor
  · uswap h.1
    exact e'
  · uswap h.2
    exact g

lemma Booth.swap (h : Booth τ n t f e a) (e' : Ev (n = m)) (g : Ev (t = u)) :
    Booth τ m u f e a := by
  unfold Booth at *
  constructor
  · uswap h.1
    exact e'
  · uswap h.2
    exact g

lemma Seat.tag [Sky] [EndAPI] (h : Seat τ n t f e x) : Tag e t f (some n) :=
  h.1.tag h.2

namespace Train

abbrev lSeat (s : Hy Train) (τ : Hy Trial) (f : Hy Track) (k : Hy ℕ) :=
  Seat τ (s.node k) (s.seam k) f .stable

abbrev rSeat (s : Hy Train) (τ : Hy Trial) (f : Hy Track) (k : Hy ℕ) :=
  Seat τ (s.node k) (s.seam (k+1)) f .unstable

abbrev lBooth (s : Hy Train) (τ : Hy Trial) (f : Hy Track) (k : Hy ℕ) :=
  Booth τ (s.node k) (s.seam k) f .stable

abbrev rBooth (s : Hy Train) (τ : Hy Trial) (f : Hy Track) (k : Hy ℕ) :=
  Booth τ (s.node k) (s.seam (k+1)) f .unstable

end Train
end

def MainLine (τ : Hy Trial) (s : Hy Train) := Slotted τ (s.node 0)

lemma Slotted.bank (h : Slotted τ n) (eq : Ev (n.bank = m.bank)) : Slotted τ m :=
  filter_all _ => by rw [← ¡eq]; exact ¡h

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Runs
variable (a : Runs τ l r f s)
include a

lemma trip (j : Ev (k ≤ s.n)) : Journey τ (s.seam k) (s.seam (k+1)) f :=
  a.journey.part (a.path.fst j).left (a.path.mid j).long.le (a.path.snd j).right

lemma src (j : Ev (k < s.n)) : Ev ((s.arc k).src = s.node k) := by
  have g : Tail (s.seam (k+1)) f (some (s.arc k).src) := by
    uswap (a.arcade j).src (a.see j); exact a.time j
  exact (g.eq (a.path.mid (ev_lt_le j)).tail).mono Option.some.inj

lemma dst (j : Ev (k < s.n)) : Ev ((s.arc k).dst = s.node (k+1)) := by
  have g : Head (s.seam (k+1)) f (some (s.arc k).dst) := by
    uswap (a.arcade j).dst (a.see j); exact a.time j
  exact (g.eq (a.path.next j).head).mono Option.some.inj

lemma inArc (j : Ev (k < s.n)) : Train.rBooth s τ f k (s.arc k).l :=
  Booth.swap ⟨(a.arcade j).left, (a.arcade j).show_left (a.see j)⟩ (a.src j) (a.time j)

lemma outArc (j : Ev (k < s.n)) : Train.lBooth s τ f (k+1) (s.arc k).r :=
  Booth.swap ⟨(a.arcade j).right, a.see j⟩ (a.dst j) (a.time j)

lemma start (h : Seat τ n l f .stable x) : Ev (n = s.node 0) :=
  (h.tag.eq a.path.first).mono Option.some.inj

lemma stop (h : Seat τ n r f .unstable x) : Ev (n = s.node s.n) :=
  (h.tag.eq a.path.last).mono Option.some.inj

lemma enter (h : Seat τ n l f .stable x) : Train.lSeat s τ f 0 x :=
  h.swap (a.start h) (a.path.left.mono Eq.symm)

lemma leave (h : Seat τ n r f .unstable x) : Train.rSeat s τ f s.n x :=
  h.swap (a.stop h) (a.path.right.mono Eq.symm)

lemma passage (j : Ev (k ≤ s.n)) (x' : Train.lSeat s τ f k x) (y' : Train.rSeat s τ f k y) :
    Passage τ (s.node k) (s.seam k) (s.seam (k+1)) f x y :=
  ⟨x'.1, y'.1, x'.2, y'.2, (a.trip j).clean, (a.path.mid j).long⟩

lemma match_pass (j : Ev (k ≤ s.n)) (x' : Train.lSeat s τ f k x) (y' : Train.rSeat s τ f k y)
    (ox : Opened x) (oy : Opened y) : Matched τ (s.node k) x y :=
  (a.passage j x' y').matched a.journey.left.cabin ox oy

lemma main_start (h : Seat τ n l f .stable x) (b : Slotted τ n) : MainLine τ s :=
  b.bank ((a.start h).mono (congrArg Node.bank))

lemma main_stop (h : Seat τ n r f .unstable x) (b : Slotted τ n) : MainLine τ s :=
  (b.bank ((a.stop h).mono (congrArg Node.bank))).bank (a.path.bank (ev_refl _))

variable (line : MainLine τ s)
include line

lemma slot (j : Ev (k ≤ s.n)) : Slotted τ (s.node k) :=
  Slotted.bank line ((a.path.bank j).mono Eq.symm)

lemma ticket_pair (j : Ev (k ≤ s.n)) (x' : Train.lSeat s τ f k x) (y' : Train.rSeat s τ f k y)
    (ox : Opened x) (oy : Opened y) :
    Ev (Carries x y ∧ y.title .unstable = x.title .stable + τ.N (s.node k).bank) :=
  (a.match_pass j x' y' ox oy).carries x'.1 y'.1 (a.slot line j)

lemma forward (x' : Train.lSeat s τ f 0 x) (ox : Opened x) (X : Ev (Whole .stable x))
    (j : Ev (k ≤ s.n)) :
    ∀ y : Hy Still, Train.rSeat s τ f k y → Opened y → Ev (Tagged .unstable .unstable y) := by
  refine scan_up a.path.std
    (fun k => ∀ y : Hy Still, Train.rSeat s τ f k y → Opened y → Ev (Tagged .unstable .unstable y))
    (by show_local) ?_ ?_ j
  · intro y y' oy
    exact filter_all _ => ((¡(a.ticket_pair line (ev_zero_le _) x' y' ox oy)).1.tagged _).mpr
      ((¡X).tagged _)
  · intro _ g ih y y' oy
    have p := a.inArc g
    have q := a.outArc g
    exact filter_all _ => ((¡(a.ticket_pair line g q.seat y' q.opened oy)).1.tagged _).mpr
      ((¡((a.arcade g).script)).forward ¡(ih _ p.seat p.opened))

lemma fired (x' : Train.lSeat s τ f 0 x) (ox : Opened x) (X : Ev (Whole .stable x))
    (j : Ev (k < s.n)) : Ev (s.arc k).Fired :=
  a.forward line x' ox X (ev_lt_le j) _ (a.inArc j).seat (a.inArc j).opened

lemma backward (y' : Train.rSeat s τ f s.n y) (oy : Opened y) (Y : Ev (Whole .unstable y))
    (j : Ev (k ≤ s.n)) :
    ∀ x : Hy Still, Train.lSeat s τ f k x → Opened x → Ev (Tagged .stable .stable x) := by
  refine scan_down a.path.std
    (fun k => ∀ x : Hy Still, Train.lSeat s τ f k x → Opened x → Ev (Tagged .stable .stable x))
    (by show_local) ?_ ?_ j
  · intro x x' ox
    exact filter_all _ => ((¡(a.ticket_pair line (ev_refl _) x' y' ox oy)).1.tagged _).mp
      ((¡Y).tagged _)
  · intro _ g ih x x' ox
    have p := a.inArc g
    have q := a.outArc g
    exact filter_all _ => ((¡(a.ticket_pair line (ev_lt_le g) x' p.seat ox p.opened)).1.tagged _).mp
      ((¡((a.arcade g).script)).backward ¡(ih _ q.seat q.opened))

lemma marked (x' : Train.lSeat s τ f 0 x) (ox : Opened x) (X : Ev (Whole .stable x))
    (y' : Train.rSeat s τ f s.n y) (oy : Opened y) (Y : Ev (Whole .unstable y))
    (j : Ev (k < s.n)) : Ev (s.arc k).marked := by
  let Q (i : Hy ℕ) := ∀ x : Hy Still, Train.lSeat s τ f i x → Opened x → Ev (Whole .stable x)
  have force {i : Hy ℕ} (g : Ev (i < s.n)) (q : Q (i+1)) : Ev (s.arc i).marked :=
    have p := a.outArc g
    filter_all _ => (¡((a.arcade g).script)).forced ¡(a.fired line x' ox X g)
      (¡ClearDay.clear).toTracing ¡(q _ p.seat p.opened)
  refine force j (scan_down a.path.std Q (by show_local) ?_ ?_ j)
  · intro x x' ox
    exact filter_all _ => (¡(a.ticket_pair line (ev_refl _) x' y' ox oy)).1.whole.mp ¡Y
  · intro _ g q x x' ox
    have p := a.inArc g
    exact filter_all _ => (¡(a.ticket_pair line (ev_lt_le g) x' p.seat ox p.opened)).1.whole.mp
      ((¡((a.arcade g).script)).dye ¡(force g q)).1

end Runs
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

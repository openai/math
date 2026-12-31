module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserRayPlacement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathFlightProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.PoolPairs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Continuing the light

A fleet is launched in the shrinking chamber. Run it on through the
belt into the expanding chamber.

Use course geometry in the *filled* metric. Think of taking the
null cones of a chronological family of vertices in the shrinking
chamber: in the expanding chamber the different rays from each such
cone don't meet, and neither do rays from two different cones. With
the flight estimates this gives our long, nonfocusing beams.

This file sets up the rays, matches them to west labels on the belt,
and handles nonintersections accounting for echoes (the chronological
condition on the launches is arranged separately).
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

-- Keep a common API context across a stage.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray

open Set Filter Stabilization.Branching.Cal SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Cyl Stabilization.Branching.Cyl Bichar Ultra Geometry
open PRS PRS.Flight
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

structure Rig where
  φ : Farm
  s : Show φ.θ
  n : ℕ
  J : Fin n → Node
  shape : Shape n

namespace Rig

variable (a : Rig)

abbrev shell := a.s.site.shell

abbrev fake := a.shell.f

abbrev air := gout true a.fake
abbrev east := a.s.site.e
abbrev level := a.φ.θ.S / 2
abbrev fleet := packet a.s a.J a.shape

abbrev step := a.fleet.step
abbrev init := a.fleet.sky

def ray (i : Fin a.n) (l : Label) : Sky := turnSky (a.init i l)

def fly (i : Fin a.n) (l : Label) : ℝ → Sky :=
  sky a.fake false true (a.ray i l)

def cross (i : Fin a.n) (l : Label) : ℝ → ℝ :=
  Flight.cross a.fake false true (a.ray i l)

abbrev entry (i : Fin a.n) (l : Label) : ℝ := a.cross i l Flight.radius

def hit (i : Fin a.n) (p : Label × ℝ) : V 4 := (a.fly i p.1 p.2).1

structure Goes (i : Fin a.n) (l : Label) (t : ℝ) : Prop where
  label : l ∈ a.fleet.labels
  after : a.entry i l ≤ t

def path (i : Fin a.n) (k : ℤ) (p : Label × ℝ) : V 4 := a.hit i p + a.step k

/-- Launches chronological in filled metric in the west chamber.
Here `k` shifts the west event (east sees the opposite shift). -/
def Dated : Prop :=
  ∀ (i j : Fin a.n) (l l' : Label), l ∈ a.fleet.labels → l' ∈ a.fleet.labels → ∀ k : ℤ,
    let x := (a.init i l).1
    let y := (a.init j l').1 + a.step k
    (i = j ∧ k = 0 ∧ x = y) ∨ Chrono a.fake false x y ∨ Chrono a.fake false y x

structure Ready [SiteCore] : Prop where
  route : Route a.φ (Cal.cap false) a.s a.J a.shape
  header : Header a.φ (Cal.cap false) a.shell
  dated : a.Dated

variable {a} {i j : Fin a.n} {l l' : Label} {s t : ℝ}

lemma fly_t : (a.fly i l t).t = t := sky_t ..

lemma hit_time (p : Label × ℝ) : a.hit i p 0 = p.2 := fly_t

/-- A periodic closed cylinder with room for all expanding rays. -/
def clear : Set (V 4) := {x | rad (sp x) ∈ Icc 0.09 Flight.radius}

lemma ring_rad : Flight.radius ∈ ringSet :=
  right_mem_Icc.mpr (enter_range.2.le.trans (by norm_num [Flight.radius]))

namespace Ready

variable [SiteCore] [HeaderWorld] [HeaderFace] [LensAPI]
  [Course.API] [Flight.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]

variable (h : a.Ready)
include h

lemma course : Course a.level a.shell.p a.fake := h.header.course

lemma laws : Laws a.fake a.shell.p := h.course.laws

lemma nav (i) (hl : l ∈ a.fleet.labels) :
    Nav a.φ (Cal.cap false) a.shell (a.init i l) :=
  (h.route.spray i (Fleet.le_wide hl)).toNav

lemma full : a.fleet.Full (order a.φ) (source a.shell) := h.route.full

lemma cast (i) (hl : l ∈ a.fleet.labels) :
    Cast a.level a.shell.p a.fake false (a.init i l) :=
  have c := (h.nav i hl).beam.sight
  ⟨⟨h.course.toBasic, h.header.track _ c.tube⟩, c.ne⟩

lemma ok (i) (hl : l ∈ a.fleet.labels) : OK a.fake false (a.ray i l) := by
  have c := h.cast i hl
  constructor
  · simpa only [Rig.ray, turnSky_fst, sp_taus] using c.track
  · simpa only [Rig.ray, turnSky_snd, neg_ne_zero] using c.ne

lemma profile (i) (hl : l ∈ a.fleet.labels) : Profile a.fake false (a.ray i l) :=
  h.laws.profile (h.ok i hl)

lemma point (g : a.Goes i l t) : Flight.At a.fake false true (a.ray i l) t :=
  (h.profile i g.label).point true g.after

/-! ## Expansion between clean metrics -/

lemma horizon : Flight.sheet a.fake true = a.shell.rev.sheet :=
  h.course.toBasic.sheet_eq_of_valid h.header.rev.front.setting_f.valid fun t x =>
    (h.header.rev.front.band t x).2.le.trans (by norm_num [Flight.radius])

lemma outside (g : a.Goes i l t) :
    0 < a.shell.rev.sheet.gap (revT (a.hit i (l, t))) := by
  have hs := reached (b := false) g.after
  rw [Rig.ray, turnSky_twice] at hs
  rw [← h.horizon, hit, fly, sky, ite_eq_right (by decide : true ≠ false), turnSky_fst,
    Rig.ray, turnSky_twice, show taus = revT from rfl, revT_revT]
  exact (h.cast i g.label).outside hs

lemma in_clear (g : a.Goes i l t) : a.hit i (l, t) ∈ clear := by
  refine ⟨?_, (h.point g).rad_le⟩
  rw [← sp_revT]
  exact le_trans ((show (0.09 : ℝ) < 0.0995 by norm_num).trans
    (h.header.rev.front.band _ _).1).le (sub_pos.mp (h.outside g)).le

lemma echo_air : Function.Periodic a.air (tx a.shell.P 0) :=
  h.header.echo_f.gout true

lemma sliced {x} (hx : rad (sp x) ≤ Flight.radius) : Sliced (a.air x) :=
  (out_in a.fake true).sliced (h.course.sliced (by change rad (sp (taus x)) ≤ _; simpa))

omit h in
lemma air_ge : a.air = geP a.fake := by
  funext x
  rw [geP_mirror, air, gout_eq, revMet]
  rfl

lemma clean {x} (hx : x ∈ clear) : a.air =ᶠ[𝓝 x] a.east := by
  have hy : rad (sp (revT x)) ∈ Icc 0.09 Flight.radius := by rw [sp_revT]; exact hx
  have c : a.shell.rev.i =ᶠ[𝓝 (revT x)] a.shell.rev.fi :=
    (Shell.notMem_dirty (hy.2.trans (by norm_num [Flight.radius]))).mp fun d =>

      (show rad _ < _ from h.header.clean_rev d).not_ge
        (h.header.farm.rho_lt.le.trans ((by norm_num : (0.001 : ℝ) ≤ 0.09).trans hy.1))
  change a.air =ᶠ[𝓝 x] geP a.shell.g
  rw [air_ge, geP_mirror, geP_mirror]
  filter_upwards [contDiff_revT.continuous.continuousAt.eventually c] with y hy
  exact congrArg (fun z => pull z revM) hy.symm

lemma clear_cd {x} (hx : x ∈ clear) :
    ContDiffAt ℝ ((order a.φ + 10 : ℕ) : ℕ∞ω) a.air x :=
  (contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hy => (h.route.high.contDiffAt hy).contDiffWithinAt) .f).contDiffAt.congr_of_eventuallyEq
      (h.clean hx)

lemma period_eq : a.shell.P = a.s.P := h.route.period_eq

/-! ## Belt -/

variable {r : ℝ} {x y : V 4}

lemma west (i) (hl : l ∈ a.fleet.labels) (hr : r ∈ ringSet)
    (lt : r < 0.134) (hy : rad (sp y) = r) :
    (∃ b, a.fleet.On i b l y) ↔
      (home a.fake false (a.init i l) (pass a.fake false (a.init i l) r)).1 = y := by
  have c := (h.cast i hl).start
  have p := c.crossed hr
  have n := h.nav i hl
  constructor
  · rintro ⟨b, hb⟩
    have av := n.vi.fake.mp (n.chamber_iff.mp hb.via).1
    have e : (home a.fake false (a.init i l) (y 0)).1 = y := at_via av
    have t := (p.eq av.through.lives).mp (by rw [e]; exact hy)
    rwa [← t]
  intro e
  have gone := confined p.base (show Sector.R ∈ belt by constructor <;> norm_num [Sector.R])
    p.run (n.launch_radius.le.trans (by norm_num [Sector.R]))
    (p.rad.le.trans (lt.le.trans (by norm_num [Sector.R])))
  have av : Via a.shell.fi (Geometry.shell 0 Sector.R) (a.init i l) y :=
    e ▸ via_at (gone.mono (fun _ hx => ⟨rad_nonneg _, hx⟩))
  have via := n.chamber_iff.mpr ⟨n.vi.fake.mpr av, hy.trans_lt lt⟩
  have te : y 0 = pass a.fake false (a.init i l) r := by rw [← e]; rfl
  obtain ⟨b, hb⟩ := Fleet.exists_pass hl via.through (te.trans_gt (c.lt_pass hr)).ne'
  exact ⟨b, hb, at_via via⟩

open World

omit h in
lemma is_belt (hx : radF (sp x) ∈ Ioo 0.113 0.134) : OnBelt (radF (sp x)) :=
  ⟨lt_trans (by norm_num) hx.1, lt_trans hx.2 (by norm_num)⟩

omit h in
lemma inv_eq : invR = rflip := by
  funext r; rw [invR, rflip, show (0.125 : ℝ)^2 = 0.015625 by norm_num]

lemma seam (i) (hl : l ∈ a.fleet.labels) (hr : r ∈ ringSet) :
    ofI (home a.fake false (a.init i l) (pass a.fake false (a.init i l) r)).1 =
      ofF (a.hit i (l, a.cross i l (invR r))) := by
  have e := ((h.profile i hl).crosses false hr).put_eq
  conv_lhs at e =>
    rw [cross_home, sky_home, neg_neg, Rig.ray, turnSky_twice,
      putAt, turnSky_fst, taus_taus]
  exact e

lemma belt_base (i) (hl : l ∈ a.fleet.labels)
    (hx : radF (sp x) ∈ Ioo 0.113 0.134) :
    (∃ b, a.fleet.On i b l (switchF x)) ↔
    ∃ t, a.Goes i l t ∧ a.hit i (l, t) = x := by
  have hr : radF (sp x) ∈ ringSet :=
    ⟨(enter_range.2.trans hx.1).le, hx.2.le.trans (by norm_num [Flight.radius])⟩
  have ra : rad (sp x) = invR (radF (sp x)) := by
    have lb := le_rad_of_radF_le (hx.2.le.trans (by norm_num))
    rw [inv_eq, radF_eq lb.le, rflip_rflip]
  have hb := is_belt hx
  have inj := Function.LeftInverse.injective toF_ofF
  rw [h.west i hl hr hx.2 (rad_switchF hb), ← Cyl.injective_ofI.eq_iff,
    ofI_switchF hb, h.seam i hl hr, inj.eq_iff]
  constructor
  · exact fun e => ⟨_, ⟨hl, ((h.profile i hl).crosses true (invR_mem hr)).ge⟩, e⟩
  rintro ⟨t, g, e⟩
  have eq : a.cross i l (invR (radF (sp x))) = t :=
    ((h.point g).rad_eq_iff (invR_mem hr)).mp
      (show rad (sp (a.hit i (l, t))) = _ by rw [e]; exact ra)
  rwa [eq]

lemma belt (i k) (hl : l ∈ a.fleet.labels)
    (hx : radF (sp x) ∈ Ioo 0.113 0.134) :
    (∃ b, a.fleet.Echo i (-k) b l (switchF x)) ↔
    ∃ t, a.Goes i l t ∧ a.path i k (l, t) = x := by
  have h' : radF (sp (x + a.fleet.step (-k))) ∈ Ioo 0.113 0.134 := by
    rwa [sp_add, Fleet.sp_step, add_zero]
  simp only [Fleet.Echo, ← switchF_add (a.fleet.sp_step (-k)), h.belt_base i hl h']
  simp only [path, step, Fleet.step_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]

/-! ## Disjointness -/

lemma same_vertex (g : a.Goes i l t) (g' : a.Goes i l' t)
    (eq : a.hit i (l, t) = a.hit i (l', t))
    (he : (a.init i l).1 = (a.init i l').1) :
    l = l' := by
  obtain ⟨r, hr, hp⟩ := h.laws.unique (h.ok i g.label) (h.ok i g'.label)
    (by simp only [Rig.ray, turnSky_fst, he])
    ⟨g.after, g'.after, eq⟩ (by simp)
  simp only [Rig.ray, turnSky_snd, smul_neg, neg_inj] at hp
  have et : (a.fleet.sky i l).t = (a.fleet.sky i l').t := congrFun he 0
  have ep : (a.fleet.sky i l').phase = rescale r (a.fleet.sky i l).phase :=
    Prod.ext (congrArg sp he.symm) hp
  obtain ⟨u, hu⟩ := exists_lt (a.fleet.sky i l).t
  have e : a.fleet.place i l u = a.fleet.place i l' u := by
    simp only [Fleet.place, Fleet.fly, Sky.atTime, et, ep, ray_rescale hr]; rfl
  have b := (h.full.past i g.label hu).on.echo
  rw [e] at b
  exact (h.full.unique b (h.full.past i g'.label (hu.trans_eq et)).on.echo).2.2.2

omit h in
lemma excludes {n p : ℕ} {f : Fabric} {u v : Sky}
    (U : Cast n p f false (turnSky u))
    (V : Cast n p f false (turnSky v))
    (m : Meet f false false true u v t) :
    ¬ Chrono f false (turnSky u).1 (turnSky v).1 := by
  intro c
  apply U.away_exclusive V c (reached m.left) (reached m.right)
  simpa only [sky, ite_eq_right (by decide : true ≠ false), turnSky_fst, taus_taus]
    using congrArg taus m.eq

lemma clash {k : ℤ} (g : a.Goes i l t) (g' : a.Goes j l' s)
    (e : a.hit i (l, t) = a.hit j (l', s) + a.step k) :
    i = j ∧ k = 0 ∧ l = l' ∧ t = s := by
  let T : ℝ := k * a.s.P
  have et : t = s + T := by simpa only [Pi.add_apply, hit_time] using! congrFun e 0
  let v := Sky.shift T (a.ray j l')
  have echo : EchoLaw a.fake T :=
    (show Cyl.shift (k*a.shell.p) = T by
      rw [Cyl.shift_mul, show Cyl.shift (a.shell.p : ℤ) = a.s.P from h.period_eq]) ▸ h.laws.echo k
  have m : Meet a.fake false false true (a.ray i l) v t := by
    refine ⟨g.after, ?_, ?_⟩
    · rw [echo.cross (h.ok j g'.label) true _ ring_rad, et]
      gcongr
      exact g'.after
    · refine e.trans ?_
      rw [et, echo.sky (h.ok j g'.label) true _ g'.after]; rfl
  have u : turnSky (a.ray i l) = a.init i l := turnSky_twice _
  have vEq : turnSky v = Sky.shift (-T) (a.init j l') := by
    unfold v; rw [turn_shift, Rig.ray, turnSky_twice]
  have vEv : (turnSky v).1 = (a.init j l').1 + a.step (-k) := by
    rw [vEq, step, Fleet.step, Int.cast_neg, neg_mul]
    rfl
  have U : Cast a.level a.shell.p a.fake false (turnSky (a.ray i l)) :=
    u.symm ▸ h.cast i g.label
  have V : Cast a.level a.shell.p a.fake false (turnSky v) := by
    have c := h.cast j g'.label
    exact ⟨⟨c.toBasic, by rw [vEv, sp_add, step, Fleet.sp_step, add_zero]; exact c.track⟩,
      by rw [vEq]; exact c.ne⟩
  have c₁ := excludes U V m
  have c₂ := excludes V U m.symm
  rw [u, vEv] at c₁ c₂
  obtain ⟨rfl, k0, c⟩ := (h.dated i j l l' g.label g'.label (-k)).resolve_right
    (not_or.mpr ⟨c₁, c₂⟩)
  obtain rfl := neg_eq_zero.mp k0
  have te : t = s := by simpa [T] using et
  clear et
  subst t
  simp [step] at c e
  exact ⟨rfl, rfl, h.same_vertex g g' e c, rfl⟩

lemma unique {k k' : ℤ} (g : a.Goes i l t) (g' : a.Goes j l' s)
    (e : a.path i k (l, t) = a.path j k' (l', s)) :
    i = j ∧ k = k' ∧ l = l' ∧ t = s := by
  obtain ⟨ij, d, r⟩ := h.clash (k := k' - k) g g' (by
    rw [sub_eq_add_neg, step, Fleet.step_add, Fleet.step_neg, ← add_assoc,
      ← sub_eq_add_neg, eq_sub_iff_add_eq]
    exact e)
  exact ⟨ij, (sub_eq_zero.mp d).symm, r⟩

end Ready

/-! ## Narrow to chronological launch arcs -/

section

lemma axis [Lor.PathCalc] (r : Route a.φ (Cal.cap false) a.s a.J a.shape)
    (hl : l ∈ a.fleet.labels) (hm : l' ∈ a.fleet.labels) (lt : l.1 < l'.1) :
    Chrono a.fake false (a.init i l).1 (a.init i l').1 := by
  let q := a.fleet.center i
  have sub : Icc l.1 l'.1 ⊆ {t | |t| < a.fleet.maxT} :=
    fun _ ht => abs_lt.mpr
      ⟨(abs_lt.mp (r.ok.label_time hl)).1.trans_le ht.1,
        ht.2.trans_lt (abs_lt.mp (r.ok.label_time hm)).2⟩
  have in_core (t) (ht : t ∈ Icc l.1 l'.1) :
      rad (sp (q t)) < 0.001 ∧ q t ∉ a.shell.dirty := by
    have c : q t ∈ a.fleet.collision :=
      Fleet.mem_collision ⟨_, by simpa [dia] using sub ht, a.fleet.chart_center i t⟩
    have h := r.collision (subset_closure c)
    exact ⟨h.1.trans r.small, h.2⟩
  have ax (t) (ht : t ∈ Icc l.1 l'.1) := r.ok.axis i t (sub ht)
  apply Lor.Chron.of_deriv (q := q) lt
  · exact fun t ht => ((ax t ht).cd_center.comp t
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  · exact fun t ht => ⟨rad_nonneg _, (in_core t ht).1.le.trans (by norm_num [Flight.radius])⟩
  · intro t ht
    change (Cone.ofSlice (a.shell.fi (q t))).time (deriv q t)
    have eq := (Shell.notMem_dirty ((in_core t ht).1.le.trans (by norm_num))).mp (in_core t ht).2
    have d : deriv q t = sliceNormal (a.shell.i (q t)) := (ax t ht).center_velocity.deriv
    rw [d, ←eq.self_of_nhds]
    exact (ax t ht).sliced.sliceNormal_time

def Succession (a : Rig) : Prop :=
  ∀ (i j : Fin a.n) (l l'), l ∈ a.fleet.labels → l' ∈ a.fleet.labels →
    let x := (a.init i l).1
    let y := (a.init j l').1
    let C := Chrono a.fake false
    C x (y + a.step 1) ∧ C (y + a.step (-1)) x ∧
    (i ≠ j → C x y ∨ C y x)

lemma ready [SiteCore] [HeaderWorld] [Sheet.ArenaAPI] [Sheet.BasinAPI] [Lor.PathCalc]
    (r : Route a.φ (Cal.cap false) a.s a.J a.shape) (h : Header a.φ (Cal.cap false) a.shell) (c : a.Succession) :
    a.Ready := by
  refine ⟨r, h, ?_⟩
  intro i j l m hl hm k x y
  let z := (a.init j m).1
  have deck : Deck a.level a.shell.p a.fake false (sp z) :=
    ⟨h.course.toBasic, h.track _ (r.spray j (Fleet.le_wide hm)).strict.le⟩
  have per : 0 < a.s.P := r.period_eq ▸ r.period

  have rail {g d : ℤ} (lt : g < d) :
      Chrono a.fake false (z + a.step g) (z + a.step d) := by
    rw [← tx_sp (z + _), ← tx_sp (z + a.step d), sp_add, sp_add, step,
      Fleet.sp_step, Fleet.sp_step, add_zero]
    exact deck.vertical (add_lt_add_right
      (mul_lt_mul_of_pos_right (Int.cast_lt.mpr lt) per) _)
  obtain ⟨next, prev, p⟩ := c i j l m hl hm
  subst x y
  rcases show k = 0 ∨ 1 ≤ k ∨ k ≤ -1 by omega with rfl|kp|kn
  · rw [step, Fleet.step_zero, add_zero]
    by_cases he : i = j
    · subst j
      rcases lt_trichotomy l.1 m.1 with lt|eq|gt
      · exact .inr (.inl (axis r hl hm lt))
      · exact .inl ⟨rfl, rfl, congrArg (a.fleet.center i) eq⟩
      · exact .inr (.inr (axis r hm hl gt))
    exact .inr (p he)
  · right; left
    rcases kp.eq_or_lt with rfl | kp
    · exact next
    exact Lor.Chron.trans next (rail kp)
  · right; right
    rcases kn.eq_or_lt with rfl | kn
    · exact prev
    exact Lor.Chron.trans (rail kn) prev

end

end Rig

section
open Stabilization.Branching.Stab.Port.Control

variable [SiteCore] [HeaderWorld] [Lor.PathTheory]

lemma chron_open {φ : Farm} {g : Shell} {r}
    (h : Header φ r g) {x y : V 4}
    (p : g.sheet.Pair g.fi Sector.R 1 x y)
    {u v : Hy (V 4)}
    (hu : Near (𝓝 x) u) (hv : Near (𝓝 y) v) : Ev (Chrono g.f false u v) := by
  let D := {x : V 4 | rad (sp x) < Flight.radius}
  let M := Lor.ofSlice g.fi
  have c : M.Chron D x y :=
    (p.chron.resolve_right (by rintro ⟨e, _⟩; norm_num at e)).2.mono
      (fun _ hx => hx.2.trans_lt (by norm_num [Sector.R, Flight.radius]))
  have op : IsOpen D := isOpen_Iio.preimage (continuous_rad.comp continuous_sp)
  have good : M.GoodOn D :=
    Lor.goodOn_ofSlice
      (fun x (hx : rad (sp x) < _) => h.course.sliced (b := false) hx.le)
      h.cd_fi.continuous.continuousOn
  exact ((hu.tendsto.prodMk_nhds hv.tendsto).eventually (c.eventually good op)).mono
    (fun _ h => h.mono fun _ hx => ⟨rad_nonneg _, le_of_lt hx⟩)

variable [Port.Control.Base] [Requested] [PoolAPI] [PoolPairsAPI]
  [Sheet.BasinAPI] [Sheet.ArenaAPI] [LensAPI] [LocalTheory] [Node.Theory] [ChangeAPI]
variable {e : Env}

local notation "b" => Port.Control.Base.show0 e

variable {J : Base.Port e → Node} {q : Hy (Shape (Base.count e))}

def fromPool (J : Base.Port e → Node) (q : Shape (Base.count e)) : Rig :=
  ⟨e.farm, b, _, fun i => J (.inl i), q⟩

local notation "a" => fromPool J q

lemma pool_ready (he : Requested.valid e)
    (hd : Header e.farm (Cal.cap false) (b).site.shell)
    (hz : J ∈ Base.pool e)
    (d : Draft e.farm (Cal.cap false) b (fun i => J (.inl i)) q) : Ev (a).Ready := by
  suffices Ev (a).Succession from
    (d.route.and this).mono fun h => Rig.ready h.1 hd h.2
  unfold Rig.Succession
  -- Freeze both indices
  change Ev (∀ i j : Fin (Base.count e), _)
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ev_forall.mpr fun l => ev_forall.mpr fun m => ev_imp.mpr fun hl => ev_imp.mpr fun hm => ?_
  let E (i : Fin (Base.count e)) := (J (.inl i)).event
  have center (i) (l : Hy Label) (hl : Ev (l ∈ (a).fleet.labels)) :
      Near (𝓝 (E i)) ((a).init i l).1 := by
    have c := d.label (hl.mono fun h => Fleet.le_wide h)
    simpa using! (d.pod i).good.origin.cd_center.continuousAt.tendsto.comp
      ((Near.const (J (.inl i))).tendsto.prodMk_nhds c.fst.tendsto)
  let v (k : ℤ) : V 4 := tx (k * (b).P) 0
  have comp {i j k k'}
      {x y : Hy (V 4)}
      (nx : Near (𝓝 (E i + v k)) x) (ny : Near (𝓝 (E j + v k')) y)
      (lt : E i 0 + k * (b).P < E j 0 + k' * (b).P) :
      Ev (Chrono (a).fake false x y) :=
    chron_open hd ((PoolPairsAPI.pairs he).pair hz (.inl i) (.inl j) k k' lt) nx ny
  have tuple := (PoolAPI.good he).tuple hz
  have hi : E i 0 ∈ Ioo 0 (b).P := tuple.time _
  have hj : E j 0 ∈ Ioo 0 (b).P := tuple.time _
  have x : Near (𝓝 (E i + v 0)) ((a).init i l).1 := by simpa [v] using center i l hl
  have y : Near (𝓝 (E j + v 0)) ((a).init j m).1 := by simpa [v] using center j m hm
  have sy (k) : Near (𝓝 (E j + v k)) (((a).init j m).1 + (a).step k) :=
    (center j m hm).add (Near.const _)
  refine (comp x (sy 1) (by push_cast; linarith only [hi.2, hj.1])).and ?_
  refine (comp (sy (-1)) x (by push_cast; linarith only [hi.1, hj.2])).and ?_
  refine ev_imp.mpr fun hij => ?_
  rcases lt_trichotomy (E i 0) (E j 0) with lt|eq|gt
  · exact (comp x y (by simpa)).mono fun c => .inl c
  · have p : (Sum.inl i : Base.Port e) = Sum.inl j := tuple.distinct eq
    exact absurd (Sum.inl.inj p) (ev_const.mp hij)
  · exact (comp y x (by simpa)).mono fun c => .inr c

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Aurora

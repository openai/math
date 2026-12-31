module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Court
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteGallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.WingPorts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf.Active
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic.Select
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CountableKeys

/-!
# Geometry for optical probing

At a point of the arena:

* Flights: peels of an unstable or stable wing to a point with
  gap ≤ 0; thus a whole half ray in the keyhole.
* Such flights are how we test steps and incidences.
* Echo: when two flights are portions of one ray (up to periods).
* Lone flights have a bridge end only on one side.
* Fighters, on which we may probe: unmarked, non-periodic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb hiding Phase Program
open Code Bichar Geometry Cal Stab Kick Filter Topology Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

section

/-- Context for optical geometry. -/
class Hall where
  [toStadium : Stadium]
  [toSiteCore : SiteCore]
  [toSiteData : SiteData]
  [toEntrance : Entrance]
  [toSiteAssets : SiteAssets]
  [toBeamAPI : BeamAPI]
  [toScreenAPI : ScreenAPI]
  [toHeaderFace : HeaderFace]
  [toGalleryAPI : GalleryAPI]
  [toRayAPI : Sheet.RayAPI]
  [toEndAPI : EndAPI]
  [toDAGAPI : DAGAPI]
  [toCellAPI : CellAPI]
  [toWingAPI : WingAPI]

namespace Hall
attribute [instance_reducible] toStadium toSiteCore toSiteData
attribute [scoped instance]
  toStadium toSiteCore toSiteData toEntrance toSiteAssets toBeamAPI
  toScreenAPI toHeaderFace toGalleryAPI toRayAPI toEndAPI toDAGAPI toCellAPI
  toWingAPI
end Hall
open scoped Hall

variable [Hall] {u : Arena}

/-- A point in the arena. -/
structure Place (u : Arena) where
  page : Page
  good : u.Good
  has : u.Has page

namespace Place

variable (a : Place u)

abbrev star := u.star a.page
abbrev s := a.star.site
abbrev i := a.s.i
abbrev p := a.s.program
abbrev P := a.s.P
abbrev H := a.s.shell.sheet
abbrev e := u.G (a.page, 0)
abbrev g := u.panel.metric a.e
abbrev j := u.env.job a.P

def d : Generic.Scene where
  c := u.env.circuit
  p := a.p
  P := a.P
  H := a.H
  g := a.i
  cell n := (u.panel.kit.setting n).cell a.i
  offset n b := u.panel.z a.e (.offset n b)

lemma site : SiteGood u.env true a.s := a.good.site a.has

lemma job : u.panel.j = a.j :=
  (a.good.cast a.has).job.symm.trans (a.good.keyed a.has).job

lemma kit : a.star.cmd.kit = u.panel.kit := (a.good.cast a.has).kit

lemma period : u.panel.j.P = a.P := congrArg Job.P a.job

lemma scene : optics a.star.cmd a.s = a.d := by
  unfold optics d
  rw [a.kit, (a.good.keyed a.has).job, a.good.starKnobs a.has]
  rfl

lemma mount : u.panel.kit.Mounted a.j keyhole a.i (u.panel.z a.e) a.p := by
  have h := a.good.keyed a.has
  rw [← a.kit, a.good.starKnobs a.has]
  unfold j
  rw [← h.job]
  exact h.mounted

lemma works : u.panel.kit.Works a.j u.θ.S := by
  have h := a.good.keyed a.has
  rw [← a.kit]
  unfold j
  rw [← h.job]
  exact h.works

lemma about {n} (hn : n ∈ a.d.c.nodes) :
    (a.d.cell n).About a.P a.i (a.p.bridge n) :=
  ⟨a.mount.calibrated.pinned hn, a.mount.represents.bridge _ hn⟩

lemma screen :
    u.panel.Screen u.G a.page keyhole a.p :=
  a.good.screen a.has

lemma agree : EqOn a.i a.g keyhole := by
  unfold g
  rw [a.good.starMetric a.has]
  exact a.good.eqOn a.has

def court := Court.ofSite a.site (a.good.grand a.has) a.agree

abbrev dag := a.site.dag
abbrev geo := a.site.geo
abbrev sheet := a.dag.setting.valid

lemma pos : 0 < a.P := a.dag.pos

/-! ## Echoes -/

abbrev Anchor := ℝ × Phase

/-- The lifted rays agree at this displacement of clocks. -/
structure Move (k : ℤ) (r r' : Anchor) : Prop where
  unit : rad r.2.2 = 1
  lives : Lives a.i r.1 r.2 (r'.1 + k * a.P)
  eq : pRay a.i r.1 r.2 (r'.1 + k * a.P) = r'.2

def Echo (r r' : Anchor) := ∃ k, a.Move k r r'

lemma periodic (k : ℤ) : shift (k * a.P) a.i = a.i := by
  have h := a.dag.per.zsmul k
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at h
  exact funext h

lemma shift_gap (k : ℤ) (t z) :
    a.H.gap (tx (t + k * a.P) z) = a.H.gap (tx t z) := by
  have per : Function.Periodic a.H.gap (tx a.P 0) := by
    have j := a.H.shift_gap a.P
    rw [a.dag.setting.periodic.sheet] at j
    exact congrFun j.symm
  have p := per.zsmul k
  rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] at p
  rw [← tx_shift, p]

lemma shift_lives (k : ℤ) (t z v) :
    Lives a.i (t + k * a.P) z (v + k * a.P) ↔ Lives a.i t z v := by
  rw [← lives_shift, a.periodic]

lemma shift_pRay (k : ℤ) (t z v) :
    pRay a.i (t + k * a.P) z (v + k * a.P) = pRay a.i t z v := by
  rw [← pRay_shift, a.periodic]

variable {a} {r r' r'' : Anchor} {k l : ℤ} {t : ℝ}

lemma Move.eq_zero (h : a.Move 0 r r') (e : r.1 = r'.1) : r.2 = r'.2 := by
  simpa only [Int.cast_zero, zero_mul, add_zero, ← e, pRay_self, normed_eq h.unit] using h.eq

lemma Move.symm (h : a.Move k r r') : a.Move (-k) r' r := by
  have e : (r.1 + ((-k : ℤ) : ℝ) * a.P) + k * a.P = r.1 := by
    rw [Int.cast_neg, neg_mul, neg_add_cancel_right]
  refine ⟨h.eq ▸ h.lives.rad_pRay, ?_, ?_⟩
  · rw [← a.shift_lives k, e, ← h.eq]
    exact h.lives.p_rev
  · rw [← a.shift_pRay k, e, ← h.eq, h.lives.p_back, normed_eq h.unit]

lemma Move.follows (h : a.Move k r r') (ht : Lives a.i r'.1 r'.2 t) :
    Lives a.i r.1 r.2 (t + k * a.P) ∧
    pRay a.i r.1 r.2 (t + k * a.P) = pRay a.i r'.1 r'.2 t := by
  have hf : Lives a.i r.1 r.2 (t + k * a.P) := by
    rw [← h.lives.p_iff, h.eq, a.shift_lives]
    exact ht
  refine ⟨hf, ?_⟩
  rw [← h.lives.p_comp hf, h.eq, a.shift_pRay]

lemma Move.trans (h : a.Move k r r') (g : a.Move l r' r'') :
    a.Move (k + l) r r'' := by
  obtain ⟨hf, he⟩ := h.follows g.lives
  rw [add_assoc, add_comm ((l : ℝ) * _), ← add_mul, ← Int.cast_add] at hf he
  exact ⟨h.unit, hf, he.trans g.eq⟩

lemma Move.echo (h : a.Move k r r') : a.Echo r r' := ⟨_, h⟩

lemma Echo.symm (h : a.Echo r r') : a.Echo r' r :=
  let ⟨_, h⟩ := h; h.symm.echo

lemma Echo.trans (h : a.Echo r r') (g : a.Echo r' r'') : a.Echo r r'' :=
  let ⟨_, h⟩ := h; let ⟨_, g⟩ := g; (h.trans g).echo

structure Tail (a : Place u) (b : End) (r : Anchor) (n : Node) : Prop where
  mem : n ∈ a.d.c.nodes
  ends : EndsAt a.i b (a.p.bridge n) r.1 r.2

variable {b : End} {n m : Node}

lemma Tail.uniq (h : a.Tail b r n) (k : a.Tail b r m) : n = m :=
  a.dag.distinct h.mem k.mem (h.ends.unique k.ends
    (a.dag.closedRay h.mem) (a.dag.closedRay k.mem))

lemma Tail.echo (h : a.Tail b r n) (e : a.Echo r r') : a.Tail b r' n := by
  obtain ⟨k, e⟩ := e
  refine ⟨h.mem, ((a.dag.closedRay h.mem).endsAt_echo k).mp ?_⟩
  rw [← e.eq]
  exact h.ends.along e.lives

lemma Tail.within (h : a.Tail .stable r n) :
    a.H.gap (tx r.1 r.2.1) < 0 :=
  a.dag.within h.mem h.ends

lemma Tail.defect (h : a.Tail b r n) :
    a.H.defect r.1 (normed r.2) ≠ 0 :=
  a.dag.not_sheet h.mem h.ends

lemma Move.zero (h : a.Move k r r) : a.Move 0 r r :=
  add_neg_cancel k ▸ h.trans h.symm

lemma Move.int (h : a.Move k r r) (j : ℤ) : a.Move (j * k) r r := by
  induction j using Int.induction_on with
  | zero => rw [zero_mul]; exact h.zero
  | succ j ih => rw [add_mul, one_mul]; exact ih.trans h
  | pred j ih => rw [sub_mul, one_mul]; exact ih.trans h.symm

lemma Tail.period (h : a.Tail b r n) (e : a.Move k r r) (hne : k ≠ 0) :
    r.2 = pRay a.i 0 (a.p.bridge n) r.1 := by
  have hk : 1 ≤ k * k := Int.add_one_le_of_lt (mul_self_pos.mpr hne)
  have ht : Tendsto (fun j => j * (k * k)) b.towards b.towards := by
    cases b
    · apply tendsto_atTop_mono' _ _ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℤ)] with j hj
      exact le_mul_of_one_le_right hj hk
    · apply tendsto_atBot_mono' _ _ tendsto_id
      filter_upwards [eventually_le_atBot (0 : ℤ)] with j hj
      simpa only [mul_one, id_eq] using mul_le_mul_of_nonpos_left hk hj
  have : b.towards.NeBot := by cases b <;> dsimp [End.towards] <;> infer_instance
  have hs := ((a.dag.closedRay h.mem).endsAt_sample r.1).mp h.ends
  refine tendsto_nhds_unique tendsto_const_nhds ((hs.2.comp ht).congr fun j => ?_)
  exact ((e.int k).int j).eq

/-! ## Flights -/

variable (a)

def pin (b : End) (x : Generic.Shot) : Anchor := (x.time, a.d.dir b x)

structure Flight (b : End) (x : Generic.Shot) : Prop where
  peels : a.d.Peels b x
  gap : a.H.gap (a.d.event b x) ≤ 0

structure Lone (b : End) (x : Generic.Shot) : Prop extends a.Flight b x where
  issued : a.d.Launched b x
  only {m : Node} : ¬ a.Tail (flipEnd b) (a.pin b x) m

def cord (w : Cord) : Anchor := (a.p.time w, a.p.ray w)

/-- Flight which may be activated. -/
structure Fighter (b : End) (x : Generic.Shot) : Prop extends a.Flight b x where
  free : ∀ w ∈ a.d.c.cords, ¬ a.Echo (a.pin b x) (a.cord w)
  off : a.d.dir b x ≠ pRay a.i 0 (a.p.bridge x.node) x.time

variable {x y : Generic.Shot}

lemma tail (h : a.d.Peels b x) : a.Tail b (a.pin b x) x.node :=
  ⟨h.mem, h.stays.toEnds (a.about h.mem)⟩

lemma facts (h : a.d.Peels b x) :
    x.a.Properties (a.d.cell x.node) a.P a.i b :=
  (a.about h.mem).valid.facts.good h.stays.good

lemma unit (h : a.d.Peels b x) : rad (a.d.dir b x).2 = 1 := (a.facts h).unit

variable {a}

lemma Flight.tail (h : a.Flight b x) : a.Tail b (a.pin b x) x.node :=
  a.tail h.peels

lemma Flight.mem (h : a.Flight b x) : x.node ∈ a.d.c.nodes := h.peels.mem

lemma Flight.unit (h : a.Flight b x) : rad (a.d.dir b x).2 = 1 := a.unit h.peels

lemma Flight.self (h : a.Flight b x) :
    pRay a.i x.time (a.d.dir b x) x.time = a.d.dir b x :=
  (pRay_self ..).trans (normed_eq h.unit)

lemma Flight.lives (h : a.Flight b x) (ht : signed b x.time ≤ signed b t) :
    Lives a.i x.time (a.d.dir b x) t :=
  h.tail.ends.lives _ ht

lemma Flight.key (h : a.Flight b x) : a.d.event b x ∈ keyhole := a.court.key h.gap

lemma Flight.strict (h : a.Flight b x) (ht : signed b x.time < signed b t) :
    a.H.gap (tx t (pRay a.i x.time (a.d.dir b x) t).1) < 0 := by
  cases b
  · exact a.dag.within h.mem (h.tail.ends.along (h.lives ht.le))
  · apply a.sheet.gap_before a.dag.setting.facing (h.lives le_rfl) (h.lives ht.le)
      (neg_lt_neg_iff.mp ht)
    · rw [Bichar.event, ray_self]
      exact h.gap
    · rw [pRay_self]
      exact h.tail.defect

lemma Flight.inside (h : a.Flight b x) (ht : signed b x.time ≤ signed b t) :
    a.H.gap (tx t (pRay a.i x.time (a.d.dir b x) t).1) ≤ 0 := by
  rcases ht.lt_or_eq with ht|ht
  · exact (h.strict ht).le
  · have : x.time = t := by cases b <;> simpa [signed] using ht
    rw [← this, h.self]
    exact h.gap

lemma Flight.shadow (h : a.Flight b x) (ht : signed b x.time ≤ signed b t) :
    a.court.Shadow x.time (a.d.dir b x) t := by
  apply Court.shadow (l := a.court) (h.lives ht)
  intro v hv
  apply h.inside
  cases b <;> simp only [signed, neg_le_neg_iff] at ht ⊢
  · rw [uIcc_of_le ht] at hv
    exact hv.1
  · rw [uIcc_of_ge ht] at hv
    exact hv.2

lemma Fighter.single (h : a.Fighter b x) (e : a.Move k (a.pin b x) (a.pin b x)) : k = 0 :=
  by_contra fun hk => h.off (h.tail.period e hk)

lemma Lone.off (h : a.Lone b x) :
    a.d.dir b x ≠ pRay a.i 0 (a.p.bridge x.node) x.time := by
  intro e
  refine h.only ⟨h.mem, ?_⟩
  unfold pin
  rw [e]
  exact (a.dag.closedRay h.mem).end_self ..

lemma Lone.nonzero (h : a.Lone b x) : x.wing ≠ 0 := by
  intro hz
  apply h.off
  unfold Generic.Scene.dir Address.direction Address.start
  have hz' : wing b x.a.x.2.1 x.a.x.2.2 = 0 := by
    unfold Generic.Shot.wing at hz
    rw [hz]
    cases b <;> rfl
  have c := a.dag.closedRay h.mem
  rw [hz', (a.about h.mem).center]
  have e := (c.complete (x.a.i * a.P)).p_comp (c.complete x.time)
  rw [c.seam] at e
  exact e

lemma Lone.no_echo (h : a.Lone b x) (k : a.Tail (flipEnd b) r n) :
    ¬ a.Echo (a.pin b x) r :=
  fun e => h.only (k.echo e.symm)

lemma socket_tail (a : Place u) {z : Socket} (hz : z ∈ a.d.c.sockets) :
    a.Tail z.side (a.cord z.cord) (z.bridge a.d.c) :=
  ⟨a.geo.valid.socket_bridge hz, (a.geo.marks.socket _ hz).toEndsAt⟩

lemma Lone.arm (h : a.Lone b x) (nh : ¬ a.Fighter b x) :
    ∃ z ∈ a.d.c.arms, z.side = b ∧ x.node = z.bridge a.d.c ∧
      a.Echo (a.pin b x) (a.cord (.arm z)) := by
  by_contra hn
  refine nh ⟨h.toFlight, ?_, h.off⟩
  intro w hw e
  cases w with
  | arm z =>
      have hz := (a.d.c.arm_mem_cords).mp hw
      have k : a.Tail z.side _ (z.bridge a.d.c) :=
        a.socket_tail (a.d.c.arm_mem_sockets.mpr hz)
      rcases show z.side = b ∨ z.side = flipEnd b by cases z.side <;> cases b <;> simp [flipEnd]
        with rfl|hb
      · exact hn ⟨z, hz, rfl, (h.tail.echo e).uniq k, e⟩
      · rw [hb] at k
        exact h.no_echo k e
  | link l =>
      have hz : Socket.link l (flipEnd b) ∈ a.d.c.sockets :=
        a.d.c.mem_sockets.mpr hw
      exact h.no_echo (a.socket_tail hz) e

lemma Lone.inCord (h : a.Lone .unstable x) (nh : ¬ a.Fighter .unstable x) :
    ∃ i ∈ a.d.c.terms, x.node = a.d.c.tip i ∧
      a.Echo (a.pin .unstable x) (a.cord (inCord i)) := by
  obtain ⟨z, hz, b, hx, e⟩ := h.arm nh
  cases z with
  | into i => exact ⟨i, a.d.c.into_mem_arms.mp hz, hx, e⟩
  | away => cases b

lemma Lone.outCord (h : a.Lone .stable x) (nh : ¬ a.Fighter .stable x) :
    ∃ g ∈ a.d.c.emitters, x.node = g.start ∧
      a.Echo (a.pin .stable x) (a.cord (outCord g)) := by
  obtain ⟨z, hz, b, hx, e⟩ := h.arm nh
  cases z with
  | into => cases b
  | away g => exact ⟨g, a.d.c.away_mem_arms.mp hz, hx, e⟩

/-! ## Tracing -/

variable (a)

lemma same (h : a.d.Step b x y) : a.pin b x = a.pin (flipEnd b) y :=
  Prod.ext h.join.time h.join.dir

lemma two_tail (h : a.d.Step b x y) :
    a.Tail b (a.pin b x) x.node ∧ a.Tail (flipEnd b) (a.pin b x) y.node :=
  ⟨a.tail h.join.left.peels, a.same h ▸ a.tail h.join.right.peels⟩

lemma stable_tail (h : a.d.Step b x y) :
    ∃ n, a.Tail .stable (a.pin b x) n := by
  cases b
  · exact ⟨_, (a.two_tail h).1⟩
  · exact ⟨_, (a.two_tail h).2⟩

lemma unstable_tail (h : a.d.Step b x y) :
    ∃ n, a.Tail .unstable (a.pin b x) n := by
  cases b
  · exact ⟨_, (a.two_tail h).2⟩
  · exact ⟨_, (a.two_tail h).1⟩

lemma fighter (h : a.d.Step b x y) : a.Fighter b x := by
  obtain ⟨_, hp⟩ := a.stable_tail h
  refine ⟨⟨h.join.left.peels, hp.within.le⟩, ?_, ?_⟩
  · intro w hw e
    cases w with
    | link l =>
        obtain ⟨k, e⟩ := e
        exact h.unmarked ⟨l, a.d.c.link_mem_cords.mp hw, k, e.lives, e.eq⟩
    | arm z =>
        replace hw := a.d.c.arm_mem_cords.mp hw
        cases z with
        | into i =>
            obtain ⟨t, ht, _⟩ := a.geo.input i (a.d.c.into_mem_arms.mp hw)
            exact (a.dag.within hp.mem ((hp.echo e).ends.along ht.lives)).ne ht.gap
        | away g =>
            obtain ⟨_, hm⟩ := a.unstable_tail h
            exact a.dag.not_approaches hm.mem (hm.echo e).ends
              (a.geo.target g (a.d.c.away_mem_arms.mp hw)).1
  · have hn := h.join.left.mem
    rw [← normed_eq (a.unit h.join.left.peels)]
    exact (h.join.left.valid.toPeel (a.about hn)).differs (a.dag.closedRay hn)

/-- At or upstream in the tracing direction. -/
def Up : End → Node → Node → Prop
  | .unstable, n, m => a.d.c.Reaches n m
  | .stable, n, m => a.d.c.Reaches m n

lemma up_refl (b) (hn : n ∈ a.d.c.nodes) : a.Up b n n := by
  cases b <;> exact a.d.c.reaches_refl hn

lemma Up.trans {a : Place u} {j} (h : a.Up b n m) (k : a.Up b m j) : a.Up b n j := by
  cases b
  · exact Circuit.Reaches.trans k h
  · exact Circuit.Reaches.trans h k

lemma adj (h : a.d.Step .unstable x y) : Adjacent a.d.c x.node y.node := by
  obtain ⟨l, r⟩ := a.two_tail h
  rcases a.dag.links _ _ (a.fighter h).unit _ l.mem _ r.mem l.ends r.ends with k|k
  · exact False.elim ((a.fighter h).off k.2)
  · exact k.1

lemma step_up (h : a.d.Step b x y) : a.Up b x.node y.node ∧ ¬ a.Up b y.node x.node := by
  cases b
  · have j := a.adj h.flip
    exact ⟨j.reaches, fun k => j.ne (j.reaches.antisymm k)⟩
  · have j := a.adj h
    exact ⟨j.reaches, fun k => j.ne (j.reaches.antisymm k)⟩

/-- A probe ray isn't a step ending at or upstream of `n`. -/
def Skips (b : End) (n : Node) (r : Anchor) : Prop :=
  ∀ {x y}, a.d.Step b x y → a.Up b y.node n → ¬ a.Echo r (a.pin b x)

lemma skips_of_tail {n m} (h : a.Tail (flipEnd b) r m) (k : ¬ a.Up b m n) :
    a.Skips b n r :=
  fun t ht e => k ((h.echo e).uniq (a.two_tail t).2 ▸ ht)

lemma skips_left (h : a.d.Step b x y) : a.Skips b x.node (a.pin (flipEnd b) y) :=
  a.skips_of_tail (a.tail h.join.right.peels) (a.step_up h).2

variable {a}

lemma Skips.step (h : a.Skips b y.node r) (k : a.d.Step b x y) :
    a.Skips b x.node r ∧ ¬ a.Echo r (a.pin b x) :=
  ⟨fun t ht => h t (ht.trans (a.step_up k).1), h k (a.up_refl _ k.join.right.mem)⟩

lemma Lone.skips (h : a.Lone b x) (b' n) : a.Skips b' n (a.pin b x) := by
  intro _ _ k _ e
  cases b
  · obtain ⟨_, t⟩ := a.unstable_tail k
    exact h.no_echo t e
  · obtain ⟨_, t⟩ := a.stable_tail k
    exact h.no_echo t e

/-! ## Incidences -/

variable (a) {q : Phase} {z : Option Node} {I : Finset ℕ} {X : ℕ → Generic.Shot}

/-- Inputs and target at node incidence must be lone by graph isolation.
Assume here that at least one input is present. -/
lemma lone_pair (h : a.d.Incidence y.time (a.d.dir .stable y) (some y.node) I X)
    (hy : a.d.Launched .stable y) {j} (hj : j ∈ I) :
    a.Lone .unstable (X j) ∧ a.Lone .stable y := by
  have hx := h.input j hj
  have l := a.tail hx.peels
  have r := a.tail hy.peels
  have ht : (a.pin .unstable (X j)).1 = y.time := h.time j hj
  have hg : a.H.gap (a.d.event .unstable (X j)) ≤ 0 := by
    rw [Generic.Scene.event, h.time _ hj, h.pos _ hj]
    exact r.within.le
  refine ⟨⟨⟨hx.peels, hg⟩, hx, ?_⟩, ⟨⟨hy.peels, r.within.le⟩, hy, ?_⟩⟩
  all_goals
    intro m k
    apply h.unreached j hj y.node rfl
    refine a.geo.isolated y.time _ _ (a.unit hx.peels) (a.unit hy.peels)
      _ l.mem _ r.mem ?_ r.ends ?_ (h.pos _ hj)
    · rw [← ht]
      exact l.ends
  · left
    rw [← ht]
    exact ⟨_, k.mem, k.ends⟩
  · exact .inr ⟨_, k.mem, k.ends⟩

lemma input (h : a.d.Incidence t q z I X) {j} (hj : j ∈ I) :
    a.Lone .unstable (X j) := by
  cases z with
  | some n =>
      obtain ⟨_, hy, rfl, rfl, rfl⟩ := h.target
      exact (a.lone_pair h hy hj).1
  | none =>
      obtain ⟨v, rfl⟩ := h.target
      have hg : a.H.gap (a.d.event .unstable (X j)) = 0 := by
        rw [Generic.Scene.event, h.time _ hj, h.pos _ hj]
        exact a.sheet.gap_pt ..
      exact ⟨⟨(h.input j hj).peels, hg.le⟩, h.input j hj, fun k => k.within.ne hg⟩

lemma noCenter : a.d.NoCenter :=
  fun h _ hj => (a.input h hj).nonzero

lemma target_distinct (h : a.d.Incidence t q z I X) {j} (hj : j ∈ I) :
    a.d.dir .unstable (X j) ≠ q := by
  intro e
  have k := a.input h hj
  cases z with
  | some n =>
      obtain ⟨_, hy, rfl, rfl, rfl⟩ := h.target
      exact k.only (by unfold pin; rw [e, h.time _ hj]; exact a.tail hy.peels)
  | none =>
      obtain ⟨_, rfl⟩ := h.target
      apply k.tail.defect
      simp only [pin, normed_eq k.unit]
      rw [e, h.time _ hj]
      exact a.sheet.defect_phase ..

end Place

end

/-!
## Where to fire a probe

The **attack** window runs from flight endpoint toward the wing; on
an unstable flight we need only an interval of length one period.

When probing here we will require silence for other observations. This
page develops:

* Guard criterion for a fiber to be quiet. It asks that in the attack
  window there be no clash with its trajectory, even comparing at
  echoes. We check at the directional level only (see Cd).
* A filter-language notion of silence. There is no fixed list of
  other observations—we can ask for any finitely many (guarded).
* Supply of attack courses realizing any particular request.
-/

section

open scoped Hall

namespace Place

variable [Hall] {u : Arena} (a : Place u)

def attack (b : End) (x : Generic.Shot) : Set ℝ :=
  match b with
  | .stable => Ioi x.time
  | .unstable => Ioo (x.time - a.P) x.time

def half (b : End) (x : Generic.Shot) : Set ℝ :=
  {t | signed b x.time ≤ signed b t}

def band (b : End) (x : Generic.Shot) (S : Set ℝ) : Fiber :=
  ⟨x.time, a.d.dir b x, S⟩

/-- No overlap with a fiber's times on any common echo trajectory. -/
def Apart (b : End) (x : Generic.Shot) (f : Fiber) :=
  ∀ k, a.Move k (a.pin b x) (f.t, f.z) →
    ∀ t ∈ f.times, t + k * a.P ∉ a.attack b x

/-- A second flight is out of the way. -/
def Guards (b : End) (x : Generic.Shot) (c : End) (y : Generic.Shot) :=
  a.Apart b x (a.band c y (half c y))

variable {b c : End} {x y : Generic.Shot} {t : ℝ}

lemma attack_lt (h : t ∈ a.attack b x) : signed b x.time < signed b t := by
  cases b
  · exact h
  · exact neg_lt_neg h.2

lemma guards (h : ¬ a.Echo (a.pin b x) (a.pin c y)) : a.Guards b x c y :=
  fun _ e => (h e.echo).elim

lemma guards_step (h : a.d.Step b x y) : a.Guards b x (flipEnd b) y := by
  intro k e t ht hin
  change a.Move _ _ (a.pin (flipEnd b) y) at e
  rw [← a.same h] at e
  rw [(a.fighter h).single e, Int.cast_zero, zero_mul, add_zero] at hin
  change signed _ y.time ≤ _ at ht
  rw [← h.join.time] at ht
  apply (a.attack_lt hin).not_ge
  cases b
  · exact neg_le_neg_iff.mp ht
  · exact neg_le_neg ht

lemma unstable_later (h : ¬ a.Guards .unstable x .unstable y)
    (ht : x.time = y.time) (ne : a.d.dir .unstable x ≠ a.d.dir .unstable y) :
    ∃ k > 0, a.Move k (a.pin .unstable x) (a.pin .unstable y) := by
  unfold Guards Apart at h
  push Not at h
  obtain ⟨k, e, t, hy, hx⟩ := h
  refine ⟨k, ?_, e⟩
  by_contra! hk
  rcases hk.lt_or_eq with hk|rfl
  · apply hx.1.not_ge
    rw [ht, sub_eq_add_neg]
    refine add_le_add (neg_le_neg_iff.mp hy) ?_
    rw [← neg_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_sub_one_of_lt hk) a.pos.le
  · exact ne (e.eq_zero ht)

/-- Triangularity for any mixed list (at most one stable flight). -/
theorem last {ι : Type} {I : Finset ι} (ne : I.Nonempty) (b : ι → End) (x : ι → Generic.Shot)
    (lone : ∀ i ∈ I, a.Lone (b i) (x i))
    (free : ∀ i ∈ I, a.Fighter (b i) (x i))
    (time : ∀ i ∈ I, (x i).time = t)
    (one : ∀ i ∈ I, ∀ j ∈ I, b i = .stable → b j = .stable → i = j)
    (inj : ∀ i ∈ I, ∀ j ∈ I, a.d.dir (b i) (x i) = a.d.dir (b j) (x j) → i = j) :
    ∃ i ∈ I, ∀ j ∈ I, i ≠ j → a.Guards (b i) (x i) (b j) (x j) := by
  let r i := a.pin (b i) (x i)
  let : LE ι := ⟨fun i j => ∃ k > 0, a.Move k (r i) (r j)⟩
  let : IsTrans ι (· ≤ ·) :=
    ⟨by rintro _ _ _ ⟨_, h, e⟩ ⟨_, g, f⟩; exact ⟨_, add_pos h g, e.trans f⟩⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_maximal ne
  refine ⟨i, hi, fun j hj hij => ?_⟩
  by_cases opp : b j = flipEnd (b i)
  · rw [opp]
    apply a.guards
    exact (lone i hi).no_echo (opp ▸ (lone j hj).tail)
  by_contra h
  have same : b i = b j := by
    revert opp; cases b i <;> cases b j <;> simp [flipEnd]
  have lt : i ≤ j := by
    have hdir := mt (inj i hi j hj) hij
    change ∃ k > 0, a.Move k (a.pin (b i) (x i)) (a.pin (b j) (x j))
    cases e : b j with
    | stable => exact (hij (one i hi j hj (same.trans e) e)).elim
    | unstable =>
        rw [same, e] at h hdir ⊢
        exact a.unstable_later h ((time i hi).trans (time j hj).symm) hdir
  obtain ⟨_, hk, e⟩ := IsTrans.trans i j i lt (hm hj lt)
  exact hk.ne' ((free i hi).single e)

/-! ## Silence -/

structure ClearFiber (f : Fiber) : Prop where
  good : f.Good u.env a.s
  rad : rad f.z.2 = 1

def Covers := Cover u.panel.j a.p univ a.g

/-- Silence conditions. -/
structure Still (S : Set (V 4)) (v : u.panel.Space) : Prop where
  fixed : v.2 = a.e.2
  agree : ∀ y ∈ S, u.panel.metric v =ᶠ[𝓝 y] a.g

def Request (b : End) (x : Generic.Shot) (Q : u.panel.Space → Prop) (F : Finset Fiber) :=
  (∀ f ∈ F, a.ClearFiber f ∧ a.Apart b x f) ∧
  ∀ S, a.Covers S → (∀ f ∈ F, f.image a.i ⊆ S) →
    ∀ᶠ v in 𝓝 a.e, a.Still S v → Q v

def silence (b : End) (x : Generic.Shot) : Filter u.panel.Space where
  sets := {A | ∃ F, a.Request b x (· ∈ A) F}
  univ_sets := ⟨∅, by simp, fun _ _ _ => .of_forall fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨F, h, k⟩ sub
    exact ⟨F, h, fun S c e => (k S c e).mono fun _ m s => sub (m s)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨F, h, k⟩ ⟨F', h', k'⟩
    refine ⟨F ∪ F', fun f hf => (Finset.mem_union.mp hf).elim (h f) (h' f), fun S c e => ?_⟩
    filter_upwards [k S c (fun f hf => e f (Finset.mem_union_left _ hf)),
      k' S c (fun f hf => e f (Finset.mem_union_right _ hf))] with _ m n
    exact fun s => ⟨m s, n s⟩

lemma via {Q : u.panel.Space → Prop}
    (h : ∀ S, a.Covers S → ∀ᶠ v in 𝓝 a.e, a.Still S v → Q v) :
    ∀ᶠ v in a.silence b x, Q v :=
  ⟨∅, by simp, fun S c _ => h S c⟩

lemma near : a.silence b x ≤ 𝓝 a.e :=
  fun {A} h => a.via (Q := (· ∈ A)) fun _ _ => Eventually.mono h fun _ m _ => m

lemma fixed : ∀ᶠ v in a.silence b x, u.panel.z v = u.panel.z a.e :=
  a.via fun _ _ => .of_forall fun _ s => congrArg u.panel.knobs s.fixed

lemma hush [MarkAPI] {S} (h : a.Covers S) :
    ∀ᶠ v in 𝓝 a.e, a.Still S v → u.panel.Hushed univ a.e v :=
  (a.screen.toBase.privacy univ).mono fun _ q s =>
    ⟨congrArg u.panel.knobs s.fixed, q (Cover.quiet h s.agree)⟩

lemma hushed [MarkAPI] :
    ∀ᶠ v in a.silence b x, u.panel.Hushed univ a.e v :=
  a.via fun _ => a.hush

lemma lease {f : Fiber} {Q : u.panel.Space → Prop}
    (h : a.ClearFiber f) (d : a.Apart b x f)
    (k : ∀ S, a.Covers S → f.image a.i ⊆ S → ∀ᶠ v in 𝓝 a.e, a.Still S v → Q v) :
    ∀ᶠ v in a.silence b x, Q v :=
  ⟨{f}, by simpa using And.intro h d, fun S c e => k S c (e f (Finset.mem_singleton_self _))⟩

lemma quiet {f : Fiber} (h : a.ClearFiber f) (d : a.Apart b x f) :
    ∀ᶠ v in a.silence b x, ∀ t ∈ f.times, u.panel.metric v =ᶠ[𝓝 (f.point a.i t)] a.g :=
  a.lease h d fun _ _ e => .of_forall fun _ s t ht => s.agree _ (e ⟨t, ht, rfl⟩)

omit [Hall] in
lemma half_closed (b x) : IsClosed (half b x) := by
  apply isClosed_le continuous_const
  cases b
  · exact continuous_id
  · exact continuous_id.neg

variable {a}

lemma Flight.clear {S} (h : a.Flight b x) (hs : S ⊆ half b x) (hc : IsClosed S) :
    a.ClearFiber (a.band b x S) := by
  refine ⟨⟨hc, fun _ ht => h.lives (hs ht), fun _ ht => h.inside (hs ht), ?_, ?_⟩, h.unit⟩
  · cases b
    · exact .inl ⟨x.time, fun _ ht => hs ht⟩
    · exact .inr (.inl ⟨_, h.mem, h.tail.ends⟩)
  · cases b
    · exact .inr (.inl ⟨_, h.mem, h.tail.ends⟩)
    · exact .inl ⟨x.time, fun _ ht => neg_le_neg_iff.mp (hs ht)⟩

lemma Fighter.quiet (h : a.Fighter b x) :
    ∀ᶠ v in a.silence b x, u.panel.metric v =ᶠ[𝓝 (a.d.event b x)] a.g := by
  let f := a.band b x {x.time}
  have d : a.Apart b x f := by
    rintro k e t (ht : t ∈ ({x.time} : Set ℝ))
    rw [h.single e, Int.cast_zero, zero_mul, add_zero, mem_singleton_iff.mp ht]
    exact fun m => lt_irrefl _ (a.attack_lt m)
  have hf : a.ClearFiber f := h.toFlight.clear
    (singleton_subset_iff.mpr (le_refl (signed b x.time))) isClosed_singleton
  have eq : f.point a.i x.time = a.d.event b x := congrArg (fun z : Phase => tx x.time z.1) h.self
  rw [← eq]
  filter_upwards [a.quiet hf d] with _ k using k _ rfl

/-! ## Finding a firing course -/

lemma Flight.port (h : a.Flight b x) :
    ∃ t ∈ a.attack b x, ∃ k : ℤ, ∃ q,
      (tx t (pRay a.i x.time (a.d.dir b x) t).1 + tx (k * a.P) 0, q) ∈ u.gallery := by
  cases b
  · obtain ⟨t, ht, hg⟩ :=
      ((a.court.grand.tail a.site.display _ h.mem h.tail.ends).and_eventually
        (eventually_gt_atTop x.time)).exists
    exact ⟨t, hg, ht⟩
  · exact a.court.grand.segment _ h.mem h.tail.ends
      (h.peels.inside.trans (by norm_num [Sector.R]))

lemma Flight.interval (h : a.Flight b x) (R : ℝ → Prop)
    (hR : ∀ t ∈ a.attack b x, ∀ᶠ v in 𝓝[≠] t, R v) :
    ∃ (A B : ℝ) (k : ℤ), signed b B < signed b A ∧ uIcc A B ⊆ a.attack b x ∧
      ∀ t ∈ uIoo A B, R t ∧ ∃ q,
        (tx t (pRay a.i x.time (a.d.dir b x) t).1 + tx (k * a.P) 0, q) ∈ u.gallery := by
  obtain ⟨t, ht, k, q, hq⟩ := h.port
  let f v := (tx v (pRay a.i x.time (a.d.dir b x) v).1 + tx (k * a.P) 0, q)
  have hc : ContinuousAt f t :=
    ((h.lives (a.attack_lt ht).le).base_deriv.continuousAt.add continuousAt_const).prodMk
      continuousAt_const
  have op : IsOpen (a.attack b x) := by cases b; exact isOpen_Ioi; exact isOpen_Ioo
  have nh : ∀ᶠ v in 𝓝[>] t, v ∈ a.attack b x ∧ R v ∧ f v ∈ u.gallery :=
    (eventually_nhdsWithin_of_eventually_nhds (op.mem_nhds ht)).and
      (((hR t ht).filter_mono (nhdsGT_le_nhdsNE t)).and
        (eventually_nhdsWithin_of_eventually_nhds (hc.eventually (a.court.grand.op.mem_nhds hq))))
  obtain ⟨s, hts : t < s, e⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp nh
  have sub : Icc t s ⊆ a.attack b x := by
    rw [← Ioc_union_left hts.le]
    exact union_subset (fun _ hv => (e hv).1) (singleton_subset_iff.mpr ht)
  cases b
  · refine ⟨s, t, k, hts, ?_⟩
    rw [uIcc_of_ge hts.le, uIoo_of_ge hts.le]
    exact ⟨sub, fun _ hv => let g := e (Ioo_subset_Ioc_self hv); ⟨g.2.1, _, g.2.2⟩⟩
  · refine ⟨t, s, k, neg_lt_neg hts, ?_⟩
    rw [uIcc_of_le hts.le, uIoo_of_le hts.le]
    exact ⟨sub, fun _ hv => let g := e (Ioo_subset_Ioc_self hv); ⟨g.2.1, _, g.2.2⟩⟩

lemma Flight.meet (h : a.Flight b x) {t t'} {k : ℤ} {r : Anchor}
    (ht : t ∈ a.attack b x) (hr : rad r.2.2 = 1) (hl : Lives a.i r.1 r.2 t')
    (e : t' + k * a.P = t)
    (same : pRay a.i x.time (a.d.dir b x) t = pRay a.i r.1 r.2 t') :
    a.Move k (a.pin b x) r := by
  let z := (t', pRay a.i r.1 r.2 t')
  have m : a.Move k (a.pin b x) z := by
    refine ⟨h.unit, ?_, ?_⟩
    · change Lives _ _ _ (t' + k * a.P)
      rw [e]; exact h.lives (a.attack_lt ht).le
    · change pRay _ _ _ (t' + k * a.P) = _
      rw [e]; exact same
  have n : a.Move 0 r z := ⟨hr, by simpa [z] using hl, by simp [z]⟩
  simpa only [neg_zero, add_zero] using m.trans n.symm

lemma Fighter.socket (h : a.Fighter b x) {z : Socket} (hz : z ∈ a.d.c.sockets) :
    let f := a.court.socket z (a.p.half z)
    a.ClearFiber f ∧ a.Apart b x f := by
  have hc := a.d.c.mem_sockets.mp hz
  exact ⟨⟨Court.socket_good (l := a.court) hz subset_rfl (a.court.half_closed z),
    a.geo.marks.ray_unit _ hc⟩, fun _ e => (h.free _ hc e.echo).elim⟩

omit [Hall] in
private lemma lift_closed {s A B D : ℝ} (h : s ∈ uIcc (A+D) (B+D)) :
    ∃ t ∈ uIcc A B, s = t + D := by
  refine ⟨s-D, ?_, (sub_add_cancel s D).symm⟩
  simpa only [mem_uIcc, le_sub_iff_add_le, sub_le_iff_le_add] using h

omit [Hall] in
private lemma lift_open {s A B D : ℝ} (h : s ∈ uIoo (A+D) (B+D)) :
    ∃ t ∈ uIoo A B, s = t + D := by
  refine ⟨s-D, ?_, (sub_add_cancel s D).symm⟩
  rw [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff] at h ⊢
  simpa only [lt_sub_iff_add_lt, sub_lt_iff_lt_add] using h

/-- Supply a firing course. The course uses the actual launch momentum
at time A (we allow arbitrary scale), shifting the clocks by k periods.
For the course's times of fire we can require anything holding locally
except an isolated time (later: regularity of projection). -/
theorem Fighter.raid (h : a.Fighter b x) {Q : u.panel.Space → Prop}
    (hQ : ∀ᶠ v in a.silence b x, Q v)
    (R : ℝ → Prop) (hR : ∀ t ∈ a.attack b x, ∀ᶠ v in 𝓝[≠] t, R v)
    (Z : ℝ → Phase)
    (hZ : ∀ t ∈ a.attack b x, normed (Z t) = pRay a.i x.time (a.d.dir b x) t) :
    ∃ (A B : ℝ) (k : ℤ) (c : Course),
      signed b B < signed b A ∧ uIcc A B ⊆ a.attack b x ∧
      c.A = A + k * a.P ∧ c.B = B + k * a.P ∧ c.z = Z A ∧
      c.Good u.env a.s u.gallery ∧
      (∀ s ∈ c.J, ∃ t ∈ uIoo A B, s = t + k * a.P ∧ R t) ∧
      ∀ S, c.Rest u.env a.s S → a.Covers S ∧
        (∀ᶠ v in 𝓝 a.e, a.Still S v → Q v) ∧
        (a.band b x (half b x \ uIoo A B)).image a.i ⊆ S := by
  classical
  obtain ⟨F, hf, hq⟩ := hQ
  obtain ⟨A, B, k, lt, sub, reg⟩ := h.interval R hR
  let D := k * a.P
  let sock z := a.court.socket z (a.p.half z)
  let G := F ∪ a.d.c.sockets.image sock
  let m := a.band b x (half b x \ uIoo A B)
  let c : Course := ⟨A+D, B+D, Z A, uIoo (A+D) (B+D), insert m G⟩
  have mg : a.ClearFiber m :=
    h.toFlight.clear sdiff_subset ((half_closed b x).sdiff isOpen_Ioo)
  have gh (f) (e : f ∈ G) : a.ClearFiber f ∧ a.Apart b x f := by
    rcases Finset.mem_union.mp e with e|e
    · exact hf f e
    obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp e
    exact h.socket hz
  have cg {f} (e : f ∈ c.fibers) : a.ClearFiber f := by
    rcases Finset.mem_insert.mp e with rfl|e
    · exact mg
    exact (gh _ e).1
  refine ⟨A, B, k, c, lt, sub, rfl, rfl, rfl, ?_, ?_, ?_⟩
  rotate_left
  · intro s hs
    obtain ⟨t, ht, e⟩ := lift_open hs
    exact ⟨t, ht, e, (reg t ht).1⟩
  · intro S rest
    have cov : a.Covers S := by
      unfold Covers
      rw [a.job]
      apply Court.cover (W := univ) (l := a.court) rest (fun _ _ => trivial)
      exact fun z hz _ => Finset.mem_insert_of_mem
        (Finset.mem_union_right F (Finset.mem_image_of_mem sock hz))
    exact ⟨cov, hq S cov (fun f e => rest.fibers f (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ e))), rest.fibers _ (Finset.mem_insert_self ..)⟩
  -- The course itself
  have start := hZ A (sub left_mem_uIcc)
  have ll {t} (ht : t ∈ uIcc A B) := h.lives (a.attack_lt (sub ht)).le
  have path {t} (ht : t ∈ uIcc A B) :
      c.path a.i (t+D) = pRay a.i x.time (a.d.dir b x) t := by
    rw [Course.path]
    change pRay a.i (A+D) (Z A) (t+D) = _
    rw [a.shift_pRay, ← pRay_normed, start]
    exact (ll left_mem_uIcc).p_comp (ll ht)
  refine ⟨?_, ?_, isOpen_Ioo, ?_, subset_rfl, ?_, fun _ e => (cg e).good, ?_, ?_, ?_⟩
  · change Lives a.i (A+D) (Z A) (B+D)
    rw [a.shift_lives, ← lives_normed, start]
    exact (ll left_mem_uIcc).p_iff.mpr (ll right_mem_uIcc)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := lift_closed hs
    rw [Course.point, path ht, a.shift_gap]
    exact h.strict (a.attack_lt (sub ht))
  · exact nonempty_uIoo.mpr fun e => lt.ne (congrArg _ (add_right_cancel e).symm)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := lift_open hs
    rw [Course.point, path (Ioo_subset_Icc_self ht), ← tx_shift]
    exact (reg t ht).2
  · intro s hs n hn
    obtain ⟨t, ht, rfl⟩ := lift_open hs
    have tc := Ioo_subset_Icc_self ht
    have b' := a.dag.closedRay hn
    rw [path tc, b'.periodic_pRay.int_mul]
    intro same
    let r : Anchor := (0, a.p.bridge n)
    have e : a.Move 0 (a.pin b x) r :=
      h.meet (sub tc) b'.unit (b'.complete t) (by simp) same
    have loop : a.Move 1 r r :=
      ⟨b'.unit, b'.complete _, by simpa only [r, zero_add] using b'.seam 1⟩
    exact one_ne_zero (h.single ((e.trans loop).trans e.symm))
  · intro s hs f ef j hj
    obtain ⟨t, ht, rfl⟩ := lift_open hs
    have tc := Ioo_subset_Icc_self ht
    rw [path tc]
    intro same
    have eq : t + D + j * a.s.P + ((-(k+j) : ℤ) : ℝ) * a.P = t := by
      change t + k * a.P + j * a.P + _ = _
      rw [Int.cast_neg, Int.cast_add, neg_mul, add_mul, add_assoc t, add_neg_cancel_right]
    have e := h.meet (r := (f.t, f.z)) (sub tc) (cg ef).rad ((cg ef).good.lives _ hj) eq same
    rcases Finset.mem_insert.mp ef with rfl|g
    · rw [h.single e, Int.cast_zero, zero_mul, add_zero] at eq
      exact hj.2 (eq.symm ▸ ht)
    · exact (gh f g).2 _ e _ hj (eq.symm ▸ sub tc)
  · intro s hs j ne hj
    obtain ⟨t, ht, rfl⟩ := lift_open hs
    obtain ⟨v, hv, eq⟩ := lift_closed hj
    have tc := Ioo_subset_Icc_self ht
    rw [eq, path tc, path hv]
    intro same
    have k' : v + ((-j : ℤ) : ℝ) * a.P = t := by
      have : v = t + j * a.P := add_right_cancel (eq.symm.trans (add_right_comm ..))
      rw [this, Int.cast_neg, neg_mul, add_neg_cancel_right]
    exact (neg_ne_zero.mpr ne) (h.single (h.meet (sub tc) h.unit (ll hv) k' same))

end Place

end

/-!
## Reading flights on the panel

Use the panel as a smooth family of leaf books. The flights are defined
in the site metric; to see them in the panel metric we work inside the
keyhole, using the outgoing radius barrier. As a result all leaf tests
can be read in the panel book, with the benefit that this book is a
smooth family and responds to probes.

Also address-bookkeeping: among far (noncentral) addresses for one
wing, label and visibility are intrinsic once the ray is specified.
Thus e.g. label collision on echoing connectors forces the echo
shift to be the label difference.
-/

section

open scoped Hall
open Leaf

/-- A smooth family of books around any star parameter. -/
def album (u : Arena) (b : End) (n : Node) : Album u.panel.Space :=
  ⟨u.panel.j.P, b, u.panel.metric, fun v => (u.panel.kit.setting n).cell (u.panel.metric v)⟩

namespace Place

variable [Hall] {u : Arena} (a : Place u) {b : End} {n : Node}

abbrev book (b : End) (n : Node) := (album u b n).read a.e

lemma node (hn : n ∈ a.d.c.nodes) : n ∈ u.panel.j.c.nodes := by
  rw [a.job]; exact hn

lemma book_eq (b) (hn : n ∈ a.d.c.nodes) :
    a.book b n = ⟨a.P, b, a.g, a.d.cell n⟩ := by
  change (⟨u.panel.j.P, _, _, (u.panel.kit.setting n).cell a.g⟩ : Book) = _
  rw [← (a.good.matchesKit a.has).cell n (a.node hn), a.period]
  rfl

lemma pinned (b : End) (hn : n ∈ a.d.c.nodes) : (a.book b n).Pinned :=
  a.screen.mounted.calibrated.pinned (a.node hn)

lemma pos_book (b n) : 0 < (a.book b n).P :=
  (show 0 < u.panel.j.P by rw [a.period]; exact a.pos)

omit [Hall] in
lemma high : 170 ≤ u.panel.M := by
  have := u.panel.j.loss_bound
  unfold Panel.M
  omega

lemma live (b : End) (hn : n ∈ a.d.c.nodes) : (album u b n).Live 10 a.e := by
  let w := u.panel.kit.setting n
  have hu := a.node hn
  have k := a.screen.mounted.accepts.bridges
  have hw := a.screen.works.setting n hu
  have le := high (u := u)
  have plots : ∀ᶠ v in 𝓝 a.e, ∀ z ∈ w.keep,
      PlotAt (10 + 60) (pure ()) (fun _ => u.panel.metric) u.panel.metric (v,z) := by
    apply hw.compact.eventually_forall_of_forall_eventually
    intro z hz
    have s := a.screen.toBase.path.sliced z (interior_subset (k.keep n hu hz))
    filter_upwards [s.eventually_nhds] with _ h
    exact FamilyAt.plot ⟨u.panel.metric_cd.contDiffAt.of_le (by norm_cast; omega), h⟩
      (by decide)
  have pass := (hw.plot (m := 10) (by omega) (k.pass n hu) plots.self_of_nhds).1
  filter_upwards [pass, plots] with v hp hz
  obtain ⟨near, _, cells⟩ := hw.plot (m := 10) (by omega) hp hz
  exact ⟨by decide, near.mono (fun _ h => hw.valid h),
    .of_forall (fun v => v.1.shape.symm),
    fun _ => u.panel.metric_cd.contDiffAt.of_le (by norm_cast; omega), cells⟩

/-! ## Comparing addresses with the site -/

lemma germ {y} (hy : y ∈ keyhole) : a.i =ᶠ[𝓝 y] a.g :=
  Eventually.mono (Court.open_keyhole.mem_nhds hy) fun _ h => a.agree h

private lemma key_segment {s t : ℝ} {z : Phase} (hl : Lives a.i s z t)
    (hs : tx s z.1 ∈ keyhole) (ht : tx t (ray a.i s z t).1 ∈ keyhole) :
    Through a.i keyhole s z t := by
  let R (y : V 4) := rad (sp y)
  let p := Bichar.event a.i s z
  let f v := R (p v) - 0.130
  have endpt : f (max s t) < 0 := by
    apply sub_neg.mpr
    rcases max_choice s t with e|e <;> rw [e]
    · unfold p Bichar.event; rw [ray_self]; exact hs
    · exact ht
  refine ⟨hl, fun v hv => sub_neg.mp (show f v < 0 from ?_)⟩
  rcases hv.2.lt_or_eq with h|e
  · have live (w) (hw : w ∈ Icc v (max s t)) := hl.sub ⟨hv.1.trans hw.1, hw.2⟩
    have cont (w) (hw : w ∈ Icc v (max s t)) : ContinuousAt f w :=
      ((continuous_rad.comp continuous_sp).continuousAt.comp
        (live w hw).base_deriv.continuousAt).sub continuousAt_const
    refine lt_of_not_ge fun hn => (Sheet.propagate_simple h
      (fun w hw e => (cont w hw).eventually (gt_mem_nhds e))
      (fun w hw e => (cont w hw).eventually (lt_mem_nhds e)) ?_ hn).asymm endpt
    intro w hw he
    have eq : rad (sp (p w)) = 0.130 := sub_eq_zero.mp he
    have dr : DifferentiableAt ℝ R (p w) :=
      (differentiableAt_rad (rad_pos_iff.mp (by rw [eq]; norm_num))).comp _
        (spCLM 3).differentiableAt
    change 0 < deriv (fun w => (R ∘ p) w - 0.130) w
    rw [((dr.hasFDerivAt.comp_hasDerivAt w (live w hw).base_deriv).sub_const _).deriv]
    apply a.site.header.base.rad_i (by rw [eq]; constructor <;> norm_num)
    · exact tang_causal (live w hw).finish.1.sliced (live w hw).finish.2
    · intro e
      exact one_ne_zero (congrFun e 0)
  · exact e.symm ▸ endpt

private lemma start_key {z : Phase} (hn : n ∈ a.d.c.nodes)
    (hz : (a.d.cell n).inside z) (t : ℝ) : tx t z.1 ∈ keyhole := by
  let c := (a.d.cell n).cut
  have k := a.mount.accepts.bridges
  have h := (a.works.setting n hn).protects (k.pass n hn) (c.chart z) hz.2.1
  have hy : tx 0 (c.ofChart (c.chart z)).1 ∈ keyhole :=
    interior_subset (k.keep _ hn (interior_subset h.start))
  simpa [keyhole, Cut.ofChart, Cut.chart, c, Cell.cut, Cut.affine] using hy

private lemma swap {w : Address} (hn : n ∈ a.d.c.nodes)
    (hw : w.Good (a.d.cell n) a.P a.i b)
    (hy : w.event (a.d.cell n) a.P a.i b ∈ keyhole) :
    (a.book b n).Good w ∧
    (a.book b n).dir w = w.direction (a.d.cell n) a.P a.i b ∧
    (w.Visible (a.d.cell n) a.P a.i b → (a.book b n).Visible w) := by
  rw [a.book_eq _ hn]
  have hf := (a.about hn).valid.facts.good hw
  have ht := a.key_segment hw.lives (a.start_key hn hf.start _) hy
  have r := hf.local_eq (ht.mono (fun _ hk => a.germ hk))
  exact ⟨r.1, r.2.1, r.2.2.2.2⟩

lemma label (hn : n ∈ a.d.c.nodes) (b) (w : Address) :
    (a.book b n).label w = a.d.label b ⟨n,w⟩ - a.d.offset n b := by
  rw [Generic.Scene.label, a.book_eq _ hn, add_sub_cancel_right]
  rfl

namespace Flight

variable {a} {x : Generic.Shot} (h : a.Flight b x)
include h

lemma good : (a.book b x.node).Good x.a :=
  (a.swap h.mem h.peels.stays.good h.key).1

lemma dir : (a.book b x.node).dir x.a = a.d.dir b x :=
  (a.swap h.mem h.peels.stays.good h.key).2.1

lemma visible : x.a.Visible (a.d.cell x.node) a.P a.i b → (a.book b x.node).Visible x.a :=
  (a.swap h.mem h.peels.stays.good h.key).2.2

lemma peeled (hx : x.wing.1 ≠ 0) : (a.book b x.node).Peeled x.a :=
  ⟨h.good, (h.peels.far hx).valid.sign⟩

lemma germ :
    ∀ᶠ v in 𝓝 x.a.x,
      (a.book b x.node).dir ⟨x.a.i, v⟩ = a.d.dir b ⟨x.node, ⟨x.a.i, v⟩⟩ := by
  have hf := a.facts h.peels
  have ht : Tendsto (fun v => Address.mk x.a.i v) (𝓝 x.a.x) (𝓝 x.a) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε he
    refine ⟨ε, he, fun _ hv => ?_⟩
    exact max_lt (by simpa using he) hv
  filter_upwards [ht.eventually hf.eventually, hf.cd_event.continuousAt.eventually
    (Court.open_keyhole.mem_nhds h.key)] with v g k
  exact (a.swap h.mem g k).2.1

lemma phase {p : Patch} (he : p.center = x.a) (f)
    (hf : a.d.PhaseAt b x f) : p.PhaseAt (a.book b x.node) f := by
  obtain ⟨W, hw, r, z, hr, eq⟩ := hf
  unfold Patch.PhaseAt
  rw [he, h.dir]
  refine ⟨W, ⟨h.visible hw.visible, ?_⟩, r, z, hr, eq⟩
  filter_upwards [hw.agree, h.germ] with v ah eh
  change W (tx v.1 ((a.book b x.node).dir ⟨x.a.i, v⟩).1) = _
  rw [eh, a.book_eq _ h.mem]
  exact ah

variable {p : Patch}

lemma before (he : p.center = x.a) {t} :
    p.Before (a.book b x.node) t ↔ signed b x.time ≤ signed b t := by
  unfold Patch.Before Patch.t
  rw [he]
  change 0 ≤ signed b (t - x.time) ↔ _
  cases b <;> simp [signed]

lemma event (he : p.center = x.a) {t} (ht : p.Before (a.book b x.node) t) :
    p.event (a.book b x.node) t = tx t (pRay a.i x.time (a.d.dir b x) t).1 := by
  unfold Patch.event Patch.t
  rw [he, h.dir, ← pRay_fst]
  exact congrArg (fun z : Phase => tx t z.1) (h.shadow ((h.before he).mp ht)).pRay.symm

end Flight

/-! ## Privacy of the leaf -/

variable {S : Set (V 4)}

lemma protect (b) (hn : n ∈ a.d.c.nodes) (hc : a.Covers S) :
    (a.book b n).Protection S := by
  unfold Book.Protection
  have e : (a.book b n).c.dir 0 = a.p.bridge n :=
    a.screen.mounted.represents.bridge n (a.node hn)
  rw [e]
  exact ⟨(a.court.bridge hn _).dst.lives, fun t _ => hc.bridges n (a.node hn) t⟩

lemma hush_book [MarkAPI] (b) (hn : n ∈ a.d.c.nodes) (hc : a.Covers S) :
    ∀ᶠ v in 𝓝 a.e, a.Still S v → (a.book b n).Hushed ((album u b n).read v) S := by
  have h := a.node hn
  filter_upwards [a.hush hc, a.screen.toBase.pinned_near] with _ q k
  exact fun s => ⟨k (q s).detune n h, (q s).priv.bridge n h,
    fun _ hy => (s.agree _ hy).self_of_nhds⟩

variable {a} {x : Generic.Shot} {p : Patch}

/-- Exact quiet of a flight's leaf potential when guarded. -/
lemma Flight.silent [MarkAPI] [Activity] (h : a.Flight b x)
    (he : p.center = x.a) (hp : p.Home (a.book b x.node))
    {c y} (hg : a.Guards c y b x) :
    ∀ᶠ v in a.silence c y,
      p.Silent (a.book b x.node) ((album u b x.node).read v) := by
  apply a.lease (h.clear subset_rfl (half_closed b x)) hg
  intro S hc sub
  have q := (a.live b h.mem).quiet hp (a.pinned _ h.mem) (a.protect b h.mem hc)
  filter_upwards [q, a.hush_book b h.mem hc] with v quiet hush
  intro s
  apply quiet (hush s)
  intro t ht
  rw [h.event he ht]
  exact s.agree _ (sub ⟨t, (h.before he).mp ht, rfl⟩)

/-- At an attack, regular times of projection are available. -/
lemma Flight.regular (h : a.Flight b x)
    (he : p.center = x.a) (t) (ht : t ∈ a.attack b x) :
    ∀ᶠ v in 𝓝[≠] t, (a.book b x.node).Regular (p.also v) := by
  have hl : Lives a.g x.time ((a.book b x.node).dir x.a) t := by
    rw [h.dir]
    exact (h.shadow (a.attack_lt ht).le).dst.lives
  have hb := (a.pinned b h.mem).valid
  have q := hb.regular_near ((hb.facts.good h.good).time hl).1
  refine q.mono fun v hv => ?_
  unfold Patch.also
  rw [he]
  exact hv.2

/-! ## Intrinsic comparison at the site -/

variable [Hb.TransferAPI]

/-- If some address sees this ray at this event (even with an echo
or a different cell), we see it too. -/
lemma Flight.visible_of (h : a.Flight b x) {C : Cell} {w : Address} {k : ℤ}
    (hc : C.About a.P a.i (a.p.bridge x.node)) (hw : w.Visible C a.P a.i b)
    (ht : x.time = w.x.1 + k * a.P)
    (he : w.direction C a.P a.i b = a.d.dir b x) :
    (a.book b x.node).Visible x.a := by
  obtain ⟨_, wd, _, _, v⟩ := (hc.valid.facts.good hw.valid.good).echo hc.per k
  let y := w.echo a.P k
  have wy : y.Visible C a.P a.i b := v hw
  have ha := a.about h.mem
  have valid : x.a.Valid (a.d.cell x.node) a.P a.i b := by
    apply (h.peels.stays.peel_iff ha).mp
    change Peeled _ _ _ x.time (a.d.dir b x)
    rw [ht, ← he, ← wd]
    exact wy.valid.toPeel hc
  obtain ⟨_, tr⟩ := Hb.TransferAPI.transfer hc.toPinned ha.toPinned
    (hc.center.trans ha.center.symm) 1 (by simp)
  exact h.visible ((tr.agreement ⟨wy.valid, valid, ht.symm, wd.trans he⟩).visible.mp wy)

lemma Move.label {y : Generic.Shot} {k : ℤ}
    (e : a.Move k (a.pin b x) (a.pin b y))
    (hx : a.d.Far b x) (hy : a.d.Far b y) :
    a.d.label b x = a.d.label b y + k := by
  have same := ((a.tail hx.peels).echo e.echo).uniq (a.tail hy.peels)
  rcases x with ⟨n,v⟩
  rcases y with ⟨m,w⟩
  change n = m at same
  subst m
  have c := a.about hx.mem
  obtain ⟨δ, tr⟩ := Hb.TransferAPI.transfer c.toPinned c.toPinned rfl 1 (by simp)
  have zero := (tr.agreement ⟨hx.valid, hx.valid, rfl, rfl⟩).value
  have : δ = 0 := add_left_cancel (zero.symm.trans (add_zero _).symm)
  subst δ
  obtain ⟨vg, vd⟩ := (a.facts hx.peels).time e.lives
  obtain ⟨wg, wd, _⟩ := (a.facts hy.peels).echo a.dag.per k
  have eq := (tr.agreement ⟨⟨wg, hy.valid.sign⟩, ⟨vg, hx.valid.sign⟩, rfl,
    wd.trans (vd.trans e.eq).symm⟩).value
  rw [add_zero] at eq
  change v.value (a.d.cell n) a.d.P b 0 = (w.echo a.d.P k).value (a.d.cell n) a.d.P _ _ at eq
  change v.value (a.d.cell n) a.d.P b 0 / _ + _ = _
  rw [eq, Generic.Scene.label]
  simp only [Address.value, Address.echo, Int.cast_add,
    mul_div_cancel_left₀ _ (show a.d.P ≠ 0 from a.pos.ne')]
  abel

end Place

end

/-!
## Countable names for potential charts

A **stamp** names a leaf potential. It includes the discrete parameters
and seed for picking the branch with the desired observation at the
working point. It defines a total function of panel data and coordinates;
only near an observation is its behavior relevant.

This lets us set up just countably many tests on leaf potentials,
even for implicit extensions of traces.
-/

section

open Leaf TopologicalSpace
open scoped Hall Hb.CountableKeys

scoped instance : Countable Mode :=
  Set.countable_univ_iff.mp (by
    let S := range (fun ib : Fin 2 × Bool => Mode.mixed ib.1 ib.2)
    refine (((countable_range _ : S.Countable).insert .dual).insert .graph).mono ?_
    rintro (_|_|⟨i, b⟩) _
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨(i,b), rfl⟩))

/-- Node, side, and patch data (countable seed for center). -/
def Stamp := Node × End × Face × Bool × Mode × ℤ × ℕ
deriving Inhabited

instance : Countable Stamp := by unfold Stamp; infer_instance

def Stamp.height (σ : Stamp) (u : Arena) (v : u.panel.Space) : Y → ℝ :=
  let ⟨n, b, f, o, m, i, j⟩ := σ
  Patch.G ⟨f,o,m,i,denseSeq _ j⟩ ((album u b n).read v)

def slice (F : Y → ℝ) (y : Y) (r : U) := F (y.1, y.2.1, r)

def central (x : Generic.Shot) : Bool := decide (x.wing.1 = 0)

namespace Place

variable [Hall] {u : Arena} (a : Place u)

/-- Local leaf coordinate of the flight. In a central patch this
is just zero. -/
def mark (b : End) (x : Generic.Shot) :=
  if central x then (0 : ℝ) else a.d.label b x - a.d.offset x.node b

def root (b : End) (x : Generic.Shot) (p : Patch) :=
  p.mode.uv (p.cut.chart (a.d.dir b x))

def seed (b : End) (x : Generic.Shot) (p : Patch) : Y :=
  (x.time, a.mark b x, a.root b x p)

/-- A patch for a flight. -/
structure Image (b : End) (x : Generic.Shot) (p : Patch) : Prop
    extends a.Flight b x where
  center : p.center = x.a
  central_eq : p.central = central x
  fits : p.Fits (a.book b x.node)

/-- Captured as a stamp. -/
structure Print (b : End) (x : Generic.Shot) (p : Patch) (σ : Stamp) : Prop
    extends a.Image b x p where
  eq : ∀ᶠ z in 𝓝 (a.e, a.seed b x p),
    σ.height u z.1 z.2 = p.G ((album u b x.node).read z.1) z.2

variable {a} {b : End} {x : Generic.Shot} {p : Patch} {σ : Stamp}

lemma Image.home (h : a.Image b x p) : p.Home (a.book b x.node) :=
  ⟨h.fits, by
    rw [h.central_eq, h.center]
    exact of_decide_eq_true⟩

lemma Image.time (h : a.Image b x p) : p.t = x.time := by
  unfold Patch.t; rw [h.center]; rfl

lemma Image.dir (h : a.Image b x p) :
    (a.book b x.node).dir p.center = a.d.dir b x := by
  rw [h.center, h.toFlight.dir]

lemma Image.valid (h : a.Image b x p) : p.cut.Valid (a.d.dir b x) := by
  rw [← h.dir]; exact h.fits.valid

lemma Image.label (h : a.Image b x p) :
    p.label (a.book b x.node) = a.mark b x := by
  change (if p.central then p.center.x.2.1 else (a.book b x.node).label p.center) = _
  rw [h.center, h.central_eq, mark]
  split
  · exact of_decide_eq_true ‹_›
  · exact a.label h.mem _ _

lemma Image.point (h : a.Image b x p) :
    p.point (a.book b x.node) p.center.x = p.cut.chart (a.d.dir b x) :=
  congrArg p.cut.chart h.dir

lemma Image.root (h : a.Image b x p) :
    p.root (a.book b x.node) = a.root b x p :=
  congrArg p.mode.uv h.point

lemma Image.seed (h : a.Image b x p) :
    p.seed (a.book b x.node) = a.seed b x p :=
  Prod.ext h.time (Prod.ext h.label h.root)

lemma Flight.face (h : a.Flight b x) {f : Face} (hv : (front f).Valid (a.d.dir b x))
    (m : Mode) :
    Patch.Faces ⟨f, central x, m, x.a⟩ (a.book b x.node) :=
  ⟨h.good, fun e => h.peeled (of_decide_eq_false e), h.dir.symm ▸ hv⟩

lemma Flight.front (h : a.Flight b x) :
    ∃ f : Face, (front f).Valid (a.d.dir b x) := by
  obtain ⟨i, b, v⟩ := Cut.exists_valid_front 0
    (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one h.unit.symm))
  exact ⟨(i,b), v⟩

section
variable [Leaf.Basic]

lemma Flight.laws (h : a.Flight b x) : (a.book b x.node).Laws 10 :=
  (a.live b h.mem).laws

lemma Image.opens (h : a.Image b x p) : p.Opens (a.book b x.node) 10 :=
  h.laws.opens h.fits

lemma Image.persists (h : a.Image b x p) : p.Persists (album u b x.node) 10 a.e :=
  (a.live b h.mem).persists h.fits

lemma Flight.dual (h : a.Flight b x) (w : (a.book b x.node).Blind x.a) :
    ∃ f, a.Image b x ⟨f, central x, .dual, x.a⟩ :=
  let ⟨f, v⟩ := h.front
  ⟨f, h, rfl, rfl, h.laws.dual (h.face v _) rfl w⟩

lemma Flight.mixed (h : a.Flight b x) (w : ¬ (a.book b x.node).Blind x.a) :
    ∃ f i c, a.Image b x ⟨f, central x, .mixed i c, x.a⟩ :=
  let ⟨f, v⟩ := h.front
  let ⟨i, c, k⟩ := h.laws.mixed (h.face v .graph) w
  ⟨f, i, c, h, rfl, rfl, k⟩

lemma Flight.image (h : a.Flight b x) : ∃ p, a.Image b x p := by
  by_cases w : (a.book b x.node).Blind x.a
  · obtain ⟨_, hp⟩ := h.dual w; exact ⟨_, hp⟩
  · obtain ⟨_, _, _, hp⟩ := h.mixed w; exact ⟨_, hp⟩

lemma Image.stamp (h : a.Image b x p) : ∃ σ, a.Print b x p σ := by
  let B := (album u b x.node).read
  let L (z : u.panel.Space × Y) := p.lift (B z.1) z.2
  let P (z : u.panel.Space × Y) (w : X) := p.coords (B z.1) w = z.2
  have t : Tendsto L (𝓝 (a.e, p.seed (a.book b x.node))) (𝓝 p.center.x) := by
    rw [← h.opens.lift_seed]
    exact h.persists.cd_lift.continuousAt
  obtain ⟨j, e⟩ := closest_selection (P := P) t h.persists.coords_lift
    (by
      filter_upwards [(continuousAt_fst.fst.prodMk continuousAt_snd).eventually
        h.persists.lift_coords] with ⟨⟨v, y⟩, w⟩ he
      change p.lift (B v) (p.coords (B v) w) = w at he
      intro (hw : p.coords (B v) w = y)
      rw [hw] at he
      exact he.symm)
    (denseRange_denseSeq X)
  refine ⟨⟨x.node, b, p.face, p.central, p.mode, p.center.i, j⟩, h, ?_⟩
  rw [← h.seed]
  filter_upwards [e] with z ez
  exact congrArg (p.mode.height ∘ p.point (B z.1)) ez

lemma Print.cd (h : a.Print b x p σ) :
    ContDiffAt ℝ 10 (fun z => σ.height u z.1 z.2) (a.e, a.seed b x p) := by
  apply ContDiffAt.congr_of_eventuallyEq _ h.eq
  rw [← h.seed]
  exact h.persists.cd_G

lemma Image.value (h : a.Image b x p) :
    p.leaf (a.book b x.node) (a.root b x p) =
      p.mode.height (p.cut.chart (a.d.dir b x)) := by
  rw [← h.root, h.opens.value, h.point]

lemma Image.gradient (h : a.Image b x p) (v : U) :
    let N := p.mode.normal (p.cut.chart (a.d.dir b x))
    fderiv ℝ (p.leaf (a.book b x.node)) (a.root b x p) v = N.1 * v.1 + N.2 * v.2 := by
  rw [← h.root, ← h.point]
  exact h.opens.gradient v
end

lemma Print.base (h : a.Print b x p σ) :
    σ.height u a.e =ᶠ[𝓝 (a.seed b x p)] p.G (a.book b x.node) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eq

lemma Print.view (h : a.Print b x p σ) :
    ∀ᶠ v in 𝓝 a.e,
      slice (σ.height u v) (a.seed b x p) =ᶠ[𝓝 (a.root b x p)]
        p.page (a.book b x.node) ((album u b x.node).read v) := by
  rw [← h.seed, ← h.root]
  have he := h.eq
  rw [← h.seed, nhds_prod_eq] at he
  exact he.curry.mono fun _ hv => (tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually hv

lemma Print.leaf (h : a.Print b x p σ) :
    slice (σ.height u a.e) (a.seed b x p) =ᶠ[𝓝 (a.root b x p)]
      p.leaf (a.book b x.node) :=
  h.view.self_of_nhds

lemma Print.quiet [Activity] [MarkAPI] (h : a.Print b x p σ)
    {c y} (hg : a.Guards c y b x) :
    ∀ᶠ v in a.silence c y,
      slice (σ.height u v) (a.seed b x p) =ᶠ[𝓝 (a.root b x p)]
        slice (σ.height u a.e) (a.seed b x p) := by
  filter_upwards [h.silent h.center h.home hg, h.view.filter_mono a.near] with v hv hview
  refine hview.trans (EventuallyEq.trans ?_ h.leaf.symm)
  rw [← h.root]
  exact h.home.page_eq hv

end Place

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak

open scoped Names

open_stabilization_methods

/-!
# Request for a weak placement

Starting at a base disk with some space for hinges (after strong placement
and rank surgery). Here we design a request, a parameterized cast on an
ordinary compact set. See Ni–j, Nn–p. `Dial` contains the coordinates for
all the tests.

* Design before cap assignment: `Layout`.
* Design after cap assignment: `Bank`.
* Choose the request family including sizes.
* Only *after* placing will we choose the narrower test domains.

Output for continuing the design:

* From a hypothetical `Hire` and the brief hypotheses, `request` and
  `Run.stage` build an ordinary `Stage` and an asymptotic campaign of
  responses satisfying a barrier (with perturbation room for rank
  surgery).
* `Stage.Reach` is the continuation invariant. We start from
  `Campaign.opening` (pin and bridge detuning tests solved). Its
  `step` and `endgame` rules let us use further tests by proving
  continuity for motions and proving error smallness and other desired
  properties for scenes.
* A `Take` contains one dial vector, resulting shell and wavelength.
  This is enough data to compute every test. Over an asymptotic family
  of responses (e.g. where all previous tests have succeeded) we have
  a `Scene` for any chosen sequence of takes in it; we can record
  additional asymptotic information for such sequences as well, by
  the tag in the `Reach` invariant. On the other hand, `Motion` is just
  convergence appropriate to moving through a single family at fixed
  wavelength. `Take`, one trial; `Tape`, whole family.

We also record background disk properties. We'll use both a raw background
and a reference one (same low readings, pin and detunings zero).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Weak

open SmoothBranching.Hb hiding Phase
open SmoothBranching.Bichar SmoothBranching.Code SmoothBranching.Geometry Mirror Cal SmoothBranching.Ultra Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff

variable {m : Brief} {d : Desk m}

lemma order_big : m.φ.j + (100 * m.θ.J + 100 * m.θ.a + 1000) ≤ m.order := by
  unfold Brief.order; omega

lemma order_two : 2 ≤ m.order := by have := order_big (m := m); omega

lemma tube_sub : Weak.tube ⊆ shell 0 Sector.R :=
  fun _ (h : _ < _) => ⟨rad_nonneg _, h.le.trans (by norm_num [Sector.R])⟩

variable {ι : Type} {l : Filter ι}

section
variable [SiteCore]

/-! ## Morphing through shells, with strong convergence -/

structure Stable (d : Desk m) (s : Shell) : Prop where
  header : ∃ r, Header m.φ r s
  period : s.p = d.s.p
  clean : Clean d.j.P m.order s.i

structure Morph (d : Desk m) (l : Filter ι) (s : ι → Shell) (s₀ : Shell) : Prop where
  base : Stable d s₀
  ev : ∀ᶠ i in l, Stable d (s i)
  smooth : Smooth d.j.P m.order l (fun i => (s i).i) s₀.i
  red : Tendsto (fun i => (s i).red 0) l (𝓝 (s₀.red 0))

lemma Morph.reindex {s s₀} (h : Morph d l s s₀)
    {κ : Type} {l' : Filter κ} {f : κ → ι} (hf : Tendsto f l' l) :
    Morph d l' (s ∘ f) s₀ :=
  ⟨h.base, hf.eventually h.ev, h.smooth.reindex hf, h.red.comp hf⟩

structure Family (d : Desk m) {Y : Type} [TopologicalSpace Y]
    (K : Set Y) (s : Y → Shell) : Prop where
  header : ∀ y ∈ K, ∃ r, Header m.φ r (s y)
  period : ∀ y ∈ K, (s y).p = d.s.p
  tracks : Tracks m.order K (Shell.g ∘ s)
  tracks_f : Tracks m.order K (Shell.f ∘ s)

namespace Family

variable {Y : Type} [TopologicalSpace Y] {K : Set Y} {s : Y → Shell}
    (h : Family d K s) {y} (hy : y ∈ K)
include h hy

lemma chamber : TendsCOn m.order (𝓝[K] y) (fun t => (s t).i) (s y).i Weak.tube :=
  fun _ _ => Cyl.tendsCOn_back (WithTop.coe_le_coe.mpr le_top) (h.tracks _ hy) .i _ (mem_univ _)

variable [HeaderFace]

lemma stable : Stable d (s y) := by
  refine ⟨h.header _ hy, h.period _ hy, ?_⟩
  obtain ⟨_, hr⟩ := h.header _ hy
  have ep : (s y).P = d.j.P := congrArg (fun n : ℕ => Cyl.shift n) (h.period _ hy)
  rw [← ep]
  exact ⟨congrFun hr.setting.periodic.metric,
    fun z hz => hr.setting.setup.regular z (tube_sub hz),
    fun z hz => (h.chamber hy z hz).contDiffAt⟩

lemma morph [FirstCountableTopology Y] [HeaderStrong] :
    Morph d (𝓝[K] y) s (s y) := by
  have ev : ∀ᶠ t in 𝓝[K] y, Stable d (s t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht using h.stable ht
  refine ⟨h.stable hy, ev,
    ⟨(h.stable hy).clean, ev.mono (fun _ ht => ht.clean), h.chamber hy⟩, ?_⟩
  have le : m.φ.j ≤ m.order := by unfold Brief.order; omega
  have hs : StrongShell m.φ (𝓝[K] y) s (s y) :=

    ⟨ev.mono (fun _ ht => ht.period.trans (h.period _ hy).symm),
      ev.mono (fun _ ht => ht.header.choose_spec.coated),
      fun _ hx => (h.tracks y hy _ hx).of_le (Nat.cast_le.mpr le),
      fun _ hx => (h.tracks_f y hy _ hx).of_le (Nat.cast_le.mpr le)⟩
  obtain ⟨_, hr⟩ := h.header _ hy
  exact ((hr.faceConvergence hs).red 0 (mem_univ _)).tendsto_apply tendsto_const_nhds

end Family

namespace Stable

variable [HeaderFace] {s : Shell} (h : Stable d s)
include h

omit [HeaderFace] in
lemma P : s.P = d.j.P := congrArg (fun n : ℕ => Cyl.shift n) h.period

lemma red_point (t) : Frame.point s.i (s.red 0) t = tx t (s.red t).1 :=
  show tx t (pRay s.i 0 (s.red 0) t).1 = _ from
    congrArg (fun e : Phase => tx t e.1) (h.header.choose_spec.pRay_red 0 t)

lemma red_rad (t) : rad (s.red t).1 ∈ Ioo 0.0995 0.104 := by
  obtain ⟨_, hr⟩ := h.header
  rw [Shell.red, hr.setting.valid.rad_phase]
  exact hr.front.band _ _

lemma red_mem (t) : Frame.point s.i (s.red 0) t ∈ Weak.tube := by
  rw [h.red_point, Weak.tube, mem_ofPred_eq, sp_tx]
  exact (h.red_rad t).2.trans (by norm_num)

lemma redFrame :
    Frame.Red d.j.a d.j.P s.i (s.red 0) (s.rates m.θ.a) :=
  h.P ▸ h.header.choose_spec.frame_red

lemma present : Frame.Present d.j.a d.j.P s.i (s.red 0) := by
  rw [← h.P]
  exact h.header.choose_spec.frame_red

end Stable

lemma Morph.follow [HeaderFace] {s s₀} (h : Morph d l s s₀) :
    Frame.Follow d.j.a m.order l
      (fun _ _ => d.j.P) (fun i _ => (s i).i) (fun i _ => (s i).red 0)
      (fun _ => d.j.P) (fun _ => s₀.i) (fun _ => s₀.red 0) (0 : ℝ) where
  periodic := .of_forall fun _ => h.base.clean.per
  eventually_periodic := tendsto_fst.eventually (h.ev.mono fun _ hi => hi.clean.per)
  tends_period := tendsCAt_fixed
  present := h.base.present
  plot := fun t _ => h.smooth.dummy _ (h.base.red_mem t)
  fixed := .of_forall fun _ => h.base.redFrame.toFixed
  eventually_fixed := tendsto_fst.eventually (h.ev.mono fun _ hi => hi.redFrame.toFixed)
  continuous := continuousAt_const
  tendsto := h.red.comp tendsto_fst

lemma Morph.resolve [HeaderFace] [Frame.ReadingAPI] {s s₀} (h : Morph d l s s₀)
    {f : ι → Phase} (hf : Tendsto f l (𝓝 (s₀.red 0)))
    (he : ∀ᶠ i in l, Frame.Fixed d.j.P (s i).i (f i)) :
    ∀ᶠ i in l, f i = (s i).red 0 := by
  obtain ⟨_, eq⟩ := (h.follow.facts order_two).residual
  filter_upwards [(tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds hf)).eventually eq, he]
    with i hi he
  have h' := hi.2
  dsimp only [id] at h'
  rwa [he.fixed, dist_self, mul_zero, dist_le_zero] at h'

end

/-! ## The strong disk -/

abbrev origin (d : Desk m) : Origin m :=
  ⟨d.s, d.kit, d.z 0, d.stage, d.wing⟩

def bg (d : Desk m) (u : m.Zone) : BG d.kit d.j :=
  ⟨(d.bg u).i, d.z u⟩

lemma loss_base (d : Desk m) : d.j.loss ≤ m.order := by
  change 151 ≤ _
  have := order_big (m := m); omega

structure Base [SiteCore] (d : Desk m) : Prop extends d.Base where
  valid : m.Valid

structure Warm (d : Desk m) (u : m.Zone) : Prop where
  disk : u ∈ d.disk
  sound : (bg d u).Sound Weak.tube
  source : (bg d u).source = (d.bg u).red 0
  gate : ∀ a ∈ m.c.gates, (bg d u).sample.gate a ∈ Weak.tube

lemma Warm.pinned [SiteCore] {u} (h : Warm d u) (b : Base d) (hu : u.2.1 = 0) :
    (bg d u).Pinned := fun n hn =>
  (b.detune u h.disk ⟨n, hn⟩).trans (congrFun hu _)

namespace Base

variable [SiteCore] (b : Base d) {u : m.Zone}
include b

lemma disk : d.disk ∈ 𝓝 0 := Metric.closedBall_mem_nhds _ b.radius

lemma disk_zero : 0 ∈ d.disk := mem_of_mem_nhds b.disk

lemma bg_zero : bg d 0 = (origin d).u := by rw [bg, b.zero]; rfl

lemma loss_top : (High.topJob d.j).loss ≤ m.order := by
  change m.π.design.J + 4 * m.θ.a + 150 ≤ _
  rw [b.valid.J]
  have := order_big (m := m); omega

lemma J_le : d.j.d.J + 2 ≤ m.order := by
  change m.π.design.J + 2 ≤ _
  rw [b.valid.J]
  have := order_big (m := m); omega

lemma J : 2 ≤ d.j.d.J := b.valid.design.J

lemma family : Family d d.disk d.bg :=
  ⟨fun _ hu => ⟨_, b.header _ hu⟩, b.period, b.tracks, b.tracks_f⟩

variable [HeaderFace]

lemma stable (hu : u ∈ d.disk) : Stable d (d.bg u) := b.family.stable hu

lemma sound (hu : u ∈ d.disk) (ha : d.kit.Accepts d.j Weak.tube (d.bg u).i (d.z u) 0) :
    (bg d u).Sound Weak.tube :=
  let c := (b.stable hu).clean.of_le (loss_base d)
  ⟨b.works.choose_spec.of_le (Nat.zero_le _), ha,
    fun z hz => ⟨c.reg z (interior_subset hz), c.cd z (interior_subset hz)⟩⟩

lemma good : (origin d).Good := by
  have s : Stable d d.s.shell := b.zero ▸ b.stable b.disk_zero
  have sound := b.sound b.disk_zero (by rw [b.zero]; exact b.mounted.accepts)
  rw [b.bg_zero] at sound
  exact ⟨b.marked.geo, s.header.choose_spec.front.band, sound, b.mounted, b.spare, b.hinges,
    b.wing.isOpen, b.wing.periodic⟩

lemma warm_zero [MarkAPI] [DAGAPI] : Warm d 0 := by
  refine ⟨b.disk_zero, ?_, ?_, ?_⟩ <;> rw [b.bg_zero]
  · exact b.good.sound
  · rw [b.zero, b.good.mount.source]; exact b.marked.geo.source
  · exact fun _ ha => b.good.gate ha

variable [HeaderStrong] {y : ι → m.Zone}

lemma morph (hu : u ∈ d.disk) (t : Tendsto y l (𝓝[d.disk] u)) :
    Morph d l (d.bg ∘ y) (d.bg u) := (b.family.morph hu).reindex t

lemma track (hu : Warm d u) (t : Tendsto y l (𝓝[d.disk] u)) :
    BG.Tracks Weak.tube l (bg d ∘ y) (bg d u) := by
  have c := (b.morph hu.disk t).smooth.of_le (loss_base d)
  refine ⟨hu.sound, ?_, fun p _ => tendsto_pi_nhds.mp ((b.cont u hu.disk).tendsto.comp t) p⟩
  rw [tube_open.interior_eq]
  exact ⟨c.tends, c.base.reg, fun z hz => (c.ev_reg z hz).mono fun _ h => h.sliced,
    c.base.per, c.ev.mono fun _ h => h.per⟩

variable [MarkAPI] [DAGAPI]

lemma warms [Frame.ReadingAPI] :
    ∀ᶠ u in 𝓝 0, Warm d u := by
  have t : Tendsto id (𝓝 0) (𝓝[d.disk] 0) := by
    rw [nhdsWithin_eq_nhds.mpr b.disk]; exact tendsto_id
  have h := b.warm_zero
  have g := b.track h t
  have src := (b.morph h.disk t).resolve (h.source ▸ g.source)
    (g.accepts.mono fun _ ha => ha.valid.red.choose_spec.toFixed)
  have gates : ∀ᶠ u in 𝓝 0, ∀ a ∈ m.c.gates, (bg d u).sample.gate a ∈ Weak.tube :=
    (eventually_all_finset _).mpr fun a ha =>
      ((g.sample.gate a ha).tendsto_apply tendsto_const_nhds).eventually
        (tube_open.eventually_mem (h.gate a ha))
  filter_upwards [b.disk, g.accepts, src, gates] with u hu ha e gates using ⟨hu, b.sound hu ha, e, gates⟩

end Base

/-! ## Hinge disks -/

def Layout.disk (L : Layout (origin d)) (n : Node) : BH.Disk m.Zone where
  J := d.j.d.J
  P := d.j.P
  rate := d.j.d.rate n
  gap := d.j.d.gap
  U := Weak.tube
  v := L.joint n
  orig := 0
  l := 𝓝 0
  g u := (bg d u).g
  c u := (bg d u).cell n

namespace Base

variable [SiteCore] (b : Base d) {L : Layout (origin d)} {n : Node}
include b

lemma safe {G} (h : Clean d.j.P m.order G) : BH.Safe (L.disk n) G :=
  ⟨h.per, h.reg, (h.of_le (max_le (by have := order_big (m := m); omega) b.J_le)).cd⟩

lemma tendsto_disk {f : ι → m.Zone} (t : Tendsto f l (𝓝 0)) :
    Tendsto f l (𝓝[d.disk] 0) := by
  rwa [nhdsWithin_eq_nhds.mpr b.disk]

variable [HeaderFace] [EndAPI] (hn : n ∈ m.c.nodes)
include hn

lemma leg (t) : Through (bg d 0).g Weak.tube 0 ((bg d 0).bridge n) t := by
  rw [b.bg_zero]; exact b.good.bridge_leg hn t

variable [HeaderStrong] [MarkAPI] [DAGAPI] [Frame.ReadingAPI] [CellAPI]

lemma hinge (h : L.Fits) : BH.Base (L.disk n) where
  depth := b.J
  gap := b.valid.design.gap.1
  op := tube_open
  echo x := by simp [Layout.disk, Weak.tube, sp_add]
  countable := inferInstanceAs (𝓝 (0 : m.Zone)).IsCountablyGenerated
  central := pure_le_nhds _
  safe := b.warms.mono fun _ hu => b.safe (b.stable hu.disk).clean
  cells := b.warms.mono fun _ hu => hu.sound.cell hn
  zero := b.detune _ b.disk_zero ⟨_, hn⟩
  through := b.leg hn _
  hinge := by
    have lp : 0 < m.θ.Λ := by linarith [b.valid.design.gap.1, b.valid.design.gap.2]
    refine ⟨_, lp, b.valid.design.rate _ hn, ?_⟩
    show Hinge _ _ (bg d 0).g ((bg d 0).bridge n) _
    rw [b.bg_zero]; exact (h.joint _ hn).hinge
  tends := ((b.morph b.disk_zero (b.tendsto_disk tendsto_id)).smooth.of_le b.J_le).tends
  dir := (b.track b.warm_zero (b.tendsto_disk tendsto_id)).dir hn

lemma site (L : Layout (origin d)) :
    ∀ᶠ u in 𝓝 0, ContinuousAt (L.disk n).site u := by
  let τ := (L.disk n).τ
  let t := b.tendsto_disk tendsto_id
  have lite := (b.morph b.disk_zero t).smooth.lite order_two
  have he : ∀ᶠ u in 𝓝 0, Through (bg d u).g Weak.tube 0 ((bg d u).bridge n) τ :=
    (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds
      (((b.track b.warm_zero t).bridge hn).prodMk_nhds tendsto_const_nhds))).eventually
      (lite.eventually_through (b.leg hn τ))
  filter_upwards [b.warms, eventually_mem_nhds_iff.mpr b.disk, he] with u hu disk leg
  have t : Tendsto id (𝓝 u) (𝓝[d.disk] u) := by
    rw [nhdsWithin_eq_nhds.mpr disk]; exact tendsto_id
  have lite := (b.morph hu.disk t).smooth.lite order_two
  exact tendsto_tx₄ tendsto_const_nhds ((lite.flow _ leg).tendsto_apply
    (tendsto_const_nhds.prodMk_nhds
      (((b.track hu t).bridge hn).prodMk_nhds tendsto_const_nhds))).fst_nhds

end Base

/-! ## Profile bank -/

def Layout.cart {o : Origin m} (L : Layout o) : Desk.Cart where
  slots := Place.slots m
  tiny := Place.tiny m
  v := L.v ∘ Place.place m

lemma tiny_sub : Place.tiny m ⊆ Place.slots m := Finset.filter_subset _ _

namespace Layout.Fits

variable [MarkAPI] {L : Layout (origin d)} (h : L.Fits)
include h

lemma valid [DAGAPI] [EndAPI] : d.Valid L.cart where
  sub := tiny_sub
  seat := by
    intro _ hi
    obtain ⟨p, hp, rfl⟩ := Place.slot.mp hi
    simp only [cart, Function.comp_apply, Place.back hp]
    exact h.seat hp
  stage := by
    intro _ hi
    obtain ⟨p, hp, rfl⟩ := Place.slot.mp (tiny_sub hi)
    have z := h.zone hp
    rw [ite_eq_right (by simp [(Place.is_tiny hp).mp hi])] at z
    simp only [cart, Function.comp_apply, Place.back hp]
    exact z
  wing := by
    intro _ hi
    obtain ⟨p, hp, rfl⟩ := Place.slot.mp (Finset.mem_sdiff.mp hi).1
    have z := h.zone hp
    rw [ite_eq_left ((Place.is_big hp).mp hi)] at z
    simp only [cart, Function.comp_apply, Place.back hp]
    exact z
  apart := by
    intro _ hi _ hj k
    obtain ⟨p, hp, rfl⟩ := Place.slot.mp hi
    obtain ⟨q, hq, rfl⟩ := Place.slot.mp hj
    simp only [cart, Function.comp_apply, Place.back hp, Place.back hq]
    exact fun e => congrArg _ (h.apart hp hq e)

lemma tube_mem [SiteCore] (b : Base d) {p} (hp : p ∈ Place.all m) :
    L.pos p ∈ Weak.tube := by
  have z := h.zone hp
  have r := b.valid.farm.rho_lt.trans (show 1e-3 < (0.112 : ℝ) by norm_num)
  split at z
  · exact (b.wing.tube _ z).trans r
  · exact (b.stage.tube _ z).trans r

end Layout.Fits

structure Bank (d : Desk m) where
  L : Layout (origin d)
  recipe : High.Recipe d.j
  pair : Cord → Fin 2 → High.H d.j → Profile
  lens : Node → ℝ → Profile

def cap (m : Brief) (o : Desk.Offer) : Place → Set (V 3) :=
  o.cap ∘ Place.num m

namespace Bank

variable (b : Bank d)

abbrev disk := b.L.disk

def PairLaw (w : Cord) (h : High.H d.j) : Prop :=
  let t := target w
  let u := (origin d).u
  (b.L.pair w).Law u.g (u.sample.U t) (u.sample.event t.cord) (flightHalf t.side)
    (fun i => b.pair w i h) d.j.d.J (b.L.Q t h)

structure Good : Prop where
  fits : b.L.Fits
  recipe : ∃ A, b.recipe.Good A
  benefit : b.recipe.Benefit (origin d).u.sample b.L.Q
  prepares : ∀ n ∈ m.c.nodes, BH.Prepares (b.disk n) (b.lens n)
  seam : ∀ n ∈ m.c.nodes, (b.disk n).seam.Good
  site : ∀ n ∈ m.c.nodes, (b.disk n).site 0 = b.L.pos (.joint n)

structure Planned (o : Desk.Offer) : Prop extends b.Good where
  tiny : b.recipe.Good (cap m o ∘ Place.lamp)
  pairs : ∀ w ∈ m.c.cords, ∃ T ∈ 𝓝 0, (∀ i, Profile.Family (b.pair w i) T) ∧
    (∀ i, ∀ h ∈ T, (b.pair w i h).Support (cap m o (.pair w i))) ∧
    ∀ h ∈ T, b.PairLaw w h
  joints : ∀ n ∈ m.c.nodes, ∃ I ∈ 𝓝 (b.disk n).rate, Profile.Family (b.lens n) I ∧
    ∀ l ∈ I, (b.lens n l).Support (cap m o (.joint n))

theorem plan [SiteCore] [HeaderFace] [EndAPI] [HeaderStrong] [MarkAPI] [DAGAPI]
    [Frame.ReadingAPI] [CellAPI] [BH.API]
    (base : Base d) {L : Layout (origin d)} (h : L.Fits)
    {o} (v : d.Viable L.cart o) :
    ∃ b : Bank d, b.L = L ∧ b.Planned o := by
  have beam {p} (hp : p ∈ Place.all m) : High.Beam (cap m o p) :=
    let ⟨_, a, c, _⟩ := v.cap _ (Place.number hp)
    ⟨_, c, a⟩
  obtain ⟨r, hr, hb⟩ := h.recipe (cap m o ∘ Place.lamp)
    (fun _ ha => beam (Place.lamp_mem.mpr ha))
  have pairs := fun w hw => h.program w hw (cap m o ∘ Place.pair w)
    (fun i => beam (Place.pair_mem.mpr hw))
  choose! T hT pairs using pairs
  choose! f hf using pairs
  have joints := fun (n : Node) (hn : n ∈ m.c.nodes) =>
    let hp := Place.joint_mem.mpr hn
    show (L.disk n).seam.Good ∧ (L.disk n).site 0 = L.pos (.joint n) ∧
        ∃ lens, BH.Prepares (L.disk n) lens ∧
          ∃ I ∈ 𝓝 (L.disk n).rate, Profile.Family lens I ∧
            ∀ l ∈ I, (lens l).Support (cap m o (.joint n)) by
      obtain ⟨_, a, c, e⟩ := v.cap _ (Place.number hp)
      simp only [Layout.cart, Function.comp_apply, Place.back hp] at e
      obtain ⟨g, s, -, lens⟩ := BH.design (base.hinge hn h) c a (e (h.joint n hn).round)
      exact ⟨g, s, lens⟩
  choose! lens prepares joints' using fun n hn => (joints n hn).2.2
  exact ⟨⟨L, r, f, lens⟩, rfl,
    ⟨h, ⟨_, hr⟩, hb, prepares, fun n hn => (joints n hn).1, fun n hn => (joints n hn).2.1⟩,
    hr, fun w hw => ⟨_, hT w hw, hf w hw⟩, joints'⟩

end Bank

/-! ## The full dial

Order: pin, detunings, endpoint displacement, low, rate
deviations, pair-site displacements, high. -/

abbrev Rates (m : Brief) := m.c.nodes → ℝ
abbrev Miss (m : Brief) := m.c.sockets → V 3
abbrev Low (m : Brief) := (m.job .base 0).rows → ℝ
abbrev Shear (m : Brief) := m.c.cords → Fin 2 → V 3
abbrev Peaks (m : Brief) := High.H (m.job .base 0)

abbrev Panel (m : Brief) := Miss m × Low m × Rates m × Shear m × Peaks m
abbrev Box (m : Brief) := Rates m × Panel m
abbrev Dial (m : Brief) := ℝ × Box m

namespace Dial

def extend {A E : Type} [Zero E] {s : Finset A} (f : s → E) (a : A) : E :=
  open scoped Classical in if h : a ∈ s then f ⟨a, h⟩ else 0

private lemma extend_eq {A E : Type} [Zero E] {s : Finset A} (f : s → E) {a} (ha : a ∈ s) :
    extend f a = f ⟨a, ha⟩ := dite_eq_left ha

private lemma extend_zero {A E : Type} [Zero E] {s : Finset A} (a) :
    extend (0 : s → E) a = 0 := by unfold extend; split <;> rfl

variable (x : Dial m)

def pin : ℝ := x.1
def det : Rates m := x.2.1
def miss : Miss m := x.2.2.1
def low : Low m := x.2.2.2.1
def rate : Rates m := x.2.2.2.2.1
def shear : Shear m := x.2.2.2.2.2.1
def high : Peaks m := x.2.2.2.2.2.2

def y : m.Zone := (x.pin, x.det, x.low)
def refY : m.Zone := (0, 0, x.low)

def shift : Cord → Fin 2 → V 3 := extend x.shear
def offset : Socket → V 3 := extend x.miss
def frequency (n) := m.π.design.rate n + extend x.rate n

lemma shift_eq {w} (hw : w ∈ m.c.cords) : x.shift w = x.shear ⟨w, hw⟩ := extend_eq _ hw
lemma offset_eq {w} (hw : w ∈ m.c.sockets) : x.offset w = x.miss ⟨w, hw⟩ := extend_eq _ hw
lemma frequency_eq {n} (hn : n ∈ m.c.nodes) :
    x.frequency n = m.π.design.rate n + x.rate ⟨n, hn⟩ := by
  rw [frequency, extend_eq _ hn]

lemma offset_zero (w) : (0 : Dial m).offset w = 0 := extend_zero w
lemma frequency_zero (n) : (0 : Dial m).frequency n = m.π.design.rate n := by
  change _ + extend (0 : Rates m) n = _
  rw [extend_zero, add_zero]

lemma c_pin : Continuous (@pin m) := continuous_fst
lemma c_det : Continuous (@det m) := continuous_snd.fst
lemma c_miss : Continuous (@miss m) := continuous_snd.snd.fst
lemma c_low : Continuous (@low m) := continuous_snd.snd.snd.fst
lemma c_rate : Continuous (@rate m) := continuous_snd.snd.snd.snd.fst
lemma c_shear : Continuous (@shear m) := continuous_snd.snd.snd.snd.snd.fst
lemma c_high : Continuous (@high m) := continuous_snd.snd.snd.snd.snd.snd
lemma c_y : Continuous (@y m) := c_pin.prodMk (c_det.prodMk c_low)
lemma c_refY : Continuous (@refY m) := continuous_const.prodMk (continuous_const.prodMk c_low)

private lemma c_extend {A E : Type} [Zero E] [TopologicalSpace E] (s : Finset A) (a : A) :
    Continuous (fun f : s → E => extend f a) := by
  by_cases h : a ∈ s
  · simp only [extend_eq _ h]; exact continuous_apply _
  · simp only [extend, dite_eq_right h]; exact continuous_const

lemma c_shift (w i) : Continuous (fun x : Dial m => x.shift w i) :=
  (continuous_apply _).comp ((c_extend _ w).comp c_shear)

lemma c_offset (w) : Continuous (fun x : Dial m => x.offset w) :=
  (c_extend _ w).comp c_miss

lemma c_frequency (n) : Continuous (fun x : Dial m => x.frequency n) :=
  continuous_const.add ((c_extend _ n).comp c_rate)

end Dial

/-! ## The request and the compact parameter domain -/

abbrev raw (d : Desk m) (x : Dial m) : Shell := d.bg x.y

abbrev refBG (d : Desk m) (x : Dial m) : BG d.kit d.j := bg d x.refY

namespace Bank

variable (b : Bank d)

def pos (x : Dial m) : Place → V 4
  | .joint n => (b.disk n).site x.y
  | .pair w i => b.L.pos (.pair w i) - tx 0 (x.shift w i)
  | .lamp a => (refBG d x).sample.gate a

def profile (x : Dial m) : Place → Profile
  | .joint n => b.lens n (x.frequency n)
  | .pair w i => b.pair w i x.high
  | .lamp a => b.recipe.tiny a x.high

def Repairs (p : Place) (F : Mat 4 4 → Mat 4 4) : Prop :=
  let A := d.s.i (b.L.pos p)
  let v := b.L.v p
  F A = v.E ∧ ContDiffAt ℝ ω F A ∧
    ∀ᶠ G in 𝓝 A, Sliced G → Seat (fun _ => G) { v with E := F G }

def frame (p : Place) := Classical.epsilon (b.Repairs p)

def v (x : Dial m) (p : Place) : Vertex :=
  let z := b.pos x p
  ⟨z, b.frame p ((raw d x).i z), (b.L.v p).L⟩

def cast : Cast (Dial m) where
  slots := Place.slots m
  tiny := Place.tiny m
  v x := b.v x ∘ Place.place m
  profile x := b.profile x ∘ Place.place m

def hot (x : Dial m) := b.cast.hot d.j.P x

lemma cast_v (x : Dial m) {p} (hp : p ∈ Place.all m) :
    b.cast.v x (Place.num m p) = b.v x p := congrArg (b.v x) (Place.back hp)

lemma cast_profile (x : Dial m) {p} (hp : p ∈ Place.all m) :
    b.cast.profile x (Place.num m p) = b.profile x p := congrArg (b.profile x) (Place.back hp)

lemma hot_eq (x : Dial m) : b.hot x = Weak.hot m d.j.P (b.pos x) := by
  ext z
  constructor
  · rintro ⟨i, hi, k, e⟩
    obtain ⟨p, hp, rfl⟩ := Place.slot.mp (Finset.mem_sdiff.mp hi).1
    rw [b.cast_v x hp] at e
    exact ⟨p, hp, (Place.is_big hp).mp hi, k, e⟩
  · rintro ⟨p, hp, hb, k, e⟩
    refine ⟨_, (Place.is_big hp).mpr hb, k, ?_⟩
    rw [b.cast_v x hp]; exact e

lemma pair_time (x) (w) (i) :
    (b.v x (.pair w i)).x 0 = (b.L.pair w).time i := sub_zero _

lemma pair_sp (x) (w) (i) :
    sp (b.v x (.pair w i)).x = sp ((b.L.pair w).v i).x - x.shift w i := by
  change sp (_ - tx _ _) = _
  rw [sp_sub, sp_tx]; rfl

namespace Good

variable {b} (h : b.Good) [SiteCore] (base : Base d)
include h

omit [SiteCore] in
lemma repairs [DAGAPI] [MarkAPI] {p} (hp : p ∈ Place.all m) :
    b.Repairs p (b.frame p) :=
  Classical.epsilon_spec (h.fits.seat hp).track_any

include base
variable {x : Dial m}

lemma pos_eq (y : x.y = 0) (s : x.shear = 0) {p} (hp : p ∈ Place.all m) :
    b.pos x p = b.L.pos p := by
  cases p with
  | joint =>
    rw [pos, y]
    exact h.site _ (Place.joint_mem.mp hp)
  | pair w i =>
    rw [pos, x.shift_eq (Place.pair_mem.mp hp), s]
    change _ - tx 0 0 = _
    rw [tx_zero_zero, sub_zero]
  | lamp =>
    have l : x.low = 0 := congrArg (fun t => t.2.2) y
    have u : x.refY = 0 := by rw [Dial.refY, l]; rfl
    rw [pos, refBG, u, base.bg_zero]
    rfl

lemma hot (y : x.y = 0) (s : x.shear = 0) : b.hot x = b.L.heat := by
  rw [hot_eq, Layout.heat]
  ext z
  constructor <;> rintro ⟨p, hp, hb, k, e⟩
  · rw [h.pos_eq base y s hp] at e
    exact ⟨p, hp, hb, k, e⟩
  · exact ⟨p, hp, hb, k, (h.pos_eq base y s hp).symm ▸ e⟩

variable [DAGAPI] [MarkAPI]

lemma atVertex (y : x.y = 0) {p} (hp : p ∈ Place.all m) (z : b.pos x p = b.L.pos p) :
    b.v x p = b.L.v p := by
  have e := (h.repairs hp).1
  rw [v]
  rw [raw, y, base.zero, z, e]
  rfl

lemma joint_v (y : x.y = 0) {n} (hn : n ∈ m.c.nodes) :
    b.v x (.joint n) = b.L.joint n := by
  apply h.atVertex base y (Place.joint_mem.mpr hn)
  rw [pos, y, h.site n hn]

lemma v_eq (y : x.y = 0) (s : x.shear = 0) {p} (hp : p ∈ Place.all m) :
    b.v x p = b.L.v p :=
  h.atVertex base y hp (h.pos_eq base y s hp)

end Good

def Pathway (n : Node) (K : Set (Dial m)) :=
  let v := b.L.joint n
  ∃ H ∈ 𝓝 (v.cut.ofChart 0), ∀ x ∈ K, x.y = 0 →
    ∀ e ∈ H, Span d.s.i Weak.tube (b.hot x) v.x .past d.j.P 0 e

structure Ready [SiteCore] (K : Set (Dial m)) : Prop extends b.Good where
  base : Base d
  compact : IsCompact K
  nhds : K ∈ 𝓝 0
  path : ∀ n ∈ m.c.nodes, b.Pathway n K
  raw : ∀ x ∈ K, Warm d x.y
  ref : ∀ x ∈ K, Warm d x.refY
  law : ∀ x ∈ K, ∀ w ∈ m.c.cords, b.PairLaw w x.high

namespace Planned

local notation "small" => smallSets (𝓝 (0 : Dial m))
variable {b} {o : Desk.Offer} (h : b.Planned o)
include h

lemma family {p} (hp : p ∈ Place.all m) :
    ∀ᶠ K in small, Profile.Family (fun x => b.profile x p) K ∧
      ∀ x ∈ K, (b.profile x p).Support (cap m o p) := by
  cases p with
  | joint n =>
    obtain ⟨I, hI, hf, hs⟩ := h.joints n (Place.joint_mem.mp hp)
    have e : ∀ᶠ x : Dial m in 𝓝 0, x.frequency n ∈ I :=
      (Dial.c_frequency n).continuousAt.tendsto (by rwa [Dial.frequency_zero])
    filter_upwards [e.smallSets] with K hK
    exact ⟨hf.comp (Dial.c_frequency n).continuousOn (fun _ hx => hK _ hx), fun _ hx => hs _ (hK _ hx)⟩
  | pair w i =>
    obtain ⟨T, hT, hf, hs, -⟩ := h.pairs w (Place.pair_mem.mp hp)
    have e : ∀ᶠ x : Dial m in 𝓝 0, x.high ∈ T := Dial.c_high.continuousAt.tendsto hT
    filter_upwards [e.smallSets] with K hK
    exact ⟨(hf i).comp Dial.c_high.continuousOn (fun _ hx => hK _ hx), fun _ hx => hs i _ (hK _ hx)⟩
  | lamp a =>
    have ha := Place.lamp_mem.mp hp
    exact .of_forall fun _ =>
      ⟨(h.tiny.family a ha).comp Dial.c_high.continuousOn (mapsTo_univ ..),
        fun _ _ => h.tiny.support a ha _⟩

lemma law :
    ∀ᶠ x : Dial m in 𝓝 0, ∀ w ∈ m.c.cords, b.PairLaw w x.high := by
  refine (eventually_all_finset _).mpr fun w hw => ?_
  obtain ⟨T, hT, -, -, hl⟩ := h.pairs w hw
  exact Dial.c_high.continuousAt.tendsto.eventually (mem_of_superset hT fun _ hx => hl _ hx)

variable [SiteCore] [HeaderFace] [EndAPI] [HeaderStrong] [MarkAPI] [DAGAPI]
  [Frame.ReadingAPI] [CellAPI] (base : Base d)
include base

omit h [EndAPI] [CellAPI] in
private lemma sees :
    ∀ᶠ x : Dial m in 𝓝 0, Warm d x.y ∧ Tendsto Dial.y (𝓝 x) (𝓝[d.disk] x.y) ∧
      Warm d x.refY ∧ Tendsto Dial.refY (𝓝 x) (𝓝[d.disk] x.refY) := by
  have g {f : Dial m → m.Zone} (cf : Continuous f) (e : f 0 = 0) :

      ∀ᶠ x in 𝓝 0, Warm d (f x) ∧ Tendsto f (𝓝 x) (𝓝[d.disk] (f x)) := by
    have t := cf.continuousAt (x := 0) |>.tendsto
    rw [e] at t
    filter_upwards [t.eventually base.warms, t.eventually (eventually_mem_nhds_iff.mpr base.disk)]
      with x hx mem
    rw [nhdsWithin_eq_nhds.mpr mem]; exact ⟨hx, cf.continuousAt⟩
  simpa only [and_assoc] using (g Dial.c_y rfl).and (g Dial.c_refY rfl)

omit h in
lemma pos_cont {p} (hp : p ∈ Place.all m) :
    ∀ᶠ x in 𝓝 0, ContinuousAt (fun y => b.pos y p) x := by
  cases p with
  | joint n =>
    filter_upwards [Dial.c_y.continuousAt (x := (0 : Dial m)) |>.eventually
      (base.site (Place.joint_mem.mp hp) b.L)] with x hx
    exact hx.comp Dial.c_y.continuousAt
  | pair w i =>
    exact .of_forall fun _ => tendsto_const_nhds.sub (tendsto_tx₄ tendsto_const_nhds
      (Dial.c_shift w i).continuousAt.tendsto)
  | lamp a =>
    filter_upwards [sees base] with x hx
    have g := base.track hx.2.2.1 hx.2.2.2
    exact ((g.sample.gate a (m.c.mem_emitters.mp (Place.lamp_mem.mp hp)).1).tendsto_apply
      tendsto_const_nhds)

lemma position (p) (hp : p ∈ Place.all m) :
    Tendsto (fun x => b.pos x p) (𝓝 0) (𝓝 (b.L.pos p)) := by
  rw [← h.pos_eq base (x := 0) rfl rfl hp]
  exact (pos_cont base hp).self_of_nhds

lemma pathway [SectionAPI] : ∀ᶠ K in small, ∀ n ∈ m.c.nodes, b.Pathway n K := by
  refine (eventually_all_finset _).mpr fun n hn => ?_
  obtain ⟨H, hH, e⟩ := h.fits.span (h.position base) hn
  filter_upwards [e.smallSets] with K hK
  refine ⟨H, hH, fun x hx y => ?_⟩
  rw [hot_eq]
  exact hK x hx (by rw [pos, y, h.site n hn]; rfl)

lemma vertex {p} (hp : p ∈ Place.all m) :
    ∀ᶠ x in 𝓝 0, ContinuousAt (fun y => b.v y p) x ∧
      (b.v x p).x ∈ Weak.tube ∧ Seat (raw d x).i (b.v x p) := by
  let g := fun x => (raw d x).i (b.pos x p)
  have tube₀ := h.fits.tube_mem base hp
  have pos := h.position base p hp
  have tg : Tendsto g (𝓝 0) (𝓝 (d.s.i (b.L.pos p))) := by
    have c := base.morph base.disk_zero (base.tendsto_disk (f := Dial.y) (l := 𝓝 0) Dial.c_y.continuousAt)
    rw [base.zero] at c
    exact (c.smooth.tends _ tube₀).tendsto_apply pos
  obtain ⟨-, f, ef⟩ := h.repairs hp
  filter_upwards [sees base, pos_cont (b := b) base hp,
    pos.eventually (tube_open.eventually_mem tube₀), tg.eventually ef,
    tg.eventually (f.eventually (by decide))] with x hx cx tx seat fx
  have c := base.morph hx.1.disk hx.2.1
  have cg : ContinuousAt g x := (c.smooth.tends _ tx).tendsto_apply cx
  obtain ⟨s₁, s₂, s₃, s₄⟩ := seat (c.base.clean.reg _ tx).sliced
  refine ⟨?_, tx, s₁, s₂, s₃, s₄⟩
  apply Vertex.tendsto_mk
  · exact cx
  · exact fx.continuousAt.comp cg
  · exact tendsto_const_nhds

variable (viable : d.Viable b.L.cart o)
include viable

lemma slot {i} (hi : i ∈ b.cast.slots) :
    ∀ᶠ K in small,
      ContinuousOn (fun x => b.cast.v x i) K ∧
      Profile.Family (fun x => b.cast.profile x i) K ∧
      ∀ x ∈ K, (b.cast.v x i).x ∈ Weak.tube ∧ Seat (raw d x).i (b.cast.v x i) ∧
        b.cast.v x i ∈ o.window i ∧ (b.cast.profile x i).Support (o.cap i) := by
  obtain ⟨p, hp, rfl⟩ := Place.slot.mp hi
  simp only [b.cast_v _ hp, b.cast_profile _ hp]
  have vx := h.vertex base hp
  have w : ∀ᶠ x in 𝓝 0, b.v x p ∈ o.window (Place.num m p) :=
    vx.self_of_nhds.1.tendsto (by
      have t := viable.window _ hi
      rw [h.v_eq base (x := 0) rfl rfl hp]
      simpa only [Layout.cart, Function.comp_apply, Place.back hp] using t)
  filter_upwards [vx.smallSets, h.family hp, w.smallSets] with K hx f w
  exact ⟨fun x ht => (hx x ht).1.continuousWithinAt, f.1,
    fun x ht => ⟨(hx x ht).2.1, (hx x ht).2.2, w x ht, f.2 x ht⟩⟩

lemma order :
    ∀ᶠ K in small, IsCompact K → d.Order b.L.cart o K Dial.y b.cast := by
  have e := h.fits.apart_ev (h.position base)
  have y : ∀ᶠ x : Dial m in 𝓝 0, x.y ∈ Metric.ball 0 o.tol :=
    Dial.c_y.continuousAt.tendsto (Metric.ball_mem_nhds _ viable.tol.1)
  filter_upwards [(eventually_all_finset _).mpr (fun _ hi => h.slot base viable hi),
    e.smallSets, y.smallSets] with K slots apart y k
  refine ⟨k, fun _ hx => y _ hx, Dial.c_y.continuousOn, ?_, rfl, rfl,
    fun x hx i hi => ((slots i hi).2.2 x hx).2.2.1, fun x hx i hi => ((slots i hi).2.2 x hx).2.2.2⟩
  refine ⟨tiny_sub, fun x hx i hi => ((slots i hi).2.2 x hx).2.1,
    fun x hx i hi => ((slots i hi).2.2 x hx).1, fun i hi => (slots i hi).1, ?_,
    fun i hi => (slots i hi).2.1⟩
  intro x hx i hi j hj k
  obtain ⟨p, hp, rfl⟩ := Place.slot.mp hi
  obtain ⟨q, hq, rfl⟩ := Place.slot.mp hj
  rw [b.cast_v x hp, b.cast_v x hq]
  exact fun e => congrArg _ (apart x hx p hp q hq k e)

theorem ready [SectionAPI] :
    ∃ K, b.Ready K ∧ d.Order b.L.cart o K Dial.y b.cast := by
  obtain ⟨δ, pos, order, path, warm, law⟩ :=
    ((h.order base viable).and ((h.pathway base).and
      ((sees base).smallSets.and h.law.smallSets))).exists_mem_basis_of_smallSets
        Metric.nhds_basis_closedBall
  have k := isCompact_closedBall (0 : Dial m) δ
  exact ⟨_, ⟨h.toGood, base, k, Metric.closedBall_mem_nhds _ pos, path,
    fun x hx => (warm x hx).1, fun x hx => (warm x hx).2.2.1, law⟩, order k⟩

end Planned
end Bank

structure Tape (m : Brief) where
  bad : Bad (Dial m)
  ε : ℝ

structure Bank.Run [SiteCore] (b : Bank d) (K : Set (Dial m)) (t : Hy (Tape m)) :
    Prop extends b.Ready K where
  trouble : d.Trouble K Dial.y b.cast t.ε t.bad

theorem request [SiteCore] [HeaderFace] [EndAPI] [HeaderStrong] [MarkAPI] [DAGAPI]
    [Frame.ReadingAPI] [CellAPI] [SectionAPI] [BH.API] [SlideAPI] [High.PairAPI] [High.RecipeAPI]
    (m' : m.Valid) (hire : d.Hire) :
    ∃ (b : Bank d), ∃ K t, b.Run K @t := by
  have base : Base d := ⟨hire.toBase, m'⟩
  obtain ⟨L, hL⟩ := Layout.plan base.good
  obtain ⟨o, v, pay⟩ := hire.pay L.cart hL.valid
  obtain ⟨b, rfl, h⟩ := Bank.plan base hL v
  obtain ⟨K, k, order⟩ := h.ready base v
  obtain ⟨ε, bad, r⟩ := pay K Dial.y b.cast order
  exact ⟨b, K, ⟨bad, ε⟩, k, r⟩

/-! ## Running the responses -/

section
variable {J k : ℕ} {U hot : Set (V 4)} {ε : Hy ℝ} {g₀ : Met}
  {g G g' G' : Hy Met} {v₀ : Vertex} {v : Hy Vertex} {φ : V 3 → V 4 → ℝ}

lemma Waves.weaken (h : Waves J U hot ε g₀ g G) (le : k ≤ J) :
    Waves k U hot ε g₀ g G :=
  { h with
    bg := fun _ hz => (h.bg _ hz).of_le (Nat.cast_le.mpr (by omega))
    away_metric := fun hx hm z => (h.away_metric hx hm z).of_le (Nat.cast_le.mpr le)
    away_ray := fun hs he ht hm z => (h.away_ray hs he ht hm z).of_le (Nat.cast_le.mpr le) }

lemma Kick.weaken (h : Kick J U hot ε g₀ g G v₀ v φ) (le : k ≤ J) :
    Kick k U hot ε g₀ g G v₀ v φ :=
  ⟨h.toWaves.weaken le, h.site, h.seat, h.mem, fun hs ht he hm _ _ hp hn heq _ ha z =>
    (h.rule hs ht he hm hp hn heq ha z).of_le (Nat.cast_le.mpr le)⟩

lemma Tiny.weaken {H} (h : Tiny J ε g G v₀ v H) (le : k ≤ J) :
    Tiny k ε g G v₀ v H :=
  ⟨h.site, fun z => (h.rule z).of_le (Nat.cast_le.mpr le)⟩

lemma Kick.metric_congr (h : Kick J U hot ε g₀ g G v₀ v φ)
    (eg : Ev (g = g')) (eG : Ev (G = G')) :
    Kick J U hot ε g₀ g' G' v₀ v φ := by
  refine ⟨⟨h.pos, h.small, ?_, h.bg_lite.congr eg, h.lite.congr eG,
    fun hx hm z => (h.away_metric hx hm z).congr ?_ .rfl,
    fun hs he ht hm z => (h.away_ray hs he ht hm z).congr ?_ .rfl⟩,
    h.site, h.seat, h.mem, fun hs ht he hm _ _ hp hn heq _ ha z =>
      (h.rule hs ht he hm hp hn heq ha z).congr ?_ .rfl⟩
  · exact fun _ hz => (h.bg _ hz).congr
      ((tendsto_fst.eventually eg).mono fun _ e => congrFun e _) .rfl
  all_goals
    filter_upwards [tendsto_fst.eventually eg, tendsto_fst.eventually eG] with i e e'
    rw [e, e']

end

structure Take (d : Desk m) where
  x : Dial m
  ε : ℝ
  shell : Shell

namespace Take

variable (f : Take d)

abbrev ref := refBG d f.x
abbrev raw := Weak.raw d f.x

abbrev g : Met := f.raw.i
abbrev G : Met := f.shell.i

end Take

namespace Tape

variable (t : Tape m)

def eligible : Set Param := {u ∈ t.bad.T | ‖(t.bad.σ u).det‖ ≤ t.ε}

def allow (n : Node) : BH.Allow m.Zone :=
  fun y a G => ∃ u ∈ t.eligible,
    y = (t.bad.σ u).y ∧ a = (t.bad.σ u).frequency n ∧ G = (t.bad.shell u).i

def read (d : Desk m) (u : Param) : Take d := ⟨t.bad.σ u, t.ε, t.bad.shell u⟩

abbrev Legal [SiteCore] (d : Desk m) (K : Set (Dial m)) :=
  t.bad.Legal m.φ 0.196 d.s.p m.order
    (Desk.limited K Dial.y t.ε) (Desk.pin Dial.y t.ε) d.won

lemma family [SiteCore] {t : Tape m} {K} (h : t.Legal d K) :
    Family d t.bad.T t.bad.shell :=
  ⟨fun _ hu => ⟨_, h.header _ hu⟩, h.period, h.tracks, h.tracks_f⟩

end Tape

abbrev Screen [SiteCore] (b : Bank d) (f : Hy (Take d)) (x : Dial m) :=
  d.Payload Dial.y b.cast f.ε x f.x f.shell

lemma Screen.kick [SiteCore] {b : Bank d} {f : Hy (Take d)} {x} (h : Screen b f x)
    {p} (hp : p ∈ Place.all m) (hb : p.big) :
    Kick m.order Weak.tube (b.hot x) f.ε (raw d x).i f.g f.G
      (b.v x p) (b.v f.x p) (b.profile x p).phi := by
  simp only [← b.cast_v _ hp, ← b.cast_profile _ hp]
  exact h.reply.kick _ ((Place.is_big hp).mpr hb)

lemma Screen.tiny [SiteCore] {b : Bank d} {f : Hy (Take d)} {x} (h : Screen b f x)
    {p} (hp : p ∈ Place.all m) (hb : p.big = false) :
    Tiny m.order f.ε f.g f.G (b.v x p) (b.v f.x p)
      (Cyl.met (b.profile x p).wave) := by
  simp only [← b.cast_v _ hp, ← b.cast_profile _ hp]
  exact h.reply.tiny _ ((Place.is_tiny hp).mpr hb)

lemma Bank.detune [SiteCore] (b : Bank d) (base : Base d) {x : Dial m}
    (hx : Warm d x.y) {n} (hn : n ∈ m.c.nodes) :
    (b.disk n).detune x.y = x.det ⟨n, hn⟩ :=
  base.detune _ hx.disk ⟨_, hn⟩

lemma Bank.original [SiteCore] (b : Bank d) (base : Base d) (n) :
    (b.disk n).g 0 = d.s.i := congrArg Shell.i base.zero

namespace Bank.Run
open SmoothBranching.Ultra.Extensions

variable [SiteCore] {b : Bank d} {K} {t : Hy (Tape m)} (r : b.Run K t)
include r

lemma pos : Ev (0 < t.ε) := r.trouble.small.mem_of_within
lemma small : Near (𝓝 0) t.ε := r.trouble.small.of_within
lemma legal : Ev (t.Legal d K) := r.trouble.legal

lemma limits {u : Hy Param} (hu : Ev (u ∈ t.eligible)) :
    ∃ x ∈ K, Near (𝓝 x) (t.bad.σ u) ∧ Screen b (t.read d u) x ∧
      x.pin = 0 ∧ x.det = 0 := by
  have hm : Ev (u ∈ t.bad.T) := hu.mono (·.1)
  have h : Ev (t.bad.σ u ∈ K ∧ |(t.bad.σ u).pin| ≤ t.ε) := by
    filter_upwards [hm, r.legal] with i hm l using l.maps hm
  obtain ⟨x, hx, tx⟩ := r.compact.exists_near (h.mono (·.1))
  refine ⟨x, hx, tx, r.trouble.payload x hx u hm tx, ?_, ?_⟩
  · refine norm_le_zero_iff.mp ((tx.map_nhds Dial.c_pin.continuousAt).norm.le r.small ?_)
    simpa only [Real.norm_eq_abs] using h.mono (·.2)
  · exact norm_le_zero_iff.mp
      ((tx.map_nhds Dial.c_det.continuousAt).norm.le r.small (hu.mono (·.2)))

/-- The weak hinge hypothesis holds on our trial family under only
the detuning width restriction. -/
theorem waves [HeaderFace] [MarkAPI] [DAGAPI] {n} (hn : n ∈ m.c.nodes) :
    BH.Waves (b.disk n) (b.lens n) t.ε (t.allow n) := by
  refine ⟨r.pos, r.small, ?_, ?_⟩
  · filter_upwards [r.legal] with i l
    rintro _ _ _ ⟨u, hu, rfl, rfl, rfl⟩
    refine ⟨r.base.safe ((Tape.family l).stable hu.1).clean, ?_⟩
    rw [b.detune r.base (r.raw _ (l.maps hu.1).1) hn, ←Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hu.2
  obtain ⟨H, hH, path⟩ := r.path n hn
  refine ⟨H, hH, .of_forall ?_⟩
  intro a₀ y a G yes ty ta
  unfold Tape.allow at yes
  obtain ⟨u, hu⟩ := ev_exists.mp yes
  obtain ⟨x, hx, tx, k, -⟩ := r.limits (hu.mono (·.1))
  have z : x.y = 0 := (tx.map_nhds Dial.c_y.continuousAt).eq_of_eq ty
    (hu.mono fun e => e.2.1.symm)
  have aeq := ta.eq_of_eq (tx.map_nhds (Dial.c_frequency n).continuousAt)
    (hu.mono (·.2.2.1))
  have hk := k.kick (Place.joint_mem.mpr hn) rfl
  rw [r.joint_v r.base z hn, Weak.raw, z] at hk
  rw [aeq]
  refine ⟨b.hot x, b.v (t.bad.σ u) (.joint n), ?_, ?_, ?_⟩
  · exact hu.mono fun e => congrArg (b.disk n).site e.2.1.symm
  · refine (hk.weaken (le_trans (Nat.le_add_right ..) r.base.J_le)).metric_congr ?_ ?_
    · exact hu.mono fun e => congrArg (b.disk n).g e.2.1.symm
    · exact hu.mono fun e => e.2.2.2.symm
  · have orig : (b.disk n).g (b.disk n).orig = d.s.i := b.original r.base n
    rw [orig]
    exact path x hx z

end Bank.Run

/-! ## Choosing the remaining settings

After placement we make further standard choices, including the band
ports, which echo of a hinge to use for launching each ray, and the final
size of the dial box.
-/

structure Stage (d : Desk m) extends Warp where
  b : Bank d
  K : Set (Dial m)
  δ : ℝ

namespace Stage

variable (s : Stage d)

def box : Set (Dial m) := Metric.closedBall 0 s.δ

abbrev thread := s.toWarp.wire m

structure Works [SiteCore] : Prop extends s.b.Ready s.K where
  pos : 0 < s.δ
  sub : s.box ⊆ s.K
  mounted : ∀ n ∈ m.c.nodes, (s.spring n).Mounted (s.b.disk n)
  warp : s.toWarp.Fits s.b.L
  quiet : ∀ x ∈ s.box, ∀ n ∈ m.c.nodes, Thread.Quiet (s.spring n) (refBG d x) n
  point : ∀ x ∈ s.box, ∀ w ∈ m.c.sockets, (s.thread w).Point (refBG d x) (x.offset w)

def test (f : Take d) : Rates m := fun n => (s.spring n).test f.g f.G

/-- Internal conditions on each trial. -/
structure Player [SiteCore] (f : Take d) : Prop where
  box : f.x ∈ s.box
  pos : 0 < f.ε
  stable : Stable d f.shell
  plays : ∀ n : m.c.nodes,
    (s.spring n).Plays d.j.P (d.j.d.rate n) d.j.d.gap f.ε (f.x.det n) f.g f.G

/-- Asymptotic conditions, at a limiting parameter `x`. -/
structure Scene [SiteCore] (f : Hy (Take d)) (x : Dial m) : Prop
    extends s.Works where
  near : Near (𝓝 x) f.x
  player : Ev (s.Player f)
  pin : x.pin = 0
  det : x.det = 0
  screen : Screen s.b f x
  sharp : x.y = 0 → Ev (s.test f = 0) → ∀ n ∈ m.c.nodes,
    (s.spring n).Sharp d.j.d.J d.j.P f.ε (x.frequency n) f.g f.G d.s.i

def domain (t : Tape m) : Set Param :=
  {u ∈ t.eligible | t.bad.σ u ∈ s.box}

structure Campaign [SiteCore] (t : Hy (Tape m)) : Prop extends s.Works where
  small : Near (𝓝[>] 0) t.ε
  legal : Ev (t.Legal d s.K)
  limits : ∀ u : Hy Param, Ev (u ∈ s.domain t) → ∃ x, s.Scene (t.read d u) x

end Stage

namespace Bank.Run

variable [SiteCore] [HeaderFace] {b : Bank d} {K} {t : Hy (Tape m)} (r : b.Run K t)
include r

omit [HeaderFace] in
lemma quiet {n} (hn : n ∈ m.c.nodes) {a : Spring} {U V}
    (h : a.Handles (b.disk n) t.ε (t.allow n) U V)
    {x} (hx : x ∈ K) (hu : x.refY ∈ U) :
    Thread.Quiet a (refBG d x) n := by
  have q := r.ref x hx
  have p := q.pinned r.base rfl
  obtain ⟨g, e⟩ := h.quiet _ hu (p n hn)
  exact ⟨q.sound, p, g, e⟩

lemma campaign {s : Stage d} (hb : s.b = b) (hk : s.K = K)
    {U : Node → Set m.Zone} {V : Node → Set ℝ}
    (handles : ∀ n ∈ m.c.nodes,
      (s.spring n).Handles (b.disk n) t.ε (t.allow n) (U n) (V n))
    (w : s.Works)
    (window : ∀ x ∈ s.box, ∀ n ∈ m.c.nodes, x.y ∈ U n ∧ x.frequency n ∈ V n) :
    s.Campaign t := by
  subst b K
  refine ⟨w, r.trouble.small, r.legal, ?_⟩
  intro u hu
  have he : Ev (u ∈ t.eligible) := hu.mono (·.1)
  have box : Ev (t.bad.σ u ∈ s.box) := hu.mono (·.2)
  have yes (n) : Ev (t.allow n (t.bad.σ u).y ((t.bad.σ u).frequency n) (t.bad.shell u).i) :=
    he.mono fun h => ⟨_, h, rfl, rfl, rfl⟩
  obtain ⟨x, _, near, g, p, e⟩ := r.limits he
  refine ⟨x, w, near, ?_, p, e, g, ?_⟩
  · have plays : Ev (∀ n : m.c.nodes, (s.spring n).Plays d.j.P (d.j.d.rate n)
        d.j.d.gap t.ε ((t.bad.σ u).det n) (t.read d u).g (t.bad.shell u).i) := by
      refine eventually_all.mpr fun n => ?_
      have hn := n.property
      filter_upwards [(handles n hn).plays, box, yes n] with i ps box yes
      have v := window _ box n hn
      have q := ps _ v.1 _ v.2 _ yes
      rw [s.b.detune r.base (w.raw _ (w.sub box)) hn] at q
      exact q
    filter_upwards [box, r.pos, r.legal, he, plays] with i box p l h ps
      using ⟨box, p, (Tape.family l).stable h.1, ps⟩
  · intro z test n hn
    have v := window x (near.closed Metric.isClosed_closedBall box) n hn
    rw [← s.b.original r.base n]
    exact (handles n hn).sharp _ v.2 _ _ _ (yes n)
      (show Near (𝓝 0) _ from z ▸ near.map_nhds Dial.c_y.continuousAt)
      (near.map_nhds (Dial.c_frequency n).continuousAt)
      (test.mono fun te => congrFun te ⟨n, hn⟩)

variable [HeaderStrong] [Band.API] [BridgeAPI]
  [MarkAPI] [CellAPI] [ReadingAPI] [EndAPI] [DAGAPI] [TailAPI]

theorem stage : ∃ s : Stage d, s.Campaign t := by
  choose! spring U u node using fun n hn =>
    Spring.handles rfl (r.seam n hn) (r.prepares n hn) (r.waves hn)
  choose! V v h using node
  have win : ∀ᶠ x in 𝓝 (0 : Dial m), ∀ n ∈ m.c.nodes,
      x.y ∈ U n ∧ x.frequency n ∈ V n ∧ x.refY ∈ U n :=
    (eventually_all_finset _).mpr fun n hn =>
      Eventually.and (Dial.c_y.continuousAt.tendsto (u n hn)) (Eventually.and
        ((Dial.c_frequency n).continuousAt.tendsto (by rw [Dial.frequency_zero]; exact v n hn))
        (Dial.c_refY.continuousAt.tendsto (u n hn)))
  have quiet : ∀ᶠ x in 𝓝 0, ∀ n ∈ m.c.nodes, Thread.Quiet (spring n) (refBG d x) n := by
    filter_upwards [r.nhds, win] with x hx win n hn using r.quiet hn (h n hn) hx (win n hn).2.2
  have q := quiet.self_of_nhds
  have y : Tendsto (@Dial.refY m) (𝓝 0) (𝓝[d.disk] 0) :=
    r.base.tendsto_disk Dial.c_refY.continuousAt
  have track := r.base.track (r.ref 0 (mem_of_mem_nhds r.nhds)) y
  have z : refBG d 0 = (origin d).u := r.base.bg_zero
  rw [z] at q
  have track : BG.Tracks Weak.tube (𝓝 0) (refBG d) (origin d).u := z ▸ track
  obtain ⟨echo, fit, e⟩ := Warp.fit r.fits (fun n hn => (h n hn).works) q track
    (fun n hn => quiet.mono fun _ he => he n hn)
    (z := fun w x => x.offset w)
    (fun w _ => (Dial.offset_zero w) ▸ (Dial.c_offset w).continuousAt.tendsto)
  have k : ∀ᶠ x in 𝓝 0, x ∈ K := r.nhds
  obtain ⟨δ, pos, sub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (k.and (win.and (quiet.and e)))
  let s : Stage d := ⟨⟨spring, echo⟩, b, K, δ⟩
  refine ⟨s, r.campaign rfl rfl h ?_ ?_⟩
  · exact ⟨r.toReady, pos, fun _ hx => (sub hx).1, fun n hn => (h n hn).toMounted, fit,
      fun _ hx => (sub hx).2.2.1, fun _ hx => (sub hx).2.2.2⟩
  · intro x hx n hn
    obtain ⟨a, c, -⟩ := (sub hx).2.1 n hn
    exact ⟨a, c⟩

end Bank.Run

/-!
## Continuation against a barrier

We use the staged fixed point method on spaces of possible perturbations.
As long as surgery presents a barrier, we can dodge any relatively closed
family of proposed successes, even after further stages of tests. This
lets us contradict the barrier if test zeros completely achieve success.
-/

open Metric

section

variable {X R Y Z : Type}
  [TopologicalSpace X] [TopologicalSpace R]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def RelClosed (S T : Set X) : Prop := ∃ C, IsClosed C ∧ T = S ∩ C

lemma RelClosed.trans {S T U : Set X} (h : RelClosed S T) (ht : RelClosed T U) :
    RelClosed S U := by
  obtain ⟨C, hc, rfl⟩ := h
  obtain ⟨D, hd, rfl⟩ := ht
  exact ⟨_, hc.inter hd, inter_assoc ..⟩

lemma RelClosed.pull {S : Set X} {T U : Set R} (h : RelClosed T U) {f : X → R}
    (cf : ContinuousOn f S) (mf : MapsTo f S T) : RelClosed S (S ∩ f ⁻¹' U) := by
  obtain ⟨C, hc, rfl⟩ := h
  obtain ⟨D, hd, he⟩ := continuousOn_iff_isClosed.mp cf C hc
  refine ⟨D, hd, ?_⟩
  rw [preimage_inter, ← inter_assoc, inter_eq_self_of_subset_left (show S ⊆ f ⁻¹' T from mf)]
  rwa [inter_comm S D, inter_comm S _]

omit [NormedSpace ℝ Y] in
lemma relClosed_zero {S : Set X} {g : X → Y} (cg : ContinuousOn g S) :
    RelClosed S {x ∈ S | g x = 0} :=
  RelClosed.pull (show RelClosed Set.univ ({0} : Set Y) from
    ⟨_, isClosed_singleton, (univ_inter _).symm⟩) cg (mapsTo_univ ..)

/-- Over any successful closed family one can find a forceful piece
avoiding that family. -/
def Barrier (goal : X → R → Prop) (S : Set X) (B : Set Y) (p : X → Y) : Prop :=
  ∀ W, RelClosed S W → ∀ q, ContinuousOn q W → (∀ x ∈ W, goal x (q x)) →
    ∃ (D : Type) (_ : PseudoMetricSpace D) (A : Set D) (f : D → X),
      ContinuousOn f A ∧ MapsTo f A (S \ W) ∧ Force A B (p ∘ f)

namespace Barrier

section

variable {goal : X → R → Prop} {S : Set X}
  {B : Set Y} {C : Set Z} {p : X → Y × Z} {g : X → Y}

lemma step (h : Barrier goal S (B ×ˢ C) p) (cg : ContinuousOn g S)
    {u : Y × Y → Y} (cu : Continuous u)
    (mu : ∀ x ∈ S, (p x).1 ∈ B → u ((p x).1, g x) ∈ B)
    (good : ∀ x ∈ S, (p x).1 = u ((p x).1, g x) → g x = 0) :
    Barrier goal {x ∈ S | g x = 0} C (fun x => (p x).2) := by
  intro W hw q cq hq
  obtain ⟨D, inst, A, f, cf, mf, hf⟩ :=
    h W ((relClosed_zero cg).trans hw) q cq hq
  have cc : ContinuousOn (g ∘ f) A := cg.comp cf fun _ hx => (mf hx).1
  refine ⟨D, inst, {a ∈ A | (g ∘ f) a = 0}, f,
    cf.mono fun _ hx => hx.1, fun a ha => ⟨⟨(mf ha.1).1, ha.2⟩, (mf ha.1).2⟩, ?_⟩
  exact hf.step_of (Force.compact_eq hf.compact cc continuousOn_const)
    (fun _ hx => hx.1) (cu.comp_continuousOn (hf.continuousOn.fst.prodMk cc))
    (fun _ hx => mu _ (mf hx).1 (hf.mapsTo hx).1)
    (fun _ hx he => ⟨hx, good _ (mf hx).1 he⟩)

lemma step_error (h : Barrier goal S (B ×ˢ C) p) (cg : ContinuousOn g S)
    (err : ∀ x ∈ S, (p x).1 - g x ∈ B) :
    Barrier goal {x ∈ S | g x = 0} C (fun x => (p x).2) :=
  h.step cg (continuous_fst.sub continuous_snd)
    (fun x hx _ => err x hx) (fun _ _ h => sub_eq_self.mp h.symm)

lemma finish {p : X → Y} (h : Barrier goal S B p) (cg : ContinuousOn g S)
    (err : ∀ x ∈ S, p x - g x ∈ B) {q : X → R} (cq : ContinuousOn q {x ∈ S | g x = 0})
    (hq : ∀ x ∈ S, g x = 0 → goal x (q x)) : False := by
  obtain ⟨_, _, _, _, cf, mf, hf⟩ :=
    h _ (relClosed_zero cg) q cq (fun x hx => hq x hx.1 hx.2)
  obtain ⟨a, ha, he⟩ :=
    hf.hit (hf.continuousOn.sub (cg.comp cf fun _ hx => (mf hx).1))
      (fun _ hx => err _ (mf hx).1)
  exact (mf ha).2 ⟨(mf ha).1, sub_eq_self.mp he.symm⟩

variable {α : Type} [Fintype α] {π : X → (α → ℝ) × Z} {t : X → (α → ℝ)}

lemma step_signs {r : ℝ} (hr : 0 ≤ r) (h : Barrier goal S (closedBall 0 r ×ˢ C) π)
    (ct : ContinuousOn t S)
    (hs : ∀ x ∈ S, ∀ i : α, ((π x).1 i = -r → t x i ≤ 0) ∧
      ((π x).1 i = r → 0 ≤ t x i)) :
    Barrier goal {x ∈ S | t x = 0} C (fun x => (π x).2) := by
  have hr' : -r ≤ r := neg_nonpos.mpr hr |>.trans hr
  refine h.step ct (u := fun z i => Force.nudge (-r) r (z.1 i) (-(z.2 i))) ?_ ?_ ?_
  · unfold Force.nudge; fun_prop
  · intro _ _ _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    exact Force.nudge_mem hr' _ _
  · intro x hx he
    funext i
    exact neg_eq_zero.mp (Force.nudge_zero
      (fun h => neg_nonneg.mpr ((hs x hx i).1 h))
      (fun h => neg_nonpos.mpr ((hs x hx i).2 h))
      hr' (congrFun he i))

end

end Barrier
end

namespace Stage

/-- General trial input, at fixed wavelength. -/
structure Motion [SiteCore] (s : Stage d) (l : Filter ι) (f : ι → Take d) (a : Take d) : Prop
    extends s.Works where
  player : s.Player a
  players : ∀ᶠ i in l, s.Player (f i)
  wavelength : ∀ᶠ i in l, (f i).ε = a.ε
  param : Tendsto (fun i => (f i).x) l (𝓝 a.x)
  morph : Morph d l (fun i => (f i).shell) a.shell

variable [SiteCore] {s : Stage d}

section start
variable {t : Tape m}

def goal (d : Desk m) (t : Tape m) (u : Param) :=
  d.won (t.bad.σ u) (t.bad.shell u)

lemma Works.start (h : s.Works) (ht : t.ε ∈ Ioc 0 s.δ) (leg : t.Legal d s.K) :
    Barrier (goal d t) (s.domain t) (closedBall 0 t.ε ×ˢ closedBall 0 s.δ)
      (fun u => (t.bad.σ u).2) := by
  let B : Set (Box m) := closedBall 0 t.ε ×ˢ closedBall 0 s.δ
  have ne : B.Nonempty :=
    ⟨(0, 0), mem_closedBall_self ht.1.le, mem_closedBall_self h.pos.le⟩
  let e (x : ℝ × Box m) : Dial m := (t.ε * x.1, x.2)
  have ce : ContinuousOn e (Bad.box B) :=
    ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
  have encode {x} (hx : x ∈ Bad.box B) :
      e x ∈ s.box ∧ ‖(e x).det‖ ≤ t.ε ∧ |(e x).pin| ≤ t.ε := by
    have det := mem_closedBall_zero_iff.mp hx.2.1
    have pin : |t.ε * x.1| ≤ t.ε := by
      rw [abs_mul, abs_of_pos ht.1]
      exact mul_le_of_le_one_right ht.1.le (abs_le.mpr hx.1)
    refine ⟨mem_closedBall_zero_iff.mpr ?_, det, pin⟩
    rw [Prod.norm_def, Real.norm_eq_abs, Prod.norm_def]
    exact max_le (pin.trans ht.2)
      (max_le (det.trans ht.2) (mem_closedBall_zero_iff.mp hx.2.2))
  let T := t.bad.total (Bad.box B) e
  have md : MapsTo Prod.snd T (s.domain t) := by
    intro z hz
    have v := encode hz.1
    rw [← hz.2.2] at v
    exact ⟨⟨hz.2.1, v.2.1⟩, v.1⟩
  intro W hw q cq claim
  obtain ⟨A, ha, hf, f, cf, mf, pf⟩ :=
    leg.stop B ne ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
      ((convex_closedBall ..).prod (convex_closedBall ..)) e ce
      (fun _ hx => ⟨h.sub (encode hx).1, (encode hx).2.2⟩)
      (fun _ _ => mul_div_cancel_left₀ _ ht.1.ne')
      _ (hw.pull continuous_snd.continuousOn md)
      (q ∘ Prod.snd) (cq.comp continuous_snd.continuousOn (fun _ hx => hx.2))
      (fun _ hx => claim _ hx.2)
  have mt {x} (hx : x ∈ A) : (x, f x) ∈ T :=
    ⟨ha hx, mf hx, (pf x hx).1⟩
  have eq : EqOn (fun x => (t.bad.σ (f x)).2) Prod.snd A :=
    fun x hx => show _ = (e x).2 from congrArg Prod.snd (mt hx).2.2
  exact ⟨_, inferInstance, A, f, cf,
    fun x hx => ⟨md (mt hx), fun hw => (pf x hx).2 ⟨mt hx, hw⟩⟩,
    hf.push hf.compact (hf.continuousOn.congr eq) (hf.mapsTo.congr eq.symm)
      continuousOn_id (fun _ hx => hx) (fun _ hx => eq hx)⟩

end start

section
variable {Z : Type} [TopologicalSpace Z] {A : Take d → Prop} {g : Take d → Z}

def Moves (s : Stage d) (A : Take d → Prop) (g : Take d → Z) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {f a}, s.Motion l f a → A a → (∀ᶠ i in l, A (f i)) →
    Tendsto (fun i => g (f i)) l (𝓝 (g a))

lemma Moves.on [HeaderFace] [HeaderStrong] (h : s.Moves A g) (w : s.Works)
    {t : Tape m} (leg : t.Legal d s.K)
    {S : Set Param} (sub : S ⊆ s.domain t)
    (inS : ∀ u ∈ S, s.Player (t.read d u) ∧ A (t.read d u)) :
    ContinuousOn (g ∘ t.read d) S := by
  intro u hu
  have su : S ⊆ t.bad.T := fun _ hx => (sub hx).1.1
  refine h ?_ (inS u hu).2 (eventually_mem_nhdsWithin.mono fun x hx => (inS x hx).2)
  exact ⟨w, (inS u hu).1, eventually_mem_nhdsWithin.mono (fun x hx => (inS x hx).1),
    .of_forall fun _ => rfl,
    ((leg.cont.mono su) u hu).tendsto,
    ((Tape.family leg).morph (su hu)).reindex
      (tendsto_id.mono_right (nhdsWithin_mono _ su))⟩

end

lemma Player.raw {a : Take d} (h : s.Player a) (w : s.Works) : Warm d a.x.y :=
  w.raw _ (w.sub h.box)

lemma Player.ref {a : Take d} (h : s.Player a) (w : s.Works) : Warm d a.x.refY :=
  w.ref _ (w.sub h.box)

variable [HeaderFace] [HeaderStrong]

lemma Motion.morph_raw {f a} (h : s.Motion l f a) :
    Morph d l (fun i => (f i).raw) a.raw :=
  h.base.morph (h.player.raw h.toWorks).disk
    (tendsto_nhdsWithin_iff.mpr ⟨Dial.c_y.continuousAt.tendsto.comp h.param,
      h.players.mono fun _ hi => (hi.raw h.toWorks).disk⟩)

lemma Motion.bg {f a} (h : s.Motion l f a) :
    BG.Tracks Weak.tube l (fun i => (f i).ref) a.ref :=
  h.base.track (h.player.ref h.toWorks)
    (tendsto_nhdsWithin_iff.mpr ⟨Dial.c_refY.continuousAt.tendsto.comp h.param,
      h.players.mono fun _ hi => (hi.ref h.toWorks).disk⟩)

lemma test_moves : s.Moves (fun _ => True) s.test := by
  intro _ _ f a h _ _
  exact tendsto_pi_nhds.mpr fun n =>
    (h.mounted n n.property).test (h.player.plays n).guarded
      (h.players.mono fun _ hi => (hi.plays n).guarded)
      (h.morph_raw.smooth.lite order_two) (h.morph.smooth.lite order_two)

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Line (s : Stage d) (t : Hy (Tape m)) (S : Hy (Set Param))
    (p : Dial m → Y) (G : Hy (Take d) → Dial m → Prop) : Prop where
  campaign : s.Campaign t
  cont : Continuous p
  sub : Ev (S ⊆ s.domain t)
  barrier : Ev (Barrier (goal d t) S (closedBall 0 s.δ) (p ∘ t.bad.σ))
  tag : ∀ u : Hy Param, Ev (u ∈ S) → ∃ x, s.Scene (t.read d u) x ∧ G (t.read d u) x

/-- A testing stage. Within the trial family we have a subfamily
still carrying a barrier on remaining coordinates `p`. Any trial
(modulo the ultrafilter) in this family with standard part `x` on
the dials has tag `G`. -/
def Reach (s : Stage d) (p : Dial m → Y) (G : Hy (Take d) → Dial m → Prop) : Prop :=
  ∃ t S, s.Line @t @S p G

lemma Campaign.opening {t : Hy (Tape m)} (h : s.Campaign t) :
    s.Reach (fun x => x.2.2) (fun f _ => Ev (s.test f = 0)) := by
  refine ⟨t, {u ∈ s.domain t | s.test (t.read d u) = 0},
    h, continuous_snd.snd, Ev.of_forall (by exact fun hu => hu.1), ?_, ?_⟩
  · have e : Ev (∀ u ∈ s.domain t, s.Player (t.read d u)) :=
      ev_forall.mpr fun u => ev_imp.mpr fun hu => (h.limits u hu).choose_spec.player
    have ht : Ev (t.ε ∈ Ioc 0 s.δ) := h.small.mem (Ioc_mem_nhdsGT h.pos)
    filter_upwards [h.legal, ht, e] with i l ht e
    have ct := test_moves.on h.toWorks l (Subset.refl _) (fun u hu => ⟨e u hu, trivial⟩)
    refine (h.toWorks.start ht l).step_signs ht.1.le ct ?_
    intro u hu n
    have g := (e u hu).plays n
    exact ⟨fun d => (g.neg d).le, fun d => (g.pos d).le⟩
  · intro u hu
    obtain ⟨x, g⟩ := h.limits u (hu.mono (·.1))
    exact ⟨x, g, hu.mono (·.2)⟩

variable {t : Hy (Tape m)} {S : Hy (Set Param)} {G : Hy (Take d) → Dial m → Prop}

lemma Line.continuous {R : Type} [TopologicalSpace R] {g : Take d → R} {A}
    {p : Dial m → Y} (h : s.Line t S p G) (cg : s.Moves A g)
    (ha : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Ev (A f)) :
    Ev (ContinuousOn (g ∘ t.read d) S) := by
  have e : Ev (∀ u ∈ S, s.Player (t.read d u) ∧ A (t.read d u)) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    obtain ⟨x, scene, hg⟩ := h.tag u hu
    exact scene.player.and (ha scene hg)
  filter_upwards [e, h.campaign.legal, h.sub] with i e l sub
    using cg.on h.campaign.toWorks l sub e

omit [HeaderFace] [HeaderStrong] [NormedSpace ℝ Z] in
lemma Line.error {g : Take d → Z} {q : Dial m → Z} {p : Dial m → Y}
    (h : s.Line t S p G) (cq : Continuous q)
    (near : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Near (𝓝 (q x)) (g f)) :
    Ev (∀ u ∈ S, q (t.bad.σ u) - g (t.read d u) ∈ closedBall 0 s.δ) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  obtain ⟨x, scene, hg⟩ := h.tag u hu
  have a := (scene.near.map_nhds cq.continuousAt).sub (near scene hg)
  rw [sub_self] at a
  exact a.mem (closedBall_mem_nhds _ scene.pos)

theorem Reach.step {p : Dial m → Y × Z} {A} {g : Take d → Y}
    (r : s.Reach p G) (cg : s.Moves A g)
    (ha : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Ev (A f))
    (near : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Near (𝓝 (p x).1) (g f))
    {H : Hy (Take d) → Dial m → Prop}
    (advance : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Ev (g f = 0) → (p x).1 = 0 → H f x) :
    s.Reach (fun x => (p x).2) H := by
  obtain ⟨t, S, h⟩ := r
  refine ⟨t, {u ∈ S | g (t.read d u) = 0}, h.campaign, h.cont.snd, ?_, ?_, ?_⟩
  · filter_upwards [h.sub] with i sub u hu using sub hu.1
  · filter_upwards [h.barrier, h.continuous cg ha, h.error h.cont.fst near] with i b c e
    have bp : Barrier (goal d t) S (closedBall 0 s.δ ×ˢ closedBall 0 s.δ) (p ∘ t.bad.σ) := by
      rw [closedBall_prod_same]; exact b
    exact bp.step_error c e
  · intro u hu
    obtain ⟨x, scene, hg⟩ := h.tag u (hu.mono (·.1))
    exact ⟨x, scene, advance scene hg (hu.mono (·.2))
      ((near scene hg).eq_of_const (hu.mono (·.2)))⟩

theorem Reach.endgame {p : Dial m → Y} {A} {g : Take d → Y} {q : Take d → Program}
    (r : s.Reach p G) (cg : s.Moves A g) (cq : s.Moves A q)
    (ha : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Ev (A f))
    (near : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Near (𝓝 (p x)) (g f))
    (wins : ∀ {f : Hy (Take d)} {x}, s.Scene f x → G f x → Ev (g f = 0) → p x = 0 →
      Ev (d.won f.x f.shell (q f))) : False := by
  obtain ⟨t, S, h⟩ := r
  have w : Ev (∀ u ∈ S, g (t.read d u) = 0 → goal d t u (q (t.read d u))) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_imp.mpr fun hz => ?_
    obtain ⟨x, scene, hg⟩ := h.tag u hu
    exact wins scene hg hz ((near scene hg).eq_of_const hz)
  have no : Ev False := by
    filter_upwards [w, h.barrier, h.continuous cg ha, h.continuous cq ha, h.error h.cont near]
      with i w b cg cq e
    exact b.finish cg e (cq.mono fun _ hu => hu.1) w
  exact no.exists.choose_spec

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Weak

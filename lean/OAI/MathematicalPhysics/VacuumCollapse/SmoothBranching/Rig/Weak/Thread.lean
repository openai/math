module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Snap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH.RigNHingeWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High.RigNHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Inserting the wings

In weak design we thread an actual ray from near the bridge out to the
desired endpoint.

To select, use a *reference background* on which the low tests are
programmed. Displace the endpoint a little. Follow this pointer to a
far echo, then the virtual seam, and take its position there. We arrange
this last is in a band cone, and recover the pointer as launched by
the band construction. Now we can use this position to launch on the
actual metric.

We get a phase value label with good continuity, in particular before
solving the endpoint constraints or knowing prompt readability at the
endpoint (regular projection). The label combines a reference phase
with the change in the band potential.

For the high boost result, we use far band boost and insert two pulse
kicks on the way out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb hiding Phase
open Bichar Code Ultra Filter Set
open scoped Topology

variable {ι : Type} {l : Filter ι}

lemma lite_through {g : ι → Met} {g₀ : Met} (h : Lite l g g₀ tube)
    {s₀ t₀ : ℝ} {e₀ : Phase} (hm : Through g₀ tube s₀ e₀ t₀)
    {s t : ι → ℝ} {e : ι → Phase}
    (hs : Tendsto s l (𝓝 s₀)) (he : Tendsto e l (𝓝 e₀)) (ht : Tendsto t l (𝓝 t₀)) :
    ∀ᶠ i in l, Through (g i) tube (s i) (e i) (t i) :=
  (tendsto_id.prodMk (hs.prodMk_nhds (he.prodMk_nhds ht))).eventually
    (h.eventually_through hm)

/-- The hinge and band machinery for one bridge. -/
structure Spring where
  v : Vertex
  K : ℝ
  δ : ℝ
  kit : BH.Kit
  port : Band.Port

instance : Inhabited Spring := ⟨⟨default,0,0,⟨0,default,default,0⟩,default⟩⟩

namespace Spring

variable (b : Spring)

def τ : ℝ := b.v.x 0
def seam (P : ℝ) : VSeam := ⟨b.v.cut, b.τ, P, tube⟩
def roll (g G : Met) : Band.Roll := { b.kit.roll g G with g := g, G := G }
def bridge (g G : Met) := (b.roll g G).e

structure Guard (P : ℝ) (g G : Met) : Prop where
  guard : b.kit.guard g G
  band : Band.OK b.K b.δ b.kit.ρ (b.seam P) (b.roll g G)

structure Tracks (P : ℝ) (l : Filter ι) (g G : ι → Met) (g₀ G₀ : Met) : Prop where
  base : b.Guard P g₀ G₀
  ev : ∀ᶠ i in l, b.Guard P (g i) (G i)
  bridge : Tendsto (fun i => b.bridge (g i) (G i)) l (𝓝 (b.bridge g₀ G₀))
  band : Band.Tends l b.kit.ρ (b.seam P) (fun i => b.roll (g i) (G i)) (b.roll g₀ G₀)

structure Works (P : ℝ) : Prop where
  band : Band.Works b.port (b.seam P) b.K b.δ b.kit.ρ
  tracks {ι : Type} {l : Filter ι} {g G : ι → Met} {g₀ G₀}
    (guard : b.Guard P g₀ G₀) (ev : ∀ᶠ i in l, b.Guard P (g i) (G i))
    (bg : Lite l g g₀ tube) (lite : Lite l G G₀ tube) :
    b.Tracks P l g G g₀ G₀

def cone (g G : Met) := b.port.cone (b.roll g G)

def aim (g G : Met) := b.port.aim (b.seam 0) (b.roll g G)

def entry (g G : Met) (σ : ℝ) (s : End) (y : V 3) : Phase :=
  rescale σ (b.aim g G s y)

def pp (g G : Met) := b.port.pp (b.roll g G)

def offset (P : ℝ) (g G : Met) (s : End) (c : Cell) : ℝ :=
  Classical.epsilon (Band.Realizes b.port (b.seam P) (b.roll g G) s c)

namespace Guard

variable {P : ℝ} {g G : Met} {b : Spring} (h : b.Guard P g G)
include h

lemma about : ∃ c : Cell, c.About P G (b.bridge g G) :=
  let ⟨_,hp,hc⟩ := h.band.pin; ⟨_,hp,hc⟩

lemma periodic : Function.Periodic G (tx P 0) :=
  h.about.choose_spec.per

variable (w : b.Works P) {s : End} {y : V 3} {c : Cell}
include w

lemma sound (s) : Band.Sound b.port (b.seam P) (b.roll g G) s :=
  w.band.sound h.band s

lemma realizes (hc : c.About P G (b.bridge g G)) (s : End) :
    Band.Realizes b.port (b.seam P) (b.roll g G) s c (b.offset P g G s c) :=
  Classical.epsilon_spec ((h.sound w s).realizes ⟨hc.toPinned,hc.center⟩)

variable [CellAPI] (hy : y ∈ b.cone g G s) {m : ℤ}
include hy

lemma label {t : ℝ} {e : Phase} (hl : Lives G t e (m * P))
    (he : pRay G t e (m * P) = normed (b.aim g G s y))
    {a : Address} (r : Rep P G s (b.bridge g G) t e c a) :
    (a.atTime (m * P)).loaded c P G s 0 = b.aim g G s y ∧
      a.value c P s 0 = b.pp g G s y + b.offset P g G s c + m * P := by
  have hm := r.move hl
  have hu := hm.echo (-m)
  rw [Int.cast_neg, neg_mul, add_neg_cancel] at hu
  obtain ⟨h₁,h₂⟩ := (h.realizes w r.about s).agrees hy hu.valid hu.time (hu.dir.trans he)
  refine ⟨(hm.echo_loaded _).symm.trans h₁, ?_⟩
  have hx := (Rep.echo_value _).symm.trans h₂
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hx
  exact sub_eq_iff_eq_add.mp hx

variable {σ : ℝ} (hp : 0 < σ)
include hp

lemma exists_rep (m : ℤ) :
    ∃ c a, Rep P G s (b.bridge g G) (m * P) (b.entry g G σ s y) c a := by
  obtain ⟨c,hc⟩ := h.about
  obtain ⟨a,ha,h0,hd⟩ := (h.realizes w hc s).exists_address hy
  have r : Rep P G s (b.bridge g G) 0 (b.entry g G σ s y) c a :=
    ⟨hc,ha,h0,hd.trans (normed_rescale hp _).symm⟩
  exact ⟨_,_,zero_add ((m : ℝ) * P) ▸ r.echo m⟩

lemma after {t} (hl : Lives G (m * P) (b.entry g G σ s y) t) {a : Address}
    (r : Rep P G s (b.bridge g G) t (ray G (m * P) (b.entry g G σ s y) t) c a) :
    rescale σ (a.loaded c P G s 0) = ray G (m * P) (b.entry g G σ s y) t ∧
    a.value c P s 0 = b.pp g G s y + b.offset P g G s c + m * P := by
  obtain ⟨ha,hv⟩ := h.label w hy hl.rev
    (by rw [pRay, hl.back]; exact normed_rescale hp _) r
  refine ⟨(r.move_eq hl.rev hp).mp ?_,hv⟩
  rw [ha,hl.back]; rfl

end Guard
end Spring

structure Thread where
  b : Spring
  x : Socket
  m : ℤ

namespace Thread

variable {k : MarkKit} {j : Job} (d : Thread) (u : BG k j)

def node (j : Job) := d.x.bridge j.c

abbrev side := d.x.side

/-- Far seam, where we launch. -/
def time (j : Job) := (d.m:ℝ) * j.P

/-- Position on the corresponding virtual seam. -/
def tap (z : V 3) := ray u.g (u.time d.x) (u.state d.x z) (d.time j)

def q (z : V 3) := (ray u.g 0 (d.tap u z) d.b.τ).1

structure Point (z : V 3) : Prop where
  works : d.b.Works j.P
  mem : d.x ∈ j.c.sockets
  sound : u.Sound tube
  pin : u.Pinned
  opens : u.Opens d.x z
  guard : d.b.Guard j.P u.g u.g
  bridge : d.b.bridge u.g u.g = u.bridge (d.node j)
  far : signed d.side (u.time d.x) < signed d.side (d.time j)
  flight : Through u.g tube (u.time d.x) (u.state d.x z) (d.time j)
  fwd : Through u.g tube 0 (d.tap u z) d.b.τ
  cone : d.q u z ∈ d.b.cone u.g u.g d.side
  capture : normed (d.tap u z) = normed (d.b.aim u.g u.g d.side (d.q u z))

namespace Point

variable {d u} {z : V 3} (h : d.Point u z)
include h

lemma node : d.node j ∈ j.c.nodes := h.sound.job.valid.socket_bridge h.mem

lemma speed : 0 < u.speed (d.node j) := h.sound.speed h.node

variable [CellAPI]

lemma recovery :
    d.b.entry u.g u.g (u.speed (d.node j)) d.side (d.q u z) = d.tap u z ∧
    u.anchor d.x z = u.speed (d.node j) * (d.b.pp u.g u.g d.side (d.q u z) +
      d.b.offset j.P u.g u.g d.side (u.cell (d.node j)) + d.m * j.P +
      j.P * u.z (.offset (d.node j) d.side)) := by
  have r := h.sound.rep h.mem h.opens h.pin
  obtain ⟨ha,hv⟩ := h.guard.label h.works h.cone h.flight.lives h.capture (h.bridge.symm ▸ r)
  rw [h.sound.anchor h.mem h.opens]
  refine ⟨?_, ?_⟩
  · rw [Spring.entry, ← ha]
    exact (r.move_eq h.flight.lives h.speed).mpr h.opens.load
  · exact congrArg (fun y => u.speed (d.node j) * (y + j.P * u.z (.offset _ _))) hv

end Point

/-! ### Choosing the seam -/

private lemma stays {P : ℝ} {g : ι → Met} {s : End} {t : ι → ℝ}
    {e b : ι → Phase} {b₀ : Phase} (h : Bundle P s l g t e b₀)
    (per : ∀ᶠ i in l, Function.Periodic (g i) (tx P 0))
    (bc : Tendsto b l (𝓝 b₀)) {σ : ℝ} (hp : 0 < σ) :
    ∀ᶠ (m : ℤ) in s.towards, ∀ᶠ i in l, ∀ a, s.later 0 a →
      let v := ray (g i) (t i) (e i) (m * P)
      Lives (g i) 0 v (a * P) ∧ dist (pRay (g i) 0 v (a * P)) (b i) < σ := by
  obtain ⟨r,hr⟩ := h _ (Metric.ball_mem_nhds b₀ (half_pos hp))
  filter_upwards [s.tendsto_signed.eventually (eventually_ge_atTop r)] with m hm
  filter_upwards [hr, per, (Metric.tendsto_nhds.mp bc _ (half_pos hp))] with i hi per hb a ha
  have am : r ≤ signed s ↑(a + m) := by
    cases s <;> simp only [End.later,signed,Int.cast_add,Int.cast_zero] at ha hm ⊢ <;> linarith
  have lm := (hi m hm).1
  obtain ⟨la,da⟩ := hi (a+m) am
  rw [Int.cast_add,add_mul] at la da
  dsimp only
  nth_rw 1 [← echo_shift per m]
  rw [lives_shift,zero_add]
  refine ⟨lm.changeStart la, ?_⟩
  nth_rw 1 [← echo_shift per m]
  rw [pRay_shift,zero_add,pRay,lm.comp la]
  exact (dist_triangle_right _ _ b₀).trans_lt ((add_lt_add (Metric.mem_ball.mp da) hb).trans_le (by simp))

variable {d u}

lemma bg_clean (h : u.Sound tube) : Clean j.P j.loss u.g := by
  have hm := h.metric
  rw [tube_open.interior_eq] at hm
  exact ⟨h.accepts.periodic, fun z hz => (hm z hz).1, fun z hz => (hm z hz).2⟩

lemma bg_lite {F} (h : BG.Tracks tube l F u) (he : ∀ᶠ i in l, (F i).Sound tube) :
    Lite l (fun i => (F i).g) u.g tube :=
  Smooth.lite ⟨bg_clean h.base, he.mono fun _ hi => bg_clean hi,
    fun _ hz => h.metric.tends _ (tube_open.interior_eq.symm ▸ hz)⟩
    (by have := j.loss_bound; omega)

structure Quiet (b : Spring) (u : BG k j) (n : Node) : Prop where
  sound : u.Sound tube
  pin : u.Pinned
  guard : b.Guard j.P u.g u.g
  bridge : b.bridge u.g u.g = u.bridge n

theorem seam [MarkAPI] [ReadingAPI] [EndAPI] [CellAPI] [TailAPI]
    {b : Spring} (w : b.Works j.P)
    {x : Socket} (hx : x ∈ j.c.sockets)
    (hu : Quiet b u (x.bridge j.c))
    (hc : Covered x.side u.g (u.time x) (u.state x 0))
    {F} (bg : BG.Tracks tube l F u)
    (ev : ∀ᶠ i in l, Quiet b (F i) (x.bridge j.c))
    {z} (hz : Tendsto z l (𝓝 (0 : V 3))) :
    ∀ᶠ m in x.side.towards, ∀ᶠ i in l, Point ⟨b,x,m⟩ (F i) (z i) := by
  have lite := bg_lite bg (ev.mono fun _ h => h.sound)
  have tr := w.tracks hu.guard (ev.mono fun _ h => h.guard) lite lite
  have eok := tr.ev.mono fun _ h => h.band
  obtain ⟨σ, hp, -, ecap⟩ := w.band.capture hu.guard.band eok tr.band
  have ho := bg.opens_zero hx
  have eo := bg.opens hx hz
  have st := stays (bg.bundle hx ho hz hu.pin ((ev.mono fun _ h => h.pin).and eo))
    bg.metric.eventuallyPeriodic (hu.bridge ▸ tr.bridge) hp
  have rp := hu.sound.rep hx ho hu.pin
  have pl : Peeled u.g x.side (b.bridge u.g u.g) (u.time x) (u.state x 0) := hu.bridge.symm ▸ rp.peel
  filter_upwards [st, (hu.guard.sound w _).late pl, beyond rp.about.valid.pos x.side (u.time x)]
    with m stay late far
  let d : Thread := ⟨b,x,m⟩
  have fl := hc far.le
  have fwd : Through u.g tube 0 (d.tap u 0) b.τ := through_normed.mp late.1
  have cn : d.q u 0 ∈ b.cone u.g u.g x.side := by
    rw [q, ← pRay_fst, ← pRay_normed, pRay_fst]
    exact late.2
  have walked := lite.tendsto_ray fl (bg.time hx) (bg.state hx ho hz) tendsto_const_nhds
  have pos : Tendsto (fun i => d.q (F i) (z i)) l (𝓝 (d.q u 0)) :=
    (lite.tendsto_ray fwd tendsto_const_nhds walked tendsto_const_nhds).fst_nhds
  have con := w.band.converges hu.guard.band eok tr.band cn pos
  filter_upwards [ev, eo, con.cone, ecap, stay,
    ((continuous_signed _).continuousAt.tendsto.comp (bg.time hx)).eventually
      (eventually_lt_nhds far),
    lite_through lite fl (bg.time hx) (bg.state hx ho hz) tendsto_const_nhds]
    with i hi op co cap st fr fl
  obtain ⟨fw, he⟩ := cap x.side (d.tap (F i) (z i)) st
  exact ⟨w,hx,hi.sound,hi.pin,op,hi.guard,hi.bridge,fr,fl,fw,co,(he co).symm⟩

/-! ## Launch -/

structure Shot (k : MarkKit) (j : Job) where
  /-- Reference background -/
  u : BG k j
  z : V 3
  /-- Raw background (may include detuning) -/
  g : Met
  G : Met

def reference (u : BG k j) (z : V 3) : Shot k j := ⟨u,z,u.g,u.g⟩

variable (d) (r : Shot k j)

def qref := d.q r.u r.z

def stamp := r.u.time d.x

def speed := r.u.speed (d.node j)

def bridge := d.b.bridge r.g r.G

def entry := d.b.entry r.g r.G (d.speed r) d.side

def start := d.entry r (d.qref r)

def emerge (y : V 3) : Phase := ray r.G (d.time j) (d.entry r y) (d.stamp r)

/-- Output state of flight. -/
def state := d.emerge r (d.qref r)

def anchor := r.u.anchor d.x r.z + d.speed r *
  (d.b.pp r.g r.G d.side (d.qref r) - d.b.pp r.u.g r.u.g d.side (d.qref r))

structure Ready : Prop where
  point : d.Point r.u r.z
  guard : d.b.Guard j.P r.g r.G
  cone : d.qref r ∈ d.b.cone r.g r.G d.side
  flight : Through r.G tube (d.time j) (d.start r) (d.stamp r)

variable {d r} {z : V 3}

namespace Point
variable [CellAPI] (h : d.Point u z)
include h

lemma start_ref : d.start (reference u z) = d.tap u z := h.recovery.1

lemma flight_ref : Through u.g tube (d.time j) (d.start (reference u z)) (u.time d.x) :=
  h.start_ref.symm ▸ h.flight.rev

lemma ready : d.Ready (reference u z) := ⟨h,h.guard,h.cone,h.flight_ref⟩

lemma state_ref : d.state (reference u z) = u.state d.x z := by
  change ray u.g _ (d.start _) _ = _
  rw [h.start_ref]
  exact h.flight.lives.back

end Point

lemma anchor_ref (d) (u : BG k j) (z) : Thread.anchor d (reference u z) = u.anchor d.x z := by
  simp only [anchor, reference, sub_self, mul_zero, add_zero]

lemma tube_shift (t : ℝ) (z) : z ∈ tube ↔ z + tx t 0 ∈ tube := by simp [tube,sp_add]

namespace Ready
variable (h : d.Ready r)
include h

lemma sound : Band.Sound d.b.port (d.b.seam j.P) (d.b.roll r.g r.G) d.side :=
  h.guard.sound h.point.works _

lemma speed : 0 < d.speed r := h.point.speed

lemma covered : Covered d.side r.G (d.stamp r) (d.state r) := by
  intro t ht
  rcases le_total (signed d.side t) (signed d.side (d.time j)) with ha|ha
  · refine h.flight.rev.sub ?_
    generalize d.side = s at ha ht
    cases s with
    | stable => exact Icc_subset_uIcc ⟨ht, ha⟩
    | unstable =>
      rw [signed,signed,neg_le_neg_iff] at ha ht
      rw [uIcc_comm]
      exact Icc_subset_uIcc ⟨ha,ht⟩
  refine h.flight.changeStart ?_
  have hs : 0 ≤ signed d.side (t - d.time j) := by
    generalize d.side = s at ha ⊢
    cases s <;> simp [signed] at ha ⊢ <;> linarith
  have sh : Through (shift (d.time j) r.G) tube 0 (d.start r) (t - d.time j) := by
    rw [show shift (d.time j) _ = _ from echo_shift h.guard.periodic d.m]
    exact (through_rescale h.speed).mpr (h.sound.tail h.cone _ hs)
  rwa [through_shift _ (tube_shift _),zero_add,sub_add_cancel] at sh

variable [CellAPI]

lemma rep : ∃ c a, Rep j.P r.G d.side (d.bridge r) (d.stamp r) (d.state r) c a :=
  let ⟨_,_,h0⟩ := h.guard.exists_rep h.point.works h.cone h.speed d.m
  ⟨_,_,h0.move h.flight.lives⟩

lemma loaded : Loaded j.P r.G d.side (d.bridge r) (d.stamp r) (d.state r) (d.speed r) :=
  fun _ _ hr => (h.guard.after h.point.works h.cone h.speed h.flight.lives hr).1

lemma label {c a} (hr : Rep j.P r.G d.side (d.bridge r) (d.stamp r) (d.state r) c a) :
    d.anchor r = d.speed r * (a.value c j.P d.side 0 + (
      d.b.offset j.P r.u.g r.u.g d.side (r.u.cell (d.node j)) -
      d.b.offset j.P r.g r.G d.side c + j.P * r.u.z (.offset (d.node j) d.side))) := by
  rw [(h.guard.after h.point.works h.cone h.speed h.flight.lives hr).2,
    anchor,h.point.recovery.2,Thread.speed,qref]
  ring

end Ready

/-! ## Continuity (also across placements) -/

structure Tracks (d : Thread) (l : Filter ι) (f : ι → Shot k j) (r : Shot k j) : Prop where
  base : d.Ready r
  point : ∀ᶠ i in l, d.Point (f i).u (f i).z
  refbg : BG.Tracks tube l (fun i => (f i).u) r.u
  z : Tendsto (fun i => (f i).z) l (𝓝 r.z)
  guard : ∀ᶠ i in l, d.b.Guard j.P (f i).g (f i).G
  bg : Lite l (fun i => (f i).g) r.g tube
  lite : Lite l (fun i => (f i).G) r.G tube

namespace Tracks
variable {f : ι → Shot k j} (h : d.Tracks l f r)
include h

lemma roll :
    d.b.Tracks j.P l (fun i => (f i).g) (fun i => (f i).G) r.g r.G :=
  h.base.point.works.tracks h.base.guard h.guard h.bg h.lite

lemma ref_lite : Lite l (fun i => (f i).u.g) r.u.g tube :=
  bg_lite h.refbg (h.point.mono fun _ hi => hi.sound)

lemma speed : Tendsto (fun i => d.speed (f i)) l (𝓝 (d.speed r)) :=
  h.refbg.z _ (j.mem_keys.mpr (.inl h.base.point.node))

variable [CellAPI] [MarkAPI] [ReadingAPI]

omit [CellAPI] in
lemma stamp : Tendsto (fun i => d.stamp (f i)) l (𝓝 (d.stamp r)) :=
  h.refbg.time h.base.point.mem

lemma qref : Tendsto (fun i => d.qref (f i)) l (𝓝 (d.qref r)) :=
  (h.ref_lite.tendsto_ray h.base.point.fwd tendsto_const_nhds
    (h.ref_lite.tendsto_ray h.base.point.flight h.stamp
      (h.refbg.state h.base.point.mem h.base.point.opens h.z) tendsto_const_nhds)
    tendsto_const_nhds).fst_nhds

lemma converges :
    Band.Converges d.b.port (d.b.seam j.P) l
      (fun i => d.b.roll (f i).g (f i).G) (d.b.roll r.g r.G) d.side
      (fun i => d.qref (f i)) (d.qref r) :=
  h.base.point.works.band.converges h.roll.base.band
    (h.guard.mono fun _ hi => hi.band) h.roll.band h.base.cone h.qref

lemma start : Tendsto (fun i => d.start (f i)) l (𝓝 (d.start r)) :=
  h.converges.aim.fst_nhds.prodMk_nhds (h.speed.smul h.converges.aim.snd_nhds)

lemma ev : ∀ᶠ i in l, d.Ready (f i) := by
  filter_upwards [h.point,h.guard,h.converges.cone,
    lite_through h.lite h.base.flight tendsto_const_nhds h.start h.stamp]
    with i h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩

lemma state : Tendsto (fun i => d.state (f i)) l (𝓝 (d.state r)) :=
  h.lite.tendsto_ray h.base.flight tendsto_const_nhds h.start h.stamp

lemma bundle :
    Bundle j.P d.side l (fun i => (f i).G) (fun i => d.stamp (f i))
      (fun i => d.state (f i)) (d.bridge r) :=
  bundle_move (bundle_rescale (bundle_echo h.converges.bundle
    (h.guard.mono fun _ hi => hi.periodic) d.m)
    (σ := fun i => d.speed (f i)) (h.point.mono fun _ hi => hi.speed))
    (h.ev.mono fun _ hi => hi.flight.lives)

lemma anchor : Tendsto (fun i => d.anchor (f i)) l (𝓝 (d.anchor r)) :=
  let b := h.base.point
  let tr := b.works.tracks b.guard (h.point.mono fun _ hi => hi.guard) h.ref_lite h.ref_lite
  (h.refbg.anchor b.mem b.opens h.z).add (h.speed.mul (h.converges.pp.sub
    (b.works.band.converges tr.base.band (tr.ev.mono fun _ hi => hi.band)
      tr.band b.cone h.qref).pp))

end Tracks

/-! ## Ray graph criterion -/

variable (d r)

def phase :=
  dialed j.P r.G d.side (d.bridge r) (d.stamp r) (d.state r) (d.speed r) (d.anchor r)

def event := tx (d.stamp r) (d.state r).1

variable (u)

def input (y : V 3) := d.qref r + fderiv ℝ (d.q u) 0 y

def graph (y : V 3) := d.emerge r (d.input u r y)

lemma input_zero : d.input u r 0 = d.qref r := by simp [input]

lemma graph_zero : d.graph u r 0 = d.state r := by rw [graph,input_zero]; rfl

lemma tends_input : Tendsto (d.input u r) (𝓝 0) (𝓝 (d.qref r)) := by
  rw [← d.input_zero u r]
  exact (continuous_const.add (fderiv ℝ (d.q u) 0).continuous).continuousAt.tendsto

variable {d r}

namespace Ready
variable (h : d.Ready r)
include h

lemma legs : ∀ᶠ y in 𝓝 0,
    Lives r.G (d.time j) (d.entry r (d.input u r y)) (d.stamp r) := by
  have c : ContinuousAt (d.b.aim r.g r.G d.side) (d.qref r) :=
    (continuous_ray (h.sound.backward h.cone).lives).tendsto.comp
      (continuousAt_id.prodMk (h.sound.cd h.cone).continuousAt)
  have ce : ContinuousAt (d.entry r) (d.qref r) :=
    c.fst.prodMk ((continuousAt_const (y := d.speed r)).smul c.snd)
  exact (ce.tendsto.comp (d.tends_input u r)).eventually h.flight.lives.eventually_phase

lemma path : Bundle j.P d.side (𝓝 0) (fun _ => r.G) (fun _ => d.stamp r)
    (d.graph u r) (d.bridge r) := by
  apply bundle_move _ (h.legs u)
  apply bundle_echo _ (.of_forall fun _ => h.guard.periodic)
  apply bundle_rescale _ (.of_forall fun _ => h.speed)
  exact fun _ hU => (h.sound.bundle h.cone _ hU).imp fun _ => (d.tends_input u r).eventually

variable [CellAPI] [TailAPI] {u}
variable (hd : DifferentiableAt ℝ (d.graph u r) 0)
include hd

lemma clear (hi : (fderiv ℝ (fun y => (d.graph u r y).1) 0).IsInvertible) :
    Clear j.P r.G d.side (d.bridge r) (d.stamp r) (d.state r) := by
  obtain ⟨_,_,hr⟩ := h.rep
  rw [← d.graph_zero u r] at hr ⊢
  exact clear_family hr (h.path u) hd hi.surjective

lemma clear_later {t} (hl : Lives r.G (d.stamp r) (d.state r) t)
    (hi : (fderiv ℝ (fun y => (ray r.G (d.stamp r) (d.graph u r y) t).1) 0).IsInvertible) :
    Clear j.P r.G d.side (d.bridge r) t (ray r.G (d.stamp r) (d.state r) t) := by
  obtain ⟨_,_,hr⟩ := h.rep
  rw [← d.graph_zero u r] at hr hl ⊢
  exact clear_family (Y := fun y => ray _ _ (d.graph u r y) t)
    (hr.move hl) (bundle_move (h.path u) (hd.continuousAt.eventually hl.eventually_phase))
    (((phaseD_deriv hl.cd1).comp _ hd.hasFDerivAt).differentiableAt) hi.surjective

lemma read (hi : (fderiv ℝ (fun y => (d.graph u r y).1) 0).IsInvertible) :
    ∀ᶠ y in 𝓝 0, (d.graph u r y).2 =
      sp (grad (d.phase r) (tx (d.stamp r) (d.graph u r y).1)) := by
  have tn : Tendsto (fun y => normed (d.graph u r y)) (𝓝 0) (𝓝 (normed (d.state r))) :=
    (cd_normed (n := 0) (show (d.state r).2 ≠ 0 from h.flight.lives.finish.2)).continuousAt.tendsto.comp
      (by rw [← d.graph_zero u r]; exact hd.continuousAt.tendsto)
  have ll : ∀ᶠ y in 𝓝 0, Loaded j.P r.G d.side (d.bridge r)
      (d.stamp r) (d.graph u r y) (d.speed r) := by
    filter_upwards [(d.tends_input u r).eventually (h.sound.op.eventually_mem h.cone),
      h.legs u] with y hy hl _ _ hr using
      (h.guard.after h.point.works hy h.speed hl hr).1
  filter_upwards [(h.clear hd hi).grad_family (h.path u) tn h.speed ll (d.anchor r)] with y he
  rw [phase, he, cov, sp_wav]

end Ready

/-! ## Boost computation -/

lemma invertible {L : V 3 →L[ℝ] V 3} (h : Function.Bijective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2),rfl⟩

lemma state_pos (x : Socket) (y : V 3) :
    u.state x y = ((u.state x 0).1 + y, High.dU u.sample x y) := by
  refine Prod.ext ?_ rfl
  simp only [BG.state,BG.point,sp_add,sp_tx,add_zero]

lemma state_zero (x) : u.state x 0 = High.state u.sample x :=
  Prod.ext (congrArg sp (u.point_zero _)) rfl

lemma time_zero (x) : u.time x = High.stamp u.sample x := by
  rw [← u.point_time x 0, BG.point_zero]; rfl

lemma dU_diff [MarkAPI] [CellAPI] {x} (h : u.Sound tube) (hx : x ∈ j.c.sockets) :
    DifferentiableAt ℝ (High.dU u.sample x) 0 := by
  have pt : DifferentiableAt ℝ (u.point x) 0 :=
    ((txCLE 3).differentiableAt.comp 0
      ((differentiableAt_const (0:ℝ)).prodMk differentiableAt_id)).const_add _
  have dg := ((h.cd_U hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [← u.point_zero] at dg
  exact differentiableAt_pi.mpr fun i =>
    (dg.clm_apply (differentiableAt_const (Pi.single i.succ 1))).comp 0 pt

variable {u}

lemma Point.q_diff [MarkAPI] [CellAPI] (h : d.Point u 0) :
    DifferentiableAt ℝ (d.q u) 0 := by
  have ds : DifferentiableAt ℝ (u.state d.x) 0 := by
    rw [show u.state d.x = _ from funext (state_pos u d.x)]
    exact (differentiableAt_id.const_add _).prodMk (dU_diff u h.sound h.mem)
  exact ((phaseD_deriv h.fwd.lives.cd1).differentiableAt.comp _
    ((phaseD_deriv h.flight.lives.cd1).differentiableAt.comp _ ds)).fst

/-- Situation for computing high tests. -/
structure Fast (d : Thread) (J : ℕ) (hot : Set (V 4)) (ε : Hy ℝ)
    (u : BG k j) (f : Hy (Shot k j)) : Prop where
  depth : 2 ≤ J
  point_near : ∀ᶠ y in 𝓝 0, d.Point u y
  wav : Waves J tube hot ε u.g f.g f.G
  tracks : d.Tracks uf @f (reference u 0)
  band : Band.Boost J uf @ε d.b.kit.ρ (fun _ => d.b.roll f.g f.G) (d.b.roll u.g u.g)

variable {J : ℕ} {hot : Set (V 4)} {ε : Hy ℝ} {f : Hy (Shot k j)}

namespace Fast

variable (h : d.Fast J hot ε u f)
include h

lemma point : d.Point u 0 := h.point_near.self_of_nhds

lemma ord : 1 ≤ J - 1 := by have := h.depth; omega

variable [CellAPI] [MarkAPI] [ReadingAPI]

local notation "r₀" => reference u 0
local notation "t" => u.time d.x
local notation "a" => d.time j
local notation "e" => u.state d.x 0
local notation "M" => fderiv ℝ (High.dU u.sample d.x) 0

lemma entry :
    Entry (J-1) ε (d.entry r₀) (d.entry f) (d.qref r₀) (d.qref f) := by
  have tr := h.tracks.roll
  have b := h.point.works.band.boost tr.base.band (tr.ev.mono fun _ hi => hi.band)
    tr.band h.depth h.band h.point.cone h.tracks.qref
  have sd := h.tracks.base.sound
  have en := Entry.mk_load (n := J-1) h.tracks.qref h.tracks.converges.kk
    ((sd.cd h.point.cone).differentiableAt one_ne_zero)
    ⟨h.wav.ne,b.tendsJet tendsto_const_nhds⟩
  exact (en.background h.wav (by omega) (.const _) (.const _) (sd.backward h.point.cone)).rescale
    h.tracks.speed

lemma launched {D : Phase → Phase}
    (b : Boost J ε (fun z => ray f.G a z (d.stamp f)) (d.start f) D) :
    Boost (J-1) ε (d.graph u f) 0
      (fun y => D (travel u.g t e t a (y,M y))) := by
  have ca := h.entry.captured (dU_diff u h.point.sound h.point.mem) rfl
    h.point.q_diff rfl h.point.flight.lives
    (h.point_near.mono fun y hy => by rw [← state_pos]; exact hy.recovery.1)
  exact ca.andThen ((b.of_le (by omega)).congr_point (.of_forall (by simp [start])))

omit [CellAPI] [MarkAPI] [ReadingAPI] in
lemma itself : Through u.g tube t e t := h.point.flight.sub left_mem_uIcc

lemma start : Near (𝓝 (ray u.g t e a)) (d.start f) :=
  show Near (𝓝 (d.tap u 0)) _ from h.point.start_ref ▸ h.tracks.start

lemma silent
    (hc : ∀ v ∈ uIcc a t, Bichar.event u.g t e v ∉ hot)
    {q : V 3 → V 3} (hq : ∀ y, q y = M y) :
    GraphBoost (J-1) ε (d.graph u f) q := by
  have b : Boost J ε (fun z => ray f.G a z (d.stamp f)) (d.start f)
      (travel u.g t e a t) :=
    h.wav.away_boost (.const _) h.start h.tracks.stamp
      (clear_along h.point.flight h.itself hc)
  rw [funext hq]
  refine ⟨h.ord, (M).contDiff.contDiffAt, id, ?_, ?_⟩
  · rw [fderiv_id]
    exact ⟨.refl _ _,rfl⟩
  · simpa only [travel_travel h.itself.lives h.point.flight.lives h.itself.lives,
      travel_self] using! h.launched b

end Fast

/-! ### Two insertion sites -/

variable (d r)

def middle (p : High.Pair) := (p.time 0 + p.time 1) / 2

def via (p : High.Pair) := ray r.G (d.time j) (d.start r) (middle p)

structure Split (p : High.Pair) : Prop where
  mid : Through r.G tube (d.time j) (d.start r) (middle p)
  first : Through r.g tube (d.time j) (d.start r) (p.time 0)
  second : Through r.g tube (middle p) (d.via r p) (p.time 1)

/-- Probe positions at the two sites. Use background flight on each
piece, from the actual state at the start of the piece. -/
def probe (p : High.Pair) (i : Fin 2) : V 3 :=
  if i = 0 then (ray r.g (d.time j) (d.start r) (p.time 0)).1
  else (ray r.g (middle p) (d.via r p) (p.time 1)).1

variable {d r} {p : High.Pair}

namespace Tracks
variable [CellAPI] [MarkAPI] [ReadingAPI]
variable {F} (h : d.Tracks l F r) (sp : d.Split r p)
include h sp

lemma via : Tendsto (fun i => d.via (F i) p) l (𝓝 (d.via r p)) :=
  h.lite.tendsto_ray sp.mid tendsto_const_nhds h.start tendsto_const_nhds

lemma split : ∀ᶠ i in l, d.Split (F i) p := by
  filter_upwards [lite_through h.lite sp.mid tendsto_const_nhds h.start tendsto_const_nhds,
    lite_through h.bg sp.first tendsto_const_nhds h.start tendsto_const_nhds,
    lite_through h.bg sp.second tendsto_const_nhds (h.via sp) tendsto_const_nhds]
    with i h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

lemma probe (a) : Tendsto (fun i => d.probe (F i) p a) l (𝓝 (d.probe r p a)) := by
  simp only [Thread.probe]
  split
  · exact (h.bg.tendsto_ray sp.first tendsto_const_nhds h.start tendsto_const_nhds).fst_nhds
  · exact (h.bg.tendsto_ray sp.second tendsto_const_nhds (h.via sp) tendsto_const_nhds).fst_nhds

end Tracks

section Passage
variable {σ : Half} {S : Set ℝ}

local notation "r₀" => reference u 0
local notation "t" => u.time d.x
local notation "a" => d.time j
local notation "b" => middle p
local notation "e" => u.state d.x 0
local notation "U" => u.sample.U d.x
local notation "x₀" => u.sample.event d.x.cord

structure Placed (d : Thread) (u : BG k j) (p : High.Pair) (S : Set ℝ) (σ : Half) :
    Prop where
  point : d.Point u 0
  loc : p.Located u.g (u.time d.x) (u.state d.x 0) S σ
  start : σ.sign * d.time j < σ.sign * p.time 0
  stop : σ.sign * p.time 1 < σ.sign * u.time d.x

namespace Placed

variable (s : d.Placed u p S σ)
include s

lemma at_slot (i) : Through u.g tube t e (p.time i) := by
  apply s.point.flight.sub
  rw [uIcc_comm]
  fin_cases i
  · exact half_between s.start (s.loc.order.trans s.stop)
  · exact half_between (s.start.trans s.loc.order) s.stop

lemma half : σ.sign * p.time 0 < σ.sign * b ∧ σ.sign * b < σ.sign * p.time 1 := by
  unfold middle
  constructor <;> linarith [s.loc.order]

lemma mid : Through u.g tube t e b :=
  s.point.flight.sub (by
    rw [uIcc_comm]
    exact half_between (s.start.trans s.half.1) (s.half.2.trans s.stop))

variable [CellAPI]

lemma start_ref : d.start r₀ = ray u.g t e a := s.point.start_ref

lemma via_ref : d.via r₀ p = ray u.g t e b := by
  rw [via,s.start_ref]; exact s.point.flight.lives.comp s.mid.lives

lemma split_ref : d.Split r₀ p := by
  constructor
  · rw [s.start_ref]; exact s.point.flight.changeStart s.mid
  · rw [s.start_ref]; exact s.point.flight.changeStart (s.at_slot 0)
  · rw [s.via_ref]; exact s.mid.changeStart (s.at_slot 1)

lemma probe_ref (i) : d.probe r₀ p i = sp (p.v i).x := by
  rw [← s.loc.loc,probe,s.start_ref,s.via_ref]
  fin_cases i
  · rw [ite_eq_left (by decide)]
    exact congrArg Prod.fst (s.point.flight.lives.comp (s.at_slot 0).lives)
  · rw [ite_eq_right (by decide)]
    exact congrArg Prod.fst (s.mid.lives.comp (s.at_slot 1).lives)

end Placed

private lemma split_sites {m : ℝ} {w : V 4} (hw : w 0 = m)
    (s : d.Placed u p S σ) (hc : ∃ i, w = (p.v i).x) :
    (m ∈ uIcc a b → w = (p.v 0).x) ∧ (m ∈ uIcc b t → w = (p.v 1).x) := by
  subst m
  have ne₀ : p.time 0 ∉ uIcc b t := by
    have x := s.half.1
    have y := s.loc.order.trans s.stop
    cases σ <;> simp [Half.sign] at x y <;> exact
      (by first | exact fun h => (lt_min x y).not_ge h.1 | exact fun h => (max_lt x y).not_ge h.2)
  have ne₁ : p.time 1 ∉ uIcc a b := by
    have x := s.start.trans s.loc.order
    have y := s.half.2
    cases σ <;> simp [Half.sign] at x y <;> exact
      (by first | exact fun h => (lt_min x y).not_ge h.1 | exact fun h => (max_lt x y).not_ge h.2)
  obtain ⟨i,rfl⟩ := hc
  fin_cases i
  · exact ⟨fun _ => rfl, fun h => (ne₀ h).elim⟩
  · exact ⟨fun h => (ne₁ h).elim, fun _ => rfl⟩

lemma Fast.pair [CellAPI] [MarkAPI] [ReadingAPI]
    (h : d.Fast J hot ε u f) (s : d.Placed u p S σ)
    (hc : ∀ m ∈ uIcc a t, Bichar.event u.g t e m ∈ hot →
      ∃ i, Bichar.event u.g t e m = (p.v i).x)
    {Q : V 3 → ℝ} (hq : ContDiffAt ℝ (J-1 : ℕ) (grad Q) 0) {pulse}
    (hl : p.Law u.g U x₀ σ pulse J Q)
    {v : Fin 2 → Hy Vertex}
    (hk : ∀ i, Kick J tube hot ε u.g f.g f.G (p.v i) (v i) (pulse i).phi)
    (vt : ∀ i, Ev ((v i).x 0 = p.time i))
    (aim : ∀ i, Ev (d.probe f p i = sp (v i).x)) :
    GraphBoost (J-1) ε (d.graph u f) (grad Q) := by
  have ra : rad axis = 1 := by simp [axis,rad]
  have hm : b ∈ uIcc a t :=
    half_between (s.start.trans s.half.1) (s.half.2.trans s.stop)
  have fst := (hk 0).boost s.point.flight s.mid (.const _) h.start (.const _) rfl
    s.start s.half.1
    (fun m hm' he => (split_sites (show (Bichar.event u.g t e m) 0 = m from rfl) s
      (hc m (uIcc_subset_uIcc left_mem_uIcc hm hm') he)).1 hm')
    (by filter_upwards [vt 0,aim 0] with i vt ha; rw [vt]; exact ha)
    (s.loc.pos 0) ra (s.loc.freq 0) rfl (hl.zero 0)
  have vn : Near (𝓝 (ray u.g t e b)) (d.via f p) := s.via_ref ▸ h.tracks.via s.split_ref
  have snd := (hk 1).boost s.mid h.itself (.const _) vn h.tracks.stamp rfl
    s.half.2 s.stop
    (fun m hm' he => (split_sites (show (Bichar.event u.g t e m) 0 = m from rfl) s
      (hc m (uIcc_subset_uIcc hm right_mem_uIcc hm') he)).2 hm')
    (by filter_upwards [vt 1,aim 1] with i vt ha; rw [vt]; exact ha)
    (s.loc.pos 1) ra (s.loc.freq 1) rfl (hl.zero 1)
  have la := (s.at_slot 0).lives
  have boost := h.launched (Boost.tandem h.wav.lite s.point.flight s.mid h.itself la
    (s.at_slot 1).lives (.const _) h.start (.const _) h.tracks.stamp fst snd)
  simp only [travel_travel h.itself.lives s.point.flight.lives la] at boost
  refine GraphBoost.of_jet h.ord hq ?_ (invertible hl.proj) hl.jet
  have ev : High.point U x₀ = e := (state_zero _ _).symm
  have tm : x₀ 0 = t := (time_zero _ _).symm
  unfold High.Pair.graph
  simp only [ev,tm]
  simp only [travel,ray_self] at boost
  exact boost

end Passage

namespace Fast
variable [CellAPI] [MarkAPI] [ReadingAPI] [TailAPI]
variable (h : d.Fast J hot ε u f) {q : V 3 → V 3}
    (g : GraphBoost (J-1) ε (d.graph u f) q)
include h g

omit [CellAPI] [MarkAPI] [ReadingAPI] [TailAPI] h in
lemma diff : Ev (DifferentiableAt ℝ (d.graph u f) 0) :=
  g.ev_cd.mono fun hi => hi.differentiableAt
    (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt g.ord))

lemma clear : Ev (Clear j.P f.G d.side (d.bridge f) (d.stamp f) (d.state f)) := by
  filter_upwards [h.tracks.ev, diff g, g.ev_inv] with i hr hd hi using hr.clear hd hi

lemma load : Boost (J-1) ε (High.load (d.phase f) (d.event f)) 0 q := by
  have b := g.read (p := fun y => sp (grad (d.phase f) (tx (d.stamp f) y))) (by
    filter_upwards [h.tracks.ev, diff g, g.ev_inv] with i hr hd hi using hr.read hd hi)
  unfold High.load
  simp only [event, ← tx_add,add_zero]
  exact (Boost.affine (x := 0) b.ne (.id ℝ _) (d.state f).1).andThen
    (b.congr_point (.of_forall (by intros; rw [graph_zero,map_zero,add_zero])))

lemma later {a₀} (tr : Through u.g (tube \ hot) (u.time d.x) (u.state d.x 0) a₀)
    (proj : Function.Bijective fun y =>
      (phaseD (ray u.g) (u.time d.x) (u.state d.x 0) a₀ (y, fderiv ℝ q 0 y)).1)
    {a : Hy ℝ} (ha : Near (𝓝 a₀) a) :
    Ev (Clear j.P f.G d.side (d.bridge f) a (ray f.G (d.stamp f) (d.state f) a)) := by
  let L := (ContinuousLinearMap.fst ℝ _ _).comp
    (phaseD (ray u.g) (u.time d.x) (u.state d.x 0) a₀)
  have ne : Near (𝓝 (u.state d.x 0)) (d.state f) := h.point.state_ref ▸ h.tracks.state
  have b := (h.wav.away_boost h.tracks.stamp ne ha tr).of_le (Nat.sub_le J 1)
  have pr := g.project (L := L)
    (b.fst.congr_point (.of_forall (by simp [graph_zero]))) (invertible proj)
  filter_upwards [pr, h.tracks.ev, diff g, lives_ev h.wav.lite h.tracks.stamp ne ha
    (tr.mono sdiff_subset)] with i pr hr hd hl using hr.clear_later hd hl pr

end Fast
end Thread

namespace Spring

/-! ## Combining hinge kit and band theorem -/

abbrev test (b : Spring) := b.kit.test

structure Plays (b : Spring) (P rate gap ε d : ℝ) (g G : Met) : Prop where
  guarded : b.kit.guard g G
  neg : d = -ε → b.test g G < 0
  pos : d = ε → 0 < b.test g G
  guard : b.test g G = 0 → b.Guard P g G
  center : b.test g G = 0 → Center P G (b.bridge g G)
  pinch : b.test g G = 0 → ∃ w, Pinched rate gap P w ∧ AtBridge P G (b.bridge g G) w

variable {X : Type} {b : Spring} {d : BH.Disk X}

structure Mounted (b : Spring) (d : BH.Disk X) : Prop where
  kit : BH.Works d b.kit
  seam : b.seam d.P = d.seam
  band : Band.Works b.port d.seam b.K b.δ b.kit.ρ

namespace Mounted
variable (h : b.Mounted d)
include h

lemma U : tube = d.U := congrArg VSeam.U h.seam

lemma roll : b.roll = b.kit.roll := by
  funext g G
  exact (show ∀ r : Band.Roll, r.g = g → r.G = G → {r with g:=g, G:=G} = r from
    fun r h₁ h₂ => by subst g G; rfl) _ (h.kit.bg g G) (h.kit.actual g G)

lemma test {g G : ι → Met} {g₀ G₀ : Met}
    (guard : b.kit.guard g₀ G₀) (ev : ∀ᶠ i in l, b.kit.guard (g i) (G i))
    (bg : Lite l g g₀ tube) (lite : Lite l G G₀ tube) :
    Tendsto (fun i => b.test (g i) (G i)) l (𝓝 (b.test g₀ G₀)) :=
  (h.kit.tends guard ev (h.U ▸ bg) (h.U ▸ lite)).1

lemma works : b.Works d.P := by
  refine ⟨h.seam.symm ▸ h.band, ?_⟩
  intro _ _ _ _ _ _ guard ev bg lite
  obtain ⟨-,tr,tc⟩ := h.kit.tends guard.guard (ev.mono fun _ hi => hi.guard)
    (h.U ▸ bg) (h.U ▸ lite)
  exact ⟨guard,ev,tc,by rwa [h.seam,h.roll]⟩

lemma quiet {x} (q : BH.Quiet d b.kit b.K b.δ x) :
    b.Guard d.P (d.g x) (d.g x) ∧ b.bridge (d.g x) (d.g x) = d.e x :=
  ⟨⟨q.guard,by rw [h.seam,h.roll]; exact q.ok⟩,q.e⟩

lemma plays {ε x G} (p : BH.Plays d b.kit b.K b.δ ε x G) :
    b.Plays d.P d.rate d.gap ε (d.detune x) (d.g x) G :=
  ⟨p.guard,p.neg,p.pos,fun h0 => ⟨p.guard,by rw [h.seam,h.roll]; exact p.ok h0⟩,
    fun h0 => ⟨(p.pinch h0).imp fun _ => And.left,h.U.symm ▸ p.through h0⟩,
    fun h0 => (p.pinch h0).imp fun _ => And.symm⟩

end Mounted

variable {ε : Hy ℝ} {yes : Hy (BH.Allow X)}

structure Sharp (b : Spring) (J : ℕ) (P : ℝ) (ε : Hy ℝ)
    (a₀ : ℝ) (g G : Hy Met) (g₀ : Met) : Prop where
  boost : Band.Boost J uf @ε b.kit.ρ (fun _ => b.roll g G) (b.roll g₀ g₀)
  exponent : Near (𝓝 (a₀ * P)) (growth P G (b.bridge g G))

structure Handles (b : Spring) (d : BH.Disk X) (ε : Hy ℝ) (yes : Hy (BH.Allow X))
    (U : Set X) (V : Set ℝ) : Prop extends b.Mounted d where
  quiet : ∀ x ∈ U, d.detune x = 0 →
    b.Guard d.P (d.g x) (d.g x) ∧ b.bridge (d.g x) (d.g x) = d.e x
  plays : Ev (∀ x ∈ U, ∀ a ∈ V, ∀ G, yes x a G →
    b.Plays d.P d.rate d.gap ε (d.detune x) (d.g x) G)
  sharp : ∀ a₀ ∈ V, ∀ (x : Hy X) (a : Hy ℝ) (G : Hy Met),
    Ev (yes x a G) → Near d.l x → Near (𝓝 a₀) a → Ev (b.test (d.g x) G = 0) →
      b.Sharp d.J d.P ε a₀ (d.g x) G (d.g d.orig)

lemma handles [BridgeAPI] [Band.API] (ht : d.U = tube) (hs : d.seam.Good)
    {lens} (h : BH.Prepares d lens) (w : BH.Waves d lens ε yes) :
    ∃ b : Spring, ∃ U ∈ d.l, ∃ V ∈ 𝓝 d.rate, b.Handles d ε yes U V := by
  obtain ⟨K,hK,h⟩ := h ε yes w
  obtain ⟨δ,hδ,hb⟩ := Band.port hK
  obtain ⟨kit,hρ,wk,U,u,V,v,op,q,p,s⟩ := h δ hδ
  obtain ⟨port,bd⟩ := hb _ hρ _ hs
  let b : Spring := ⟨d.v,K,δ,kit,port⟩
  have mh : b.Mounted d := ⟨wk,by rw [BH.Disk.seam, ht]; rfl,bd⟩
  have ps := p.mono (fun hi x hx a ha G hG => mh.plays (hi x hx a ha G hG))
  refine ⟨b,U,u,V,v,mh,fun x hx he => mh.quiet (q x hx he),ps,?_⟩
  intro a₀ hv x a G hG tx ta h0
  have hh := s a₀ hv x a G hG tx ta
  refine ⟨?_, ?_⟩
  · rw [mh.roll]; exact hh.boost
  · have hb : Ev (∃ w, AtBridge d.P G (b.bridge (d.g x) G) w) := by
      filter_upwards [ps,tx.ev u,ta.open op hv,hG,h0] with i p hx ha hG h0
        using ((p _ hx _ ha _ hG).center h0).bridge
    obtain ⟨c,hc⟩ := ev_exists.mp hb
    exact (hh.exponent h0 c hc).congr (hc.mono fun hr => (growth_eq hr).symm)

end Spring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak

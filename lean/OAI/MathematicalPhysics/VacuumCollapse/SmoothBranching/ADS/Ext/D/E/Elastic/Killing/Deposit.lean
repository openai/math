module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Posterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSandwich
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Shield.Halo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineArrayFocus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring

/-!
# Paying into loom sessions

F.D5b (axial projection; prescribing clock mean) and D8; ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Place Engine Engine.Kiln Engine.Aurora
open scoped Matrix Engine.ArrayFast Classical

-- Favor the same additive dictionary path as in Engine.Array.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

/-!
## Preparing individual packets
-/

section

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}
open Filter Cal
open scoped ZoomCalc.Tablet

section Pad
omit [Socket]

abbrev Token (a : Atlas b) := Coin b × a.Cell

variable {a : Atlas b}

/-- Sessions here use only the empty parent chit. -/
def issue (t : Token a) : Session a :=
  (t.2, t.1, fun _ => ⟨0, by simp [Book.vault, (mon_pos _).le]⟩)

omit [Size] in
theorem issue_parent (t : Token a) : (issue t).parent = 0 := rfl

private def tag (s : Session a) : Token a := (s.2.1, s.1)

private def pad (g : Token a → Packet b.page) (s : Session a) :=
  if s = issue (tag s) then g (tag s) else 0

variable {g : Token a → Packet b.page}

omit [Size] in
private theorem issue_lift : Lifts (issue (a := a)) :=
  LiftsOn.id.snd.pair (LiftsOn.id.fst.pair (.const _))

private theorem pad_lift (lg : LiftsPacket g) : LiftsPacket (pad g) := by
  have l : Lifts (tag (a := a)) := LiftsOn.id.snd.fst.pair LiftsOn.id.fst
  have z := (LiftsOn.id.fst.eq ((LiftsOn.id.fst.post l).post issue_lift)).if_then_else
    (re_lift lg l) (.const 0)
  refine z.congr fun d _ => ?_
  simp only [Function.comp_apply, pad]
  split <;> rfl

omit [Size] in
private theorem issue_of_empty {s : Session a} (h : s.parent = 0) : s = issue (tag s) :=
  Prod.ext rfl (Prod.ext rfl (funext fun i => Subtype.ext (J.Zed.ext (congrFun h i))))

variable [GenericTheory]

private theorem pad_full (lg : LiftsPacket g) : full (pad g) = full g := by
  symm
  apply congrArg twin
  funext v y
  exact tabInt_inj issue_lift (Function.LeftInverse.injective (g := tag) (fun _ => rfl))
    ((LiftsOn.id.pair (.const (v, y))).post lg)
    (fun t => by rw [pad, ite_eq_left (show issue t = issue (tag (issue t)) from rfl)]; rfl)
    (fun s hs => by rw [pad, ite_eq_right (fun h => hs ⟨_, h.symm⟩)]; rfl)

private theorem center_full [IntegrationTheory] (lg : LiftsPacket g) :
    center (full g) = full (fun i => packetSum (fun c => center (g (i, c)))) := by
  rw [full, twin, linear_center.map_add, center_companion, center_sum lg]
  apply congrArg twin
  funext v y
  exact tabInt_prod ((LiftsOn.id.pair (.const (v, y))).post (center_lift lg))

end Pad

abbrev wage {m : Menu} (n : Node m) : Age := Age.wage n.date.val true

/-- Equipment at one loom node. -/
structure Bank (o : Office b) (n : Node b.page) : Prop where
  day : Day o (wage n)
  act : Active o
  latch : Latch o (wage n)
  read : o.a.toSheet.Readable
  nz : b.ann.a ≠ 0
  loom : n.prev? = none

/-- What we need on the bill. -/
structure Deposit (o : Office b) (n : Node b.page) (f : Packet b.page) : Prop where
  cabin : Cabin o (wage n) f
  supp {a y} : f a y ≠ 0 → Age.Choke o.a n.date.val y.2
  host : keep (.host n.date.val) f = f
  twin : companion f = f
  off : off o f = f
  fixed : center f = f

def penny (o : Office b) (f : Packet b.page) (i : Coin b) : Strip := base (cents o f i)

variable {o : Office b} {n : Node b.page} {f : Packet b.page}

namespace Deposit
variable (h : Bank o n) (k : Deposit o n f)
include h k

theorem price {p} (hp : Price p f) (i) :
    Price (p - handle o) (penny o f i) := by
  unfold penny cents
  split
  · exact fun _ => (h.latch.tone_law i.val.int).price k.cabin hp _ _
  · exact fun _ => Price.zero

theorem cabin_cents (i) : Cabin o (wage n) (cents o f i) := by
  unfold cents
  split
  · exact (h.latch.tone_law i.val.int).closed k.cabin
  · exact h.latch.zero

theorem good {i d} (hn : penny o f i d ≠ 0) :
    Age.Choke o.a n.date.val d.2.2 ∧ Vault o d.2.2 ∧ 0 < cash i ∧
    Price (-b.dayT (n.date.val+0.2)) (cash i * b.cashUnit) := by
  have v : Vault o d.2.2 := (k.cabin_cents h i).vault hn
  unfold penny cents base at hn
  split at hn
  · obtain ⟨_, _, hs⟩ := (h.latch.tone_law i.val.int).origin k.cabin hn
    have sp := k.supp hs
    exact ⟨sp, v, ‹_›, h.latch.tone_bound k.cabin k.host i.val.int
      (fun z => hn (by rw [z]; rfl))⟩
  · exact (hn rfl).elim

theorem fixed_cents (i) : center (cents o f i) = cents o f i := by
  unfold cents
  split
  · rw [h.latch.center_tone k.cabin i.val.int, k.fixed]
  · exact linear_center.map_zero

theorem send_penny (i) : send b.page (penny o f i) = cents o f i :=
  base_send (k.fixed_cents h i)

theorem lift : Lifts (Function.uncurry (penny o f)) :=
  (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair ((LiftsOn.const 0).pair
    LiftsOn.id.snd.snd.snd))).post (h.latch.cents_lift k.cabin)

theorem single [FourierTheory] (i) : Single o (wage n) (note i) (penny o f i) := by
  unfold note
  split
  · apply h.day.single_base (k.cabin_cents h i) (k.fixed_cents h i)
    rw [cents, ite_eq_left ‹0 < cash i›]
    exact h.latch.pure_tone k.cabin i.val.int

  · rw [← one_mul b.mz]
    apply h.day.single_base (k.cabin_cents h i) (k.fixed_cents h i)
    rw [cents, ite_eq_right ‹¬0 < cash i›]
    exact PureTone.zero

end Deposit

section Debits
variable [ArcTheory] [ZoomTheory] [TransferTheory] [FilterTheory] [EE.Theory] [ElemTheory] [FourierTheory]

omit [FourierTheory] in
private theorem turn_div (h : Bank o n) (i : Coin b) {g} (hg : Single o (wage n) (note i) g) :
    pressure b (send b.page (turn b (note i) g)) = 0 :=
  funext fun a => funext fun y => congrFun (h.day.div_turn (note_tone i) hg (a, chi y.1)) y.2

private theorem luck (h : Bank o n) (k : Deposit o n f) :
    full (fun i => cut b (note i) (cents o f i)) - f ∈ Slack o := by
  let g := cents o f
  let g' := fun i => cut b (note i) (g i)
  have gl := h.latch.cents_lift k.cabin
  have x (i) : g i = send b.page (penny o f i) := (k.send_penny h i).symm
  have sf := k.single h
  have gf (i) : Flat o (g i) := by rw [x]; exact h.day.flat (sf i)
  have x' (i) : g' i = send b.page (turn b (note i) (penny o f i)) := by
    unfold g'; rw [x]; rfl
  have sf' (i) := h.day.single_turn (note_tone i) (sf i)
  have gf' (i) : Flat o (g' i) := by rw [x']; exact h.day.flat (sf' i)
  have z (i) (hi : ¬0 < cash i) : (g' - g) i = 0 := by
    rw [Pi.sub_apply]
    unfold g' g
    rw [cents, ite_eq_right hi, cut_zero, sub_zero]

  have F : full g = f := (h.latch.positive k.cabin k.twin).trans k.off
  refine ⟨g'-g, ?_, by rw [full_sub, F]⟩
  refine ⟨(h.act.lift_cut note_tone note_lift gl gf).sub gl, fun i hi => z i (not_lt.mpr hi),
    fun i => (gf' i).sub (gf i), ?_, ?_⟩
  · intro i
    by_cases hi : 0 < cash i
    · rw [← show note i = cash i * b.mz from ite_eq_left hi, Pi.sub_apply, x', x]
      exact (sf' i).gyrates.sub (sf i).gyrates
    · rw [z i hi]
      intro a y t; simp only [Pi.zero_apply, smul_zero]
  · intro i
    rw [Pi.sub_apply, h.act.cut_sub (note_tone i) (gf' i) (gf i)]
    exact sub_eq_zero.mpr (h.act.cut_fixed (note_tone i) (by rw [x']; exact turn_div h i (sf i)))

end Debits

def Nearby (g : Strip) (d : PixelSite) : Prop :=
  ∃ᶠ y in nhdsZ d.2.2, g (d.1, d.2.1, y) ≠ 0

/-- Raw packets for the loom sessions. They satisfy the support
and recovery properties before projection; `Load.packet` proves
recovery with slack after projection. -/
structure Load (o : Office b) (n : Node b.page) (f : Packet b.page) (p : ℝ)
    (g : Token o.a → Strip) : Prop where
  price : Price p g
  lift : Lifts (Function.uncurry g)
  single (t) : Single o (wage n) (note t.1) (g t)
  near {t d} : Nearby (g t) d →
    (issue t).Eligible o.g n ∧ Vault o d.2.2 ∧ ((issue t).pod (h := o.toJar) n).Reaches d
  spread (i) : packetSum (fun c => center (send b.page (g (i, c)))) = cents o f i

omit [Size] [Socket] in
private theorem nearby_turn [ArcTheory] {g : Strip} {η d} (hn : turn b η g d ≠ 0) : Nearby g d :=
  (not_eventually.mp (fun he => hn (local_project (f := slice g (d.1, d.2.1)) he η)))

namespace Load

private def release {a : Atlas b} (g : Token a → Strip) := fun t => cut b (note t.1) (send b.page (g t))

variable {p : ℝ} {g : Token o.a → Strip} (h : Bank o n) (k : Load o n f p g)
include k

private theorem lit : LiftsPacket (fun t => send b.page (g t)) :=
  ((LiftsOn.id.fst.pair (LiftsOn.id.snd.post lift_pin)).post k.lift)

variable [ArcTheory]

private theorem out {t} (hn : ¬ (issue t).Eligible o.g n) : release g t = 0 :=
  funext fun a => funext fun y => by
    change turn b (note t.1) (g t) (pin (a, y)) = 0
    exact by_contradiction fun ne => hn (k.near (nearby_turn ne)).1

include h
variable [TransferTheory] [FilterTheory]

private theorem lift_release : LiftsPacket (release g) :=
  h.act.lift_cut (fun _ => note_tone _) (LiftsOn.id.fst.post note_lift)
    k.lit (fun t => h.day.flat (k.single t))

private theorem cost : Price (p-5*o.wide) (release g) :=
  fun t => h.act.cost_cut (note_tone _) (h.day.flat (k.single t)) (fun _ _ => k.price t _)

section
variable [IntegrationTheory] [GenericTheory]

private theorem reaches (i : Coin b) :
    packetSum (fun c => center (release g (i, c))) = cut b (note i) (cents o f i) := by
  let q := fun c => send b.page (g (i, c))
  have l : LiftsPacket q := re_lift k.lit ((LiftsOn.const i).pair LiftsOn.id)
  have r (c) : Flat o (q c) := h.day.flat (k.single _)
  rw [← k.spread]
  change _ = cut b _ (packetSum (center ∘ q))
  rw [h.act.cut_sum (note_tone i) (center_lift l)
    (fun c => (r c).centered (take_lift l c))]
  exact congrArg packetSum (funext fun c =>
    (h.act.cut_center (note_tone i) (take_lift l c) (r c)).symm)

end

variable [ZoomTheory] [EE.Theory] [ElemTheory] [FourierTheory]

private theorem fit {t} (ht : (issue t).Eligible o.g n) :
    Packs o ((issue t).pod n) 0 (release g t) ∧ divNom o.rig (release g t) = 0 := by
  have c := h.day.single_turn (note_tone _) (k.single t)
  rw [release, cut_send]
  constructor
  · refine h.day.packs h.latch ?_ (fun _ hn => (k.near (nearby_turn hn)).2.1)
      (fun _ hn => (k.near (nearby_turn hn)).2.2)
    have e : note t.1 = cash t.1 * b.mz := ite_eq_left ht.fits.pos
    rwa [← show note t.1 = ((issue t).pod (h := o.toJar) n).ζ * b.mz from e]
  · rw [h.act.div (h.day.flat c).van]
    exact turn_div h _ (k.single t)

theorem packet [IntegrationTheory] [GenericTheory] (d : Deposit o n f) :
    ∃ U, ∃ q : Session o.a → Packet b.page,
      Basket o.g n U ∧ LiftsPacket q ∧ (∀ s ∉ U, q s = 0) ∧
      (∀ s ∈ U, Packs o (s.pod n) 0 (q s) ∧ divNom o.rig (q s) = 0) ∧
      Price (p-5*o.wide) q ∧ center (full q) - f ∈ Slack o := by
  let q := pad (release g)
  have l : LiftsPacket q := pad_lift (k.lift_release h)
  have z (s) (hs : ¬ Session.Eligible o.g n s) : q s = 0 := by
    unfold q pad
    split
    · rename_i e; exact k.out (by rwa [← e])
    · rfl
  obtain ⟨U, u, off⟩ := exists_basket h.read h.nz
    (f := fun s => Function.uncurry (q s)) l (fun s hs => by rw [z s hs]; rfl)
  refine ⟨U, q, u, l, fun s hs => funext fun a => funext fun y => congrFun (off s hs) (a, y), ?_, ?_, ?_⟩
  · intro s hs
    have t := u.eligible hs
    have e := issue_of_empty (t.fits.loom h.loom)
    have ht := k.fit h (t := tag s) (by rwa [← e])
    rw [← e] at ht
    unfold q pad
    rw [ite_eq_left e]
    exact ht
  · intro s
    unfold q pad
    split
    · exact k.cost h _
    · exact .zero
  · unfold q
    rw [pad_full (k.lift_release h), center_full (k.lift_release h),
      funext (k.reaches h)]
    exact luck h d

end Load

end

/-!
## Reaching the looming slot
-/

section

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}
open Filter T.Glide
open scoped ZoomCalc.Tablet

abbrev strip (b : Book) (n : Node b.page) := b.py (wage n).t
abbrev beat (b : Book) (n : Node b.page) := b.pp (wage n).t

/-- Geometric equipment for the masking step producing a Load. -/
structure Ground (o : Office b) (n : Node b.page) : Prop extends Bank o n where
  venue : o.a.Venue
  meter : o.a.Meter
  geom : o.toJar.Geometry
  cheap : b.w < b.d
  pos : 0 < b.f
  kind : n.kind = .loom
  pin {p} : p.Right → Pin o p
  vault (x) : ∀ᶠ y in nhdsZ x, Vault o y ↔ Vault o x
  reaches {p : Pod o.toJar} : p.Right → ∀ x, ∀ᶠ y in nhdsZ x, ∀ a θ,
    p.Reaches (a, θ, y) ↔ p.Reaches (a, θ, x)
  yaw : LiftsOn (fun d : Air × X => KC.wave (o.toJar.yaw d.1 d.2)) {d | b.Lit d.2}
  dance {a a' φ} : Dance b a a' φ → ∀ {x}, b.Lit x →
    IntK (o.toJar.yaw a x - o.toJar.yaw a' (φ.pos x))
  probe {v p} : G.Wx.Probe b.ann (play o (wage n)).day v p →
    b.Lit (b.ann.pocketChart (p 0)) → ∀ t ∈ delta, b.Shutter (p t) ∧
      High (b.d + strip b n) (p t 3 - p 0 3)

namespace Ground

variable {o : Office b} {n : Node b.page} (g : Ground o n)
include g

theorem reg : b.ann.Regular b.w := g.day.good.reg

theorem prices :
    0 < strip b n ∧ 0 < beat b n ∧
    strip b n < b.mesh ∧
    strip b n ≤ 0.2*b.d ∧
    beat b n ≤ (play o (wage n)).x := by
  have y := Book.py_range g.pos g.latch.valid.range
  have p := Book.pp_range g.pos g.latch.valid.range
  have x := Book.dayX_range g.pos g.latch.valid.range
  exact ⟨lt_of_lt_of_le (by eprice [g.pos]) y.1,
    lt_of_lt_of_le (by eprice [g.pos]) p.1,
    lt_of_le_of_lt y.2 (by eprice [g.pos]),
    y.2.trans (by eprice [g.pos]),
    p.2.trans (le_trans (by eprice [g.pos]) x.1)⟩

theorem pos_date : 0 < n.date.val := g.latch.valid.late.mp rfl

omit [Zoom] [Size] [Socket] g in
theorem route {m : Menu} {l : Node m} (h : l.kind = .loom) :
    l.job = .loom l.date ∧ l = .root l.job ∧ l.prev? = none := by
  obtain ⟨j, _, _, r⟩ := l
  cases r
  · cases j
    · cases h
    · cases h
    · exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem job : n.job = .loom n.date := (route g.kind).1

private theorem root : n = .root n.job := (route g.kind).2.1

private theorem birth {c} (wk : o.a.works c n.job) : o.a.birth c n = n.date.val := by
  have z := g.venue.on_day c
  rw [g.venue.purpose wk, g.job] at z
  simpa [Atlas.birth, g.loom] using z.2

omit [Socket] [Size] g in
private theorem deltaExact (b : Book) : ExactPrice b.d b.δ := ExactPrice.mon _

private theorem link_back {c p} (hp : p ∈ o.a.window c) :
    ∃ ξ, o.a.Link c n.job ξ p 0 ((o.a.lensAt c).back p) := by
  have l := g.venue.lit c
  have w : p ∈ Glass.window b.d (o.a.lensAt c).y := (g.venue.y_eq c).symm ▸ hp
  have m := g.meter.write c n.job 0 (l.into_back w)
  rw [Atlas.send, l.right w] at m
  rw [show slide 0 0 p = p by ext i; fin_cases i <;> exact add_zero _] at m
  exact ⟨_, m⟩

variable {c : o.a.Cell}

private theorem shift {p : X} {d : K} (x : ℝ) (hp : Price x (o.a.day p - d)) :
    Price (2*b.d + x) (p 2 - o.a.depth d) := by
  let D := o.a.stretch * b.δ ^ 2
  have e : Price (2*b.d) D := by
    simpa using g.venue.stretch.mul ((deltaExact b).price.pow 2)
  have pos : D ≠ 0 := mul_ne_zero g.venue.pos.ne' (pow_ne_zero _ (deltaExact b).low.ne_zero)
  have q : p 2 - o.a.depth d = -(D * (o.a.day p - d)) := by
    rw [Atlas.depth_eq, Atlas.day, FieldData.day]
    change _ - _ * D = - (D * (_ - _ / D - d))
    field_simp
    ring
  rw [q]; exact (e.mul hp).neg

private theorem node {p} (wk : o.a.works c n.job) (hp : p ∈ o.a.window c)
    (hd : Price (strip b n) (o.a.day p - n.date.val))
    (hz : Price (b.d+strip b n) (p 3 - o.a.y c)) :
    o.a.OnNode c ((o.a.lensAt c).back p) (strip b n) n := by
  have turf := g.venue.turf wk
  have f := turf.center (n := n) rfl
  obtain ⟨_, v⟩ := g.link_back hp
  have w := g.meter.write c n.job 0 (q := o.a.center c n) ⟨f _, f _⟩
  have d := w.depth
  rw [turf.depth (n := n) rfl, g.birth wk] at d
  have y := w.angle
  have z : o.a.center c n 3 = 0 := by
    change o.a.s c n = _
    rw [g.root, turf.root]
  rw [z, mul_zero, sub_zero] at y
  have le := g.prices.2.2.2.1
  have pos := g.prices.1
  have x₁ := (g.shift _ hd).sub_trans (d.sub_symm.mono (by linarith only [le, pos]))
  have x₂ := hz.sub_trans (y.sub_symm.mono (by linarith only [le, pos]))
  have both (x) (lt : x < strip b n) :=
    (g.meter.gauge v w (lt.le.trans le)).spatial.mp
      ⟨x₁.high (by gcongr), x₂.high (by gcongr)⟩
  exact ⟨.close fun x lt => (both x lt).1.price, .close fun x lt => (both x lt).2.price⟩

omit [Request] [Design] [Forecast] [Size] [Socket] g in
private theorem floor_eq {x k : K} (hk : IntK k) (hx : x-k ∈ Set.Ico (0:K) 1) :
    K.floor x = k := by
  refine le_antisymm ?_ (hk.le_floor_iff.mpr (sub_nonneg.mp hx.1))
  by_contra! h
  linarith only [hx.2, (hk.add_one_le (.floor x) h).trans (K.floor_le x)]

omit [Request] [Design] [Forecast] [Size] [Socket] g in
private theorem snap {x k r : K} (hk : IntK k) (hr : r ∈ Set.Icc (0.1:K) 0.9)
    (hx : High 0 (x - r - k)) : K.floor x = k := by
  have z : Low 0 (1/10:K) := by
    simpa only [map_div₀, map_one, map_ofNat] using (ExactPrice.real (by norm_num : (1:ℝ)/10 ≠ 0)).low
  have v := abs_lt.mp (hx.abs_lt z)
  rw [abs_of_pos (by norm_num : (0:K) < 1/10)] at v
  exact floor_eq hk ⟨by linarith only [hr.1, v], by linarith only [hr.2, v]⟩

private theorem periods : Low b.w (b.ann.a * (2*K.pi)) := by
  have lo : Low 0 (2*K.pi) := by
    simpa only [K.pi, map_mul, map_ofNat] using
      (ExactPrice.real (show 2*Real.pi ≠ 0 by positivity)).low
  have a := g.reg.a
  simpa using (a.inv.inv (inv_ne_zero a.pos.ne')).mul lo

private theorem pull {p : X} {t} (ht : Turn t)
    (hp : Price (b.d + strip b n) (p 3 - (o.a.y c + b.ann.a*t))) :
    (o.a.pull c p) 3 = p 3 - b.ann.a*t := by
  let k := -(t/(2*K.pi))
  let D := b.ann.a * (2*K.pi)
  have e : k * D = -(b.ann.a*t) := by
    have ne := K.pi_pos.ne'
    unfold k D
    field_simp
  have q : ((o.a.y c - p 3) / D + 1/2) - 1/2 - k =
      (o.a.y c + b.ann.a*t - p 3) / D := by
    have ne : D ≠ 0 := g.periods.ne_zero
    rw [add_sub_cancel_right, div_sub' ne, mul_comm D, e]
    ring
  have h : High 0 (((o.a.y c - p 3) / D + 1/2) - 1/2 - k) := by
    rw [q]
    exact (hp.sub_symm.div g.periods).high (by linarith only [g.cheap, g.prices.1])
  simp only [Atlas.pull, Pi.add_apply, Pi.single_eq_same]
  rw [snap (IntK.neg ht) (by constructor <;> norm_num) h, e, ← sub_eq_add_neg]

variable {d : PixelSite}
open Shield

private theorem spot {x} (hx : b.Lit x) (h : Age.Choke o.a n.date.val x) :
    b.Shutter (b.eye x) ∧ b.ann.pocketChart (b.eye x) = x ∧
      Age.Nail o.a n.date.val (b.eye x) := by
  have p : b.Shutter (b.eye x) ∧ b.ann.pocketChart (b.eye x) = x :=
    Classical.epsilon_spec hx
  exact ⟨p.1, p.2, (Age.choke_pocket g.reg
    (g.geom.aperture.wide (g.geom.aperture.shutter p.1))).mp (by rw [p.2]; exact h)⟩

private theorem here (hx : b.Lit d.2.2) (h : Age.Choke o.a n.date.val d.2.2)
    (hh : halo b (strip b n) (o.a.y c) d.2.2 ≠ 0) :
    let p := o.toJar.here c d
    b.Shutter p ∧ Age.Nail o.a n.date.val p ∧
    Price (b.d + strip b n) (p 3 - o.a.y c) := by
  intro p
  obtain ⟨s, e, d0, w⟩ := g.spot hx h
  rw [← e] at hh
  obtain ⟨t, ht, v⟩ := halo.support g.reg g.cheap s hh
  have r : p 2 = b.eye d.2.2 2 := by
    change o.a.pull c (b.eye d.2.2) 2 + 0 = _
    simp [Atlas.pull]
  have y : p 3 = b.eye d.2.2 3 + b.ann.a * (-t) := by
    rw [mul_neg, ← sub_eq_add_neg, ← g.pull ht v]
    exact add_zero _
  have ht' : Turn (-t) := by
    rw [Turn, neg_div]
    exact IntK.neg ht
  refine ⟨⟨y.symm ▸ s.ap.turn ht', r.symm ▸ s.depth, r.symm ▸ s.floor⟩,
    ⟨by rw [Atlas.day, r]; exact d0, y.symm ▸ w.turn ht'⟩, ?_⟩
  rw [y, mul_neg, ← sub_eq_add_neg, sub_right_comm, ← sub_add_eq_sub_sub]
  exact v

private theorem ap_book (ha : Age.Ap b (n.date.val + 0.1) (o.a.y c)) :
    Age.book o.a c n.job := by
  rw [g.job]
  exact ha.mono (by linarith only)

private theorem right {s : Session o.a} (hs : s.Eligible o.g n) :
    (s.pod (h := o.toJar) n).Right :=
  ⟨g.pos_date, Or.inl g.kind, hs.works, hs.booked, hs.ap, s.2.1.val.int, hs.cash⟩

theorem launch (hx : b.Lit d.2.2) (h : Age.Choke o.a n.date.val d.2.2)
    (wk : o.a.works c n.job)
    (hh : halo b (strip b n) (o.a.y c) d.2.2 ≠ 0)
    (hp : Price (beat b n) (o.toJar.beat d - o.a.pulse c n.job))
    {i : Coin b} (hi : 0 < cash i)
    (fee : Price (-b.dayT (n.date.val+0.2)) (cash i * b.cashUnit)) :
    let s := issue (a := o.a) (i, c)
    s.Eligible o.g n ∧ (s.pod (h := o.toJar) n).Reaches d := by
  intro s
  obtain ⟨sh, ⟨dy, a⟩, y⟩ := g.here (d := d) hx h hh
  have w := y.mono (le_add_of_nonneg_right g.prices.1.le)
  have ap := a.perturb g.pos w.sub_symm
  have bk := g.ap_book ap
  have win : o.toJar.here c d ∈ o.a.window c := ⟨sh.depth, w⟩
  have hs : s.Eligible o.g n :=
    ⟨⟨hi, fun _ => issue_parent _, fun hz => by rw [g.loom] at hz; cases hz⟩,
      wk, ap, bk, Budget.zero, fee⟩

  refine ⟨hs, (g.pin (g.right hs)).active_iff.mpr ?_⟩
  exact ⟨⟨hx, wk, bk, sh, win, hp⟩, g.node wk win dy y⟩

def time (o : Office b) (n : Node b.page) (c : o.a.Cell) (d : PixelSite) :=
  d.2.1 + o.toJar.yaw d.1 d.2.2 - o.a.pulse c n.job

theorem bill (hn : flash (beat b n) (KC.wave (time o n c d)) ≠ 0) :
    Price (beat b n) (o.toJar.beat d - o.a.pulse c n.job) := by
  obtain ⟨t, ht, v⟩ := flash.support hn
  have h := g.venue.pulse c n.job
  have e := snap ht (r := o.a.pulse c n.job)
    ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩ (v.high g.prices.2.1)
  rwa [Jar.beat, dial, e, sub_right_comm]

theorem coverage {x} (hx : b.Lit x) (h : Age.Choke o.a n.date.val x) :
    ∃ c, o.a.works c n.job ∧ halo b (strip b n) (o.a.y c) x = 1 := by
  obtain ⟨s, e, _, w⟩ := g.spot hx h
  have a := w.outer (le_trans (show (n.date.val:ℝ)+0.1 ≤ n.date.val+0.2 by linarith)
    g.latch.valid.last)
  obtain ⟨c, cp, _, t, ht, y⟩ := g.venue.cover
    (p := .loom n.date) ⟨g.pos_date.ne', rfl⟩
    (a.mono (mon_pos _).le (by norm_num))
  refine ⟨c, ?_, ?_⟩
  · rw [g.job]
    exact g.venue.loom cp
  · rw [← e]
    exact halo.one g.reg g.cheap s ht (y.high (add_lt_add_right g.prices.2.2.1 _))

def Called (o : Office b) (n : Node b.page) (t : Token o.a) (d : PixelSite) : Prop :=
  (issue t).Eligible o.g n ∧ Vault o d.2.2 ∧
    ((issue t).pod (h := o.toJar) n).Reaches d

theorem near {t : Token o.a} {f : Strip} (hf : ∀ x, f x ≠ 0 → Called o n t x)
    (hn : Nearby f d) : Called o n t d := by
  have h : ∃ᶠ y in nhdsZ d.2.2, Called o n t (d.1, d.2.1, y) :=
    Filter.Frequently.mono hn (fun _ => hf _)
  obtain ⟨_, hs, _⟩ := h.exists
  obtain ⟨_, ⟨_, v, r⟩, a, b⟩ := (h.and_eventually ((g.vault _).and (g.reaches (g.right hs) _))).exists
  exact ⟨hs, a.mp v, (b ..).mp r⟩

end Ground

end

/-!
## Angular masks and clock pulses
-/

section

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}
open Filter T.Glide
open scoped ZoomCalc.Tablet

namespace Ground

open Shield

variable (o : Office b) (n : Node b.page)

private def mark (x : X) (c : o.a.Cell) : K :=
  if o.a.works c n.job then halo b (strip b n) (o.a.y c) x else 0

private def tint (x : X) := Shield.slice (mark o n x)

private def ring (c : o.a.Cell) (d : PixelSite) :=
  flash (beat b n) (KC.wave (time o n c d))

private def wash (c : o.a.Cell) (d : PixelSite) : KC :=
  ((tint o n d.2.2 c * ring o n c d : K) : KC)

private def raw (f : Packet b.page) (t : Token o.a) (d : PixelSite) :=
  wash o n t.2 d • penny o f t.1 d

variable {o} {n} {f : Packet b.page} {c : o.a.Cell}
variable (g : Ground o n) (k : Deposit o n f)
include g

omit g [Socket] in
private theorem nn (x c) : 0 ≤ mark o n x c := by
  unfold mark; split
  · exact (halo.range ..).1
  · exact le_rfl

variable [Geo.Locate]

private theorem mark_lift : Lifts (Function.uncurry (mark o n)) :=
  (LiftsOn.id.snd.post (g.read.works.apply n.job)).if_then_else
    (((LiftsOn.id.snd.post g.read.y).pair LiftsOn.id.fst).post (halo.lifts g.reg _))
    (.const _)

private theorem mark_on (x) : Lifts (mark o n x) :=
  ((LiftsOn.const x).pair LiftsOn.id).post g.mark_lift

section
variable [GenericTheory]

private theorem wash_lift :
    LiftsOn (Function.uncurry (wash o n)) {z | b.Lit z.2.2.2} := by
  have t : Lifts (Function.uncurry (tint o n)) := Shield.slice.lifts g.mark_lift
  refine LiftsOn.ofK (LiftsOn.mul ((LiftsOn.id.snd.snd.snd.pair LiftsOn.id.fst).post t)
    (LiftsOn.post ?_ (flash.lifts (beat b n))))
  simp only [time, sub_eq_add_neg, KC.wave_add]
  exact (LiftsOn.id.snd.snd.fst.wave.mul
    (g.yaw.comp (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd) (fun _ hx => hx))).mul
      (LiftsOn.id.fst.post (g.read.pulse.apply n.job)).neg.wave

variable [IntegrationTheory]

private theorem wash_price (c d) : Price (-(beat b n)) (wash o n c d) := by
  have r := Shield.slice.range (g.mark_on d.2.2) (nn d.2.2) c
  have t : Price 0 (tint o n d.2.2 c) := Price.one.of_le r.1 r.2
  have v : Price (-(beat b n)) (ring o n c d) := flash.price g.prices.2.1 _
  simpa only [zero_add, wash] using (t.mul v).ofK

include k

private theorem raw_price {p} (hp : Price p f) :
    Price (-beat b n + (p-handle o)) (raw o n f) :=
  fun t d => (g.wash_price _ _).smul (k.price g.toBank hp t.1 d)

private theorem raw_lift :
    Lifts (Function.uncurry (raw o n f)) := by
  refine .matrix fun i j => ?_
  let Y := fun z : Token o.a × PixelSite => penny o f z.1.1 z.2 i j
  have l : Lifts Y := ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post (k.lift g.toBank)).entry i j
  refine local_scale l (g.wash_lift.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd) ?_)
    (fun _ _ => g.wash_price _ _)
  intro z hn
  have p : penny o f z.1.1 z.2 ≠ 0 := fun e => hn (congrArg (fun v => v i j) e)
  exact (k.good g.toBank p).2.1.1

end

section
omit [Geo.Locate]

private theorem raw_called {t d} (hn : raw o n f t d ≠ 0) (k : Deposit o n f) :
    Called o n t d := by
  obtain ⟨hw, hp⟩ := smul_ne_zero_iff.mp hn
  obtain ⟨h, v, i, e⟩ := k.good g.toBank hp
  have r : tint o n d.2.2 t.2 * ring o n t.2 d ≠ 0 :=
    fun z => hw (by rw [wash, z]; simp)

  have m : mark o n d.2.2 t.2 ≠ 0 :=
    fun z => left_ne_zero_of_mul r (by rw [tint, Shield.slice, z, zero_div])
  unfold mark at m
  split at m
  · rename_i wk
    obtain ⟨s, j⟩ := g.launch (d := d) v.1 h wk m (g.bill (right_ne_zero_of_mul r)) i e
    exact ⟨s, v, j⟩
  · exact (m rfl).elim

omit [Request] [Design] [Forecast] [Size] [Socket] g in
private theorem same_wave {x y} (h : IntK (x-y)) : KC.wave x = KC.wave y := by
  calc KC.wave x = KC.wave (x-y+y) := by rw [sub_add_cancel]
       _ = _ := by rw [KC.wave_add, h.wave_eq_one, one_mul]

omit [Socket] g in
private theorem loop {z} (hz : IntK z) (a θ x) :
    wash o n c (a, θ+z, x) = wash o n c (a, θ, x) := by
  unfold wash ring time
  dsimp only
  rw [same_wave (y := θ + o.yaw a x - o.a.pulse c n.job) (by simpa)]

private theorem north_eq (d z) : wash o n c (north d z) = wash o n c d := by
  unfold wash ring time
  rw [← (g.day.admission.sturdy.shift d z).1]; rfl

private theorem wash_move {a a' φ} (h : Dance b a a' φ) (θ x) (hx : b.Lit x) :
    wash o n c (a', θ, φ.pos x) = wash o n c (a, θ, x) := by
  have e : mark o n (φ.pos x) = mark o n x := by
    funext c
    unfold mark
    split
    · rcases h with ⟨_, rfl⟩|⟨_, rfl⟩
      · simp
      · rw [Sky.turn, Rotate.Iso.pos_az_eq]; exact halo.move g.reg _ _ _ _ _
    · rfl
  have w : KC.wave (time o n c (a, θ, x)) = KC.wave (time o n c (a', θ, φ.pos x)) :=
    same_wave (by simpa [time] using g.dance h hx)
  simp only [wash, tint, e, ring, w]

end

omit [Geo.Locate] in
private theorem hit {x} (hx : b.Lit x) (h : Age.Choke o.a n.date.val x) :
    ∃ c, mark o n x c = 1 := by
  obtain ⟨c, w, z⟩ := g.coverage hx h
  exact ⟨c, by rw [mark, ite_eq_left w, z]⟩

variable [GenericTheory] [IntegrationTheory]

section
variable [ArcTheory] [ElemTheory] {d : K → PixelSite}

private theorem tint_arc (hd : Pose o (wage n) d) {r} (hr : r ∈ delta)
    (hl : b.Lit (d r).2.2) (hc : Age.Choke o.a n.date.val (d r).2.2) :
    Arc (fun t => tint o n (d t).2.2 c) := by
  have h0 := g.day.lit hd hr zero_mem_delta hl
  obtain ⟨_, _, p, hp, _, _, e⟩ := hd
  have x (t) ht := (e t ht).2.1
  rw [x _ zero_mem_delta] at h0
  have m := g.probe hp h0
  refine Shield.slice.arc (g := fun t => mark o n (d t).2.2)
     (fun _ _ => g.mark_on _) (fun _ _ => nn _)
    ⟨r, hr, g.hit hl hc⟩ ?_ ?_ c
  · intro t ht u hu c
    rw [x t ht, x u hu]
    unfold mark
    split
    · exact halo.cmp g.reg g.cheap (m t ht).1 (m u hu).1
        ((m t ht).2.sub_trans (m u hu).2.sub_symm) _
    · simp

  · intro c
    unfold mark
    by_cases h : o.a.works c n.job
    · simp only [h, ite_true]
      exact (halo.arc g.reg g.cheap g.prices.1.le hp.arc (fun t ht => (m t ht).1)
        (fun t ht => (m t ht).2) _).congr fun t ht => by rw [x t ht]
    · simp only [h, ite_false]
      exact .const _

omit [ArcTheory] [GenericTheory] [IntegrationTheory] [Geo.Locate] in
private theorem ring_arc (hd : Pose o (wage n) d) :
    Arc (fun t => ring o n c (d t)) := by
  obtain ⟨_, ξ, _, _, a, p, e⟩ := hd
  let z := fun t => ξ t - o.a.pulse c n.job
  have m (t) (ht : t ∈ delta) : High (beat b n) (z t - z 0) := by
    simpa [z] using (mem_disc.mp (p ht)).mono g.prices.2.2.2.2
  have w := orbit.arc (c := 1) (p := 0) ExactPrice.one.low (g := z) (a.sub (.const _))
    (fun t ht => (m t ht).price.mono g.prices.2.1.le)
  refine (flash.arc w (fun t ht => orbit.high (m t ht))).congr fun t ht => ?_
  have i : IntK (time o n c (d t) - z t) := by
    unfold time z
    rw [sub_sub_sub_cancel_right, ← sub_sub_eq_add_sub]
    exact (e t ht).2.2
  simp [ring, orbit, same_wave i]

variable [FourierTheory]
include k

private theorem raw_thin (t : Token o.a) (i j) :
    Thin o (wage n) (fun d => raw o n f t d i j) := by
  have r := (k.single g.toBank t.1).thin i j
  refine ⟨fun hn => r.light (right_ne_zero_of_mul hn),
    (((LiftsOn.const t).pair LiftsOn.id).post (g.raw_lift k)).entry i j,
    fun a θ x z hz => congrArg₂ (·*·) (loop hz ..) (r.loop a θ x z hz), ?_⟩
  intro d hd
  by_cases h : ∃ u ∈ delta, penny o f t.1 (d u) ≠ 0
  · obtain ⟨_, hu, h⟩ := h
    obtain ⟨x, v, _⟩ := k.good g.toBank h
    exact (((g.tint_arc hd hu v.1 x).mul (g.ring_arc hd)).ofK).mul (r.arc hd)
  · push Not at h
    exact (Arc.const 0).congr fun u hu => by rw [raw, h u hu, smul_zero]; rfl

private theorem raw_single (t : Token o.a) :
    Single o (wage n) (note t.1) (raw o n f t) := by
  have r := k.single g.toBank t.1
  refine ⟨g.raw_thin k t, fun d => (r.sym d).smul _, ?_, ?_⟩
  · intro a a' φ h θ x
    rw [raw, r.move h, raw, Rotate.Iso.mat_smul]
    by_cases z : penny o f t.1 (a, θ, x) = 0
    · simp [z]
    · rw [g.wash_move h θ x (k.good g.toBank z).2.1.1]
  · intro d s
    rw [raw, g.north_eq, r.shift, smul_comm]; rfl

end

omit g [Geo.Locate] [GenericTheory] in
private theorem marginal {m : Menu} (f : K → K) (l : Lifts f) :
    (∫ᶻ w : Spool m, f (chi w) ∂unitZ) = integralZ unitZ f := by
  rw [← unitZ_reindex pack_reindex]
  · have e : (fun z : Label m × K => f (chi (pack z))) = fun z => f z.2 :=
      funext fun _ => congrArg _ (chi_enc ..)
    rw [e, unitZ_prod (LiftsOn.id.snd.post l)]
    exact unitZ_const (integralZ unitZ f)
  · exact (LiftsOn.id.apply _).post l

omit [Geo.Locate] [GenericTheory] in
private theorem ring_unit (c a x) :
    (∫ᶻ w : Spool b.page, ring o n c (a, chi w, x) ∂unitZ) = 1 := by
  simp only [ring, time, add_sub_assoc]
  exact (marginal _ (((LiftsOn.id.add (.const _)).wave).post (flash.lifts _))).trans
    (flash.unit g.prices.2.1 _)

omit [Geo.Locate] [GenericTheory] in
private theorem mean (t a y) :
    center (send b.page (raw o n f t)) a y = tint o n y.2 t.2 • penny o f t.1 (Killing.pin (m := b.page) (a, y)) := by
  have eq (w) : send b.page (raw o n f t) a (w, y.2) =
      (tint o n y.2 t.2 * ring o n t.2 (a, chi w, y.2)) • penny o f t.1 (Killing.pin (m := b.page) (a, y)) :=
    algebraMap_smul KC _ _
  rw [center, inert, Clock.mean, funext eq, integralZ_smul_const, integralZ_const_mul, g.ring_unit, mul_one]

include k

private theorem spread (i) :
    packetSum (fun c => center (send b.page (raw o n f (i, c)))) = cents o f i := by
  rw [← k.send_penny g.toBank i]
  funext a y
  simp only [packetSum, g.mean, integralZ_smul_const]
  rw [send]
  by_cases h : penny o f i (Killing.pin (m := b.page) (a, y)) = 0
  · rw [h, smul_zero]
  obtain ⟨x, v, _⟩ := k.good g.toBank h
  have e : integralZ (tabZ _) (tint o n y.2) = 1 :=
    Shield.slice.unit (g.mark_on _) (nn _) (g.hit v.1 x)
  rw [e, one_smul]

theorem load [ArcTheory] [ElemTheory] [FourierTheory] {p} (hp : Price p f) :
    ∃ h, Load o n f (-beat b n + (p-handle o)) h :=
  ⟨_, g.raw_price k hp, g.raw_lift k, g.raw_single k,
    fun hn => g.near (fun _ hw => g.raw_called hw k) hn,
    g.spread k⟩

end Ground

end

/-!
## From admission to day packet calculus
-/

section

variable [Request] [Design] [Forecast] [E.Size] [Zoom] {b : Book}

open T.Glide

/-- Aperture and prices for deriving some of the geometric prerequisites,
including the motion properties and (with a passing battery)
the `Bench.Good` certificate. -/
structure Costume (o : Office b) (n : Node b.page) : Prop where
  aperture : b.Aperture
  reg : b.ann.Regular b.w
  width : b.w = Book.fare b.yr
  admission : (play o (wage n)).Admission
  valid : (wage n).Valid b
  wide : 500*b.w ≤ o.wide

namespace Costume

variable {o : Office b} {n : Node b.page} (h : Costume o n)

include h

private theorem margins : Focus.Margins b := Focus.margins h.width h.reg

theorem spin : (bench o).Spins := by
  rintro i ⟨t, z, rfl⟩ x
  have e : (Rotate.Iso.az t z).pos x = AxK.shiftT t (AxK.rot z x) := by
    rw [Rotate.Iso.pos_az]
    ext j; fin_cases j <;> rfl
  change b.Lit _ ↔ b.Lit x
  rw [e, h.aperture.lit_iff, h.aperture.lit_iff, Dial.admit_shift h.reg,
      Ann.level, h.reg.pitch_time, h.reg.pitch_rot]
  rfl

theorem cheap : 510*b.w ≤ b.d := by rw [h.width, Book.fare]; eprice [b.yr.pos]

omit [Request] [Design] [Forecast] [Size] h in
private theorem wrap (x : K) : ∃ t, Turn t ∧ |x + t| ≤ 100 := by
  have pos : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos
  have bound : K.pi ≤ 4 := by
    simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
  obtain ⟨n, hn, lo, hi⟩ := IntK.exists_floor (x / (2*K.pi))
  refine ⟨-(n * (2*K.pi)), ?_, ?_⟩
  · rw [Turn, neg_div, mul_div_cancel_right₀ _ pos.ne']
    exact hn.neg
  · rw [abs_le]
    constructor <;> linarith only [(le_div_iff₀ pos).mp lo, (div_lt_iff₀ pos).mp hi, bound]

private theorem range {x} (hx : b.Lit x) :
    ∃ p, b.Shutter p ∧ b.ann.pocketChart p = x ∧ |p 3 / b.ann.a| ≤ 100 := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨t, ht, ht'⟩ := wrap (u 3 / b.ann.a)
  let p : X := ![u 0, u 1, u 2, u 3+b.ann.a*t]
  have hp : b.Shutter p := ⟨hu.ap.turn ht, hu.depth, hu.floor⟩
  have eq : p 3 / b.ann.a = u 3 / b.ann.a + t := by
    simp [p, add_div, h.reg.a.pos.ne']
  have peer : Geo.Peer b.ann p u := ⟨rfl, by rw [sub_div, eq, add_sub_cancel_left]; exact ht⟩
  exact ⟨p, hp, peer.chart h.reg (h.margins.band' hu) rfl rfl, eq.symm ▸ ht'⟩

theorem good [ArcTheory] [PocketTheory] [Cal.ZoomTheory] [EE.Theory] [Touch.Battery] [Power]
    (test : Touch.Ready Touch.Battery.tests b.ann b.lam b.mz b.w) : (bench o).Good where
  reg := h.reg
  sub _ hx := h.margins.tube (h.margins.lit_level hx)
  wide {x} hx y hy := by
    apply (h.admission.sturdy.wide (d := (0, 0, x)) (d' := (0, 0, y)) hx ?_).lit.mp hx
    simp only [high_prod_iff, Prod.fst_sub, Prod.snd_sub, sub_self]
    exact ⟨.zero, .zero, hy⟩
  pay := h.wide
  low := by
    rintro η x ⟨z, hz, ne, rfl⟩ hx
    obtain ⟨p, hp, rfl, hu⟩ := h.range hx
    rw [mul_comm z, ← Focus.back p]
    refine latch_low (u := Focus.cross p) h.reg test ?_ (h.margins.band' (p := p) hp) _ _ ne hz
    exact ⟨rfl, rfl, hp.depth.high (by linarith only [h.margins.sec, h.cheap]),
      hp.ap.pocket_of_one_le h.reg (mon_pos _).le (by norm_num), hu⟩

local notation "s" => play o (wage n)

private theorem rates : 510*b.w ≤ (s).time ∧ 0 ≤ (s).x ∧ strip b n ≤ (s).x := by
  have pos : 0 < b.f := by eprice [b.yr.pos]
  have t := Book.dayT_range pos h.valid.range
  have x := Book.dayX_range pos h.valid.range
  have y := Book.py_range pos h.valid.range
  refine ⟨le_trans ?_ t.1, le_trans ?_ x.1, y.2.trans (le_trans ?_ x.1)⟩
  · rw [h.width, Book.fare]
    eprice [b.yr.pos]
  · eprice [pos]
  · eprice [pos]

variable {v : K → Air} {p : K → X}

open G.Wx

private theorem along (hp : Probe b.ann (s).day v p) (lit : b.Lit (b.ann.pocketChart (p 0))) :
    ∀ t ∈ delta, b.Shutter (p t) ∧ High (510*b.w) (p t - p 0) := by
  have base := h.margins.band (p := p 0) (Focus.field_price hp.zone)
  have d := h.margins.lit_level lit
  rw [Door.level_chart h.reg base] at d
  intro t ht
  have k := kappa_of_price b.yr d
  have angle : High (b.d + (s).x) (p t 3 - p 0 3) := hp.move ht 3
  have depth : High (2*b.d) (p t 2 - p 0 2) :=
    (hp.move ht 2).mono (by
      change _ ≤ b.d + (s).x + kappa b.yr (p 0 2) / 2
      rw [k]
      change _ ≤ _ + 2 * b.d / 2
      linarith only [h.rates.2.1])
  have d' := depth.price.add d
  rw [sub_add_cancel] at d'
  have orifice : p t ∈ b.orifice := d'.high (by linarith only [h.margins.d_pos])
  constructor
  · exact (h.aperture.lit orifice).mp
      ((h.admission.sturdy.pose ((s).zoomPose_day (v := v) (ξ := fun _ => 0)
        (p := p) ⟨hp, .const _, fun _ => by simp [High.zero]⟩) zero_mem_delta ht lit).lit.mp lit)
  · apply high_pi_iff.mpr
    intro i; fin_cases i
    · exact (hp.move ht 0).mono h.rates.1

    · exact (hp.move ht 1).mono h.rates.1
    · exact depth.mono (by linarith only [h.cheap, h.margins.d_pos])
    · exact angle.mono (h.cheap.trans (le_add_of_nonneg_right h.rates.2.1))

theorem probe (hp : Probe b.ann (s).day v p) (lit : b.Lit (b.ann.pocketChart (p 0))) :
    ∀ t ∈ delta, b.Shutter (p t) ∧ High (b.d + strip b n) (p t 3 - p 0 3) :=
  fun _ ht => ⟨(h.along hp lit _ ht).1, (hp.move ht 3).mono (add_le_add_right h.rates.2.2 _)⟩

theorem pose [ArcTheory] {d} (hp : Pose o (wage n) d) (lit : b.Lit (d 0).2.2) :
    Arc (fun t => (d t).2.2) ∧ Set.MapsTo (fun t => (d t).2.2) delta (disc (500*b.w) (d 0).2.2) := by
  obtain ⟨v, _, p, g, _, _, eq⟩ := hp
  rw [(eq 0 zero_mem_delta).2.1] at lit ⊢
  have along := h.along g lit
  have band := h.aperture.wide (h.aperture.shutter (along _ zero_mem_delta).1)
  have rate := Geo.Spring.chart h.reg
  have le : 3*b.w ≤ 510*b.w := by linarith only [h.margins.sec]
  refine ⟨(rate.hol _ band g.arc (fun _ ht => ((along _ ht).2.mono le))).congr
    (fun _ ht => (eq _ ht).2.1.symm), fun t ht => ?_⟩
  dsimp only
  rw [(eq _ ht).2.1]
  exact (rate.high_diff band (along _ ht).2 le).mono (by linarith only [h.margins.sec])

end Costume

end

/-! ## Yaw under dance -/

section

open T.Glide

variable [Request] [Design] [Forecast] [Zoom] {b : Book}
variable (reg : b.ann.Regular b.w)
  {j : Jar b} (geom : j.Geometry) (ven : j.a.Venue)

include reg in
private theorem fly (v : Air) {p} (hp : p ∈ b.ann.pocketBand) :
    b.ann.pocketChart (b.fly v p) = (Sky.turn v).pos (b.ann.pocketChart p) := by
  rw [Book.fly, Geo.Spring.slide_chart reg hp, Geo.wheel,
    div_mul_cancel₀ _ reg.pocketUnit_pos.ne',
    div_mul_cancel₀ _ reg.red_pos.ne',
    div_mul_cancel₀ _ reg.pocketUnit_pos.ne',
    mul_div_cancel_right₀ _ (by norm_num : (3:K) ≠ 0)]
  rfl

include geom in
private theorem yaw {p q} (hp : b.Shutter p) (hq : b.Shutter q) {a a'}
    (h : IntK (j.a.lamp.χ (b.fly a p) - j.a.lamp.χ (b.fly a' q))) :
    IntK (j.yaw a (b.ann.pocketChart p) - j.yaw a' (b.ann.pocketChart q)) := by
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using
    ((geom.seating.yaw a hp).add h).sub (geom.seating.yaw a' hq)

include reg geom ven

/-- Yaw on the illuminated region only needs to be invariant modulo
integer turns. -/
theorem dance_yaw (ne : b.yr.time.inherited ≠ 0) {a a' φ} (h : Dance b a a' φ)
    {x} (hl : b.Lit x) :
    IntK (j.yaw a x - j.yaw a' (φ.pos x)) := by
  obtain ⟨p, hp, rfl⟩ := hl
  rcases h with ⟨beat, rfl⟩ | ⟨_, rfl⟩
  · simp only [Rotate.Iso.pos_ident]
    apply yaw geom hp hp
    rw [Lamp.χ, Book.fly, ven.clear.slide_eq, Lamp.χ, Book.fly,
      ven.clear.slide_eq, ← mul_sub, add_sub_add_left_eq_sub, ← sub_div, ← sub_div]
    have fast := Round.fast beat.round
    refine Eq.mp (congrArg IntK ?_) (ven.time.mul fast)
    unfold Book.timeUnit
    rw [Pi.sub_apply]
    have nz := K.pi_pos.ne'
    field_simp

  · let q := b.fly (a-a') p
    have d : q 2 = p 2 := add_zero _
    have y : q 3 = p 3 := add_zero _
    have hq : b.Shutter q := ⟨by rw [y]; exact hp.ap,
      by rw [d]; exact hp.depth, by rw [d]; exact hp.floor⟩
    have e : b.fly a' q = b.fly a p := by
      ext i
      simp only [q, Book.fly, slide, Pi.sub_apply, add_assoc, sub_mul, sub_div, Pi.add_apply]
      fin_cases i <;> simp
    rw [← fly reg _ (geom.aperture.wide (geom.aperture.shutter hp))]
    apply yaw geom hp hq
    rw [e, sub_self]
    exact .zero

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

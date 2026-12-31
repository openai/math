module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Actual marks

Cj/Ck and Vd. Face comparison, marks, sparks, order.

* `Marquee`: context package.
* `Coat`: a sealed clean page plus nearby actual face. Together
  they show that passages observed in actual ribbons on actual
  travel are as good as observations in clean geometry. We can
  mint these foils (`Golden`) from any mark copy (`Coupon`) in
  any era. In particular, we can use the corresponding reference
  sight as a slide for any beam aligned to an actual stamp.
* Thus we can read off the tail/head keys (bridges) where that
  travel clips a mark coupon. Consequences:
  - Only one cord possible on a short journey.
  - Non-red at logic source; `Plug` travel determines a common
    bank.
  - Every pin license has an actual bridge shadow beyond the pin,
    and unless red, also before it. Thus bounds on endpoint prices
    (`Entry`); permit order (`TicketOrder`).
* `exclusive`: uniform short exclusivity for links, with
  sufficiently small standard gap from their stamps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.LocalTactic Ultra.LocalTools Ultra.UPar
open Ultra Param Code Set Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)

local notation "ly" => Budget.level YY

open scoped FastInstances

attribute [local instance] makeBadges
open scoped CabinActual

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons]

class Marquee : Prop where
  year : CabinActual
  built : BuiltOK
  colors : ColorsOK
  ribbons : RibbonsOK
  center : Ev (∀ x ∈ circuit.sockets, (Colors.face generic x 0).center = sky.p.event x.cord)
  tails : TailAPI

theorem makeMarquee [CabinActual] [BuiltOK] [ColorsOK] [RibbonsOK]
    [Imprint] [TailAPI] : Marquee where
  year := inferInstance
  built := inferInstance
  colors := inferInstance
  ribbons := inferInstance
  center := Imprint.center
  tails := inferInstance

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeMarquee

end

namespace Marquee
attribute [scoped instance] year built colors ribbons tails
end Marquee

open scoped Marquee

/-! ## Face comparison -/

variable {a z : Hy Face} {d : Dust} {s t u v l r k : Hy ℝ}

lemma jet_grad {n : ℕ} {φ : Hy (V n → ℝ)} {b : Budget} {j : Hy ℕ} {x : Hy (V n)}
    (h : JetAt b (j+1) k φ x) :
    JetAt b j k (grad φ) x :=
  .pi fun _ => h.pd _

section
variable {x y : Hy (V 4)}

namespace Slope
variable (h : SharpFace a)
include h

lemma jet : OnPatch YY a.center (fun x => JetAt ly 1 1 a.slope x) :=
  h.phase.mono fun _ g => jet_grad (g.of_le (by upar))

lemma diff (p : Close .fine x a.center) : Ev (DifferentiableAt ℝ a.phase x) :=
  ((h.phase.halo p).of_le FacePatch.one_le_J).cd.mono fun k => k.differentiableAt (by simp)

lemma size (p : Close .fine x a.center) : ‖a.slope x‖ ≐[ly] 1 :=
  ⟨((jet h).halo p).val,
    (Shaft.size h p).2.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le _)))⟩

lemma close (p : Close .fine x a.center) (g : Close d x y) :
    Close d (a.slope x) (a.slope y) :=
  g.image p _ (.of_forall rfl) (.of_forall rfl) (jet h)

lemma phase (p : Close .fine x a.center) (g : Close d x y) :
    Close d (a.phase x) (a.phase y) :=
  g.image p _ (.of_forall rfl) (.of_forall rfl)
    (h.phase.mono fun _ k => k.of_le FacePatch.one_le_J)

end Slope

variable [Scale]

/-- Soft face and nearby sharp version. -/
structure Veneer (a z : Hy Face) : Prop where
  ok : Scale.Ok
  soft : SoftFace a
  sharp : SharpFace z
  near : NearFace a z (3*A)

@[local_rule] lemma locVeneer : local_pred% YY Veneer := by
  local_fields; show_local

namespace Veneer
variable (h : Veneer a z)
include h

lemma close : Close .fine a.center z.center :=
  h.near.center_small (h.ok.strict_rpow (by upar) (by upar))

lemma center (m : Flash k) : Close m.dust a.center z.center :=
  m.ink h.near.center

lemma slope (m : Flash k) (p : Close .fine x a.center) :
    Close m.dust (a.slope x) (z.slope x) := by
  have g := h.near.phase.halo p
  refine (m.ink (jet_grad (j := 0) (g.of_le (by upar))).val).congr ?_
  filter_upwards [Slope.diff h.soft.sharp p, Slope.diff h.sharp (p.trans h.close)] with _ d e
  exact congrArg _ (funext fun _ => pd_sub d e)

lemma phase (m : Flash k) (p : Close .fine x a.center) :
    Close m.dust (a.phase x) (z.phase x) :=
  m.ink (h.near.phase.halo p).val

lemma like : Like .fine a.stamp.k z.stamp.k := by
  have p := h.slope (flash h.ok 0.1 (by norm_num) (by norm_num)) (.refl _)
  exact Like.of_close (Slope.size h.soft.sharp (.refl _)).2
    (p.fine.trans (Slope.close h.sharp h.close h.close))

lemma glint : Glint .fine a.stamp z.stamp :=
  .mk h.close h.like.dirErr.axisErr

end Veneer
end

lemma Like.fine {E : Type*} [NormedAddCommGroup E] {x y : Hy E}
    (h : Like d x y) : Like .fine x y :=
  ⟨h.1, h.2.tiny⟩

/-! ## Foils -/

structure Foil where
  page : Page
  face : Face
  deriving Inhabited

def Foil.time (a : Foil) := a.face.center 0
abbrev Foil.still (a : Foil) := a.page.still
abbrev Foil.clean (a : Foil) := a.page.face

variable {e : End} {τ : Hy Trial} {n m : Hy Node} {p : Hy Foil}
  {f : Hy Track} {i j : Hy ℤ}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Scope] [Stone] [Scale]

structure Coat (e : End) (τ : Hy Trial) (n : Hy Node) (p : Hy Foil) : Prop where
  sealed : Seal e τ n p.page
  veneer : Veneer p.face p.clean

@[local_rule] lemma locCoat (e : End) : local_pred% YY (Coat e) := by
  local_fields; show_local

namespace Coat
variable (h : Coat e τ n p)
include h

lemma optic : Optic (wind τ) p.clean :=
  have ⟨_, s, a, g⟩ := h.sealed.read.optical
  ⟨_, s, a.and g⟩

lemma glyph_ok : Ev ((glyph p.clean).Ok p.page.time) := by
  apply (Shaft.nz h.veneer.sharp (.refl _)).and
  filter_upwards [h.sealed.read.within, h.sealed.read.center] with _ g c
  have w : p.clean.center ∈ tube 0.1282 := c ▸ Through.finish g
  exact le_of_lt (lt_trans (b := (0.1282 : ℝ)) w (by norm_num))

end Coat
end

namespace Coat
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual] [Scale]
variable (h : Coat e τ n p)
include h

lemma stamp_like (c : Era p.page.time τ) :
    Like .fine ((glyph p.clean).beam g₀ p.page.time).k p.face.stamp.k :=
  have k := (c.meets.cov (.refl _) h.glyph_ok.left).fine
  (k.trans (.of_eq k.ne (stamp h.optic c.cabin.medium |>.mono (congrArg Beam.k)))).trans
    h.veneer.like.symm

lemma slide (c : Era p.time τ) :
    Slide p.still.anchor (p.still.sight e) p.face.stamp :=
  have d := c.shift h.veneer.close.time.brief
  ((d.view_iff h.glyph_ok).mp h.sealed.shows).hit
    (.mk (h.veneer.close.trans (.of_eq (.of_forall (tx_sp _).symm)))
      (h.stamp_like d).symm.dirErr.axisErr)

lemma touch (c : Era t τ) (k : Ev (f.Ok t)) (v : Shows e p.still t f) :
    Touch f t p.face := by
  have y := h.sealed.show_iff.mp v
  obtain ⟨q, a, g⟩ := y.alike k.left h.glyph_ok.left
  have d := c.shift y.time.brief
  have like := (g.cov c.air (.refl _) y.time).trans (h.stamp_like d)
  refine ⟨((c.view_iff k).mp v).join (h.slide (d.shift h.veneer.close.time.symm.brief)),
    like.dirErr.congr ?_⟩
  filter_upwards [a] with _ p
  rw [cov_rescale _ _ _ _ p.le, dirErr_smul p]; rfl

end Coat

/-! ## Coupons -/

/-- Specific socket/echo (spark half, gate arm, etc.). -/
structure Coupon where
  socket : Socket
  echo : ℤ
  deriving Inhabited

namespace Coupon
variable [UIdx]

abbrev cord (x : Coupon) := x.socket.cord

variable [Ribbons]
def face (x : Coupon) := Ribbons.cut x.socket x.echo
abbrev stamp (x : Coupon) := x.face.stamp
abbrev time (x : Coupon) := x.face.center 0

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]
abbrev sight (x : Coupon) := motif x.cord
end Coupon

variable {x y : Hy Coupon} {b : Hy Beam} {w : Hy Sight}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

/-- Valid socket of the named bridge on this end. -/
abbrev Backed (e : End) (n : Hy Node) (x : Hy Coupon) := hasSocket n e x.socket

/-- The track shows the motif there. -/
abbrev Clips (x : Hy Coupon) (t : Hy ℝ) (f : Hy Track) := View t f x.echo x.sight

variable [Scope] [Colors] [Ribbons] [Scale]

/-- Foil witnessing this coupon. -/
structure Golden (e : End) (τ : Hy Trial) (n : Hy Node) (x : Hy Coupon)
    (p : Hy Foil) : Prop where
  coat : Coat e τ n p
  mint : Mint e τ n x.socket x.echo p.page
  face : Ev (p.face = x.face)

@[local_rule] lemma locGolden (e : End) : local_pred% YY (Golden e) := by
  local_fields; show_local
end

section
variable [Cal.Device]

lemma View.swap (h : View t f i w) {z : Hy Sight}
    (a : Ev (i = j)) (b : Ev (w = z)) : View t f j z := by
  uswap h
  exact filter_all _ => by rw [¡a, ¡b]
end

lemma Touch.face [Clock] [Drum] (h : Touch f t a) (k : Ev (a = z)) : Touch f t z := by
  uswap h; exact k.mono (by intros; congr!)

lemma Brief.of_eq (h : Ev (s = t)) : Brief s t :=
  (Close.of_eq (d := .fine) h).brief

lemma Brief.near [Scale] (h : Brief s t) (ok : Scale.Ok) : NearTime s t :=
  .of_lim ok h.lim

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

lemma Slide.swap (h : Slide i w b) {z : Hy Sight} {b' : Hy Beam}
    (a : Ev (i = j)) (e : Ev (w = z)) (k : Ev (b = b')) :
    Slide j z b' :=
  ⟨h.std.congr e, filter_all _ => by rw [← ¡e]; exact ¡(h.ok),
    ((Glint.of_eq k).symm.trans h.glint).trans
      (.of_eq (filter_all _ => by rw [¡a, ¡e]))⟩

lemma Clips.brief (h : Clips x t f) : Brief (cal.time x.echo) t := h.lim

variable [Scope] [Colors] [Ribbons] [Scale]

lemma Golden.shows (h : Golden e τ n x p) :
    Clips x t f ↔ Shows e p.still t f :=
  ⟨fun k => k.swap (h.mint.anchor.mono Eq.symm) (h.mint.motif.mono Eq.symm),
    fun k => View.swap k h.mint.anchor h.mint.motif⟩
end

lemma Backed.cord [Built] (h : Backed e n x) : Ev (x.cord ∈ circuit.cords) :=
  h.use.mono circuit.mem_sockets.mp

namespace Backed
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee]
variable (h : Backed e n x)
include h

lemma key : Ev (x.sight.key sky e = some n) := by
  filter_upwards [h, Ceiling.dome, h.node] with _ h d m
  rw [d.firm.key_iff]
  refine ⟨m, ?_⟩
  obtain ⟨_, _, g⟩ := d.marks
  rw [← h.2.1, ← h.2.2]
  exact (g.marks.socket _ h.1).toEndsAt

lemma tag (z : Clips x t f) : Tag e t f (some n) := (z.tag e).congr h.key

lemma cycle : Ev (cal.cycle x.time = x.echo) := by
  filter_upwards [RibbonsOK.timing.time_face, h.use] with _ c a
  have k := c _ a x.echo
  exact cal.cycle_eq_iff.mpr ⟨k.1.le, k.2⟩

lemma brief : Brief (cal.time x.echo) x.time :=
  .trans (.of_eq (h.cycle.mono fun e => congrArg _ e.symm)) (cycle_brief x.time)

variable [Scale]

lemma cycle_iff : AliveCycle x.echo ↔ Alive x.time := by
  rw [cycle_time]
  exact ⟨fun a => ((era a).shift h.brief).alive, fun a => ((era a).shift h.brief.symm).alive⟩

lemma alive (c : AliveCycle x.echo) (g : Glint .fine b x.stamp) : Alive b.time :=
  ((era (h.cycle_iff.mp c)).shift g.symm.time.brief).alive

lemma golden (c : Era x.time τ) :
    ∃ p : Hy Foil, Golden e τ n x p := by
  obtain ⟨p, m⟩ := CabinAPI.mint c.live h x.echo
  have d := h.cycle_iff.mpr c.alive
  exact ⟨⟨p, x.face⟩, ⟨m.ok, c.ok, RibbonsOK.soft d h.use, m.ok.read.sharp,
    ((RibbonsOK.near_close d c.live (c.close (h.brief.symm.near c.ok)) h.use).mono
      (c.ok.rpow_le (by upar))).congr (.of_forall rfl) (m.face.mono Eq.symm)⟩,
    m, .of_forall rfl⟩

lemma slide (c : Alive x.time) : Slide x.echo x.sight x.stamp :=
  have ⟨_, m⟩ := h.golden (era c)
  (m.coat.slide ((era c).shift (.of_eq (m.face.mono fun e => congrArg (·.center 0) e.symm)))).swap
    m.mint.anchor m.mint.motif (m.face.mono (congrArg Face.stamp))

lemma clips (c : Alive t) (k : Ev (f.Ok t)) (g : Glint .fine (f.beam g₀ t) x.stamp) :
    Clips x t f :=
  ((era c).view_iff k).mpr ((h.slide ((era c).shift g.time.brief).alive).hit g)

lemma given (c : Era t τ) (z : Clips x t f) :
    ∃ p : Hy Foil, Golden e τ n x p :=
  h.golden (c.shift (z.brief.symm.trans h.brief))

lemma touch (c : Alive t) (k : Ev (f.Ok t)) (z : Clips x t f) :
    Touch f t x.face :=
  have ⟨_, m⟩ := h.given (era c) z
  (m.coat.touch (era c) k (m.shows.mp z)).face m.face

end Backed

/-! ## Journeys -/

section
variable [Cal.Device] [Annual] [Drum] [Scale]

structure Journey (τ : Hy Trial) (s t : Hy ℝ) (f : Hy Track) : Prop where
  left : Era s τ
  ride : Travels g₀ s t f

lemma Journey.same (c : Era t τ) (k : Ev (f.Ok t)) : Journey τ t t f := by
  refine ⟨c, ?_, NearTime.refl _, ?_⟩
  · simpa only [Follows, le_refl, true_and, Icc_self, mem_singleton_iff, forall_eq] using k
  · intro u v a b _
    apply Dust.Has.of_eq_zero (d := .snow)
    filter_upwards [a, b] with _ a b
    simp [le_antisymm a.2 a.1, le_antisymm b.2 b.1, Track.err, phaseErr, ray_self]

namespace Journey
variable [Cal.DeviceOK] (h : Journey τ s t f)
include h

lemma right : Era t τ := h.left.atTime h.ride.duration

lemma through (a : Ev (u ∈ Icc s t)) : Era u τ := h.left.atTime (h.ride.dur h.ride.left a)

omit [Cal.DeviceOK] in
lemma init (a : Ev (u ∈ Icc s t)) : Journey τ s u f := ⟨h.left, h.ride.initPart a⟩
lemma last (a : Ev (u ∈ Icc s t)) : Journey τ u t f := ⟨h.through a, h.ride.lastPart a⟩

lemma part (a : Ev (s ≤ u)) (b : Ev (u ≤ v)) (c : Ev (v ≤ t)) :
    Journey τ u v f :=
  (h.last (a.and (filter_all _ => (¡b).trans ¡c))).init (b.and c)

end Journey
end

lemma ev_chain {X : Type*} [Preorder X] {x y z : Hy X}
    (a : Ev (x ≤ y)) (b : Ev (y ≤ z)) : Ev (x ≤ z) :=
  filter_all _ => (¡a).trans ¡b

def stillTrack (w : Sight) : Track := fun _ => w.e

lemma Sight.Ok.still {w : Sight} (h : w.Ok) (t : ℝ) : (stillTrack w).Ok t := ⟨h.ne, h.rad⟩

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual] [Scale]

lemma Journey.floats (h : Journey τ s t f) : Floats s t f := h.left.floats h.ride
lemma Journey.clean (h : Journey τ s t f) : Travels (wind τ) s t f := h.left.clean h.ride

lemma Slide.realize (h : Slide i w b) (a : Alive b.time) :
    ∃ f : Hy Track, Ev (f.Ok b.time) ∧ Glint .fine (f.beam g₀ b.time) b :=
  have p : Epitome i w b.time w.e := ⟨h.time, .refl (h.std.map _), h.ok⟩
  ⟨stillTrack w, h.ok.mono (fun k => k.still _), (p.actual (era a)).join h⟩

lemma Slide.not_red (h : Slide i w b) (a : Alive b.time)
    (z : Ev (w.key sky e = some n)) : ¬ Horizon b := by
  obtain ⟨_, k, g⟩ := h.realize a
  intro m
  have tag := (((era a).view_iff k).mpr (h.hit g)).tag e
  have red := ((era a).red k).mp (transfer_horizon m g.symm (beam_nz _ k))
  exact ev_not.mp (.of_forall (by simp)) ((tag.congr z).eq (red.tag k e))
end

/-! ## Sparks and gates -/

def sparkLeft (p : Spark) : Coupon := ⟨.link p.link .unstable, p.echo⟩
def sparkRight (p : Spark) : Coupon := ⟨.link p.link .stable, p.echo⟩
def input (d : Terminal) (j : ℤ) : Coupon := ⟨.arm (.into d), j⟩
def output (g : Gate) (i : ℤ) : Coupon := ⟨.arm (.away g), i⟩

variable {P : Hy Spark} {G : Hy Gate} {T : Hy Terminal}

section
variable [Built]

abbrev Valid (P : Hy Spark) := Ev P.Valid

lemma Valid.left (h : Valid P) : Backed .unstable P.link.src (sparkLeft P) :=
  h.mono fun g => ⟨circuit.link_mem_sockets.mpr g, rfl, rfl⟩

lemma Valid.right (h : Valid P) : Backed .stable P.link.dst (sparkRight P) :=
  h.mono fun g => ⟨circuit.link_mem_sockets.mpr g, rfl, rfl⟩

lemma into (h : Ev (T ∈ circuit.terms)) (j : Hy ℤ) :
    Backed .unstable (circuit.tip T) (input T j) :=
  h.mono fun g => ⟨circuit.arm_mem_sockets.mpr (circuit.into_mem_arms.mpr g), rfl, rfl⟩

lemma away (h : Ev (G ∈ circuit.emitters)) (i : Hy ℤ) :
    Backed .stable G.start (output G i) :=
  h.mono fun g => ⟨circuit.arm_mem_sockets.mpr (circuit.away_mem_arms.mpr g), rfl, rfl⟩

variable [Cal.Device] [Scale]

lemma gates_in (T : Hy Terminal) (h : Stamp T.gate j) :
    Backed .unstable (circuit.tip T) (input T j) :=
  into (h.mem.mono circuit.mem_terms.mpr) _

lemma gates_out (h : StampOn .logic G i) : Backed .stable G.start (output G i) := by
  refine away ?_ i
  filter_upwards [h.mem, h.shelf] with _ m k
  exact circuit.mem_emitters.mpr ⟨m, fun e => by simp [Gate.shelf, e] at k⟩

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee] [Scale]

/-! ## Distinct marks cannot meet on short journeys -/

lemma Journey.distinct (h : Journey τ s t f) {e' : End}
    (X : Backed e n x) (Y : Backed e' m y) (c : Clips x s f) (d : Clips y t f) :
    Long s t ∨ Ev (x.cord = y.cord) := by
  rcases brief_or h.ride.le with g | z
  · right
    obtain ⟨_, k⟩ := h.floats.also c h.ride.right g
    have q := h.floats.join h.ride.left h.ride.right c k
    filter_upwards [q, k.echo d, Ceiling.dome, X.cord, Y.cord] with _ q e dome a b
    obtain ⟨_, _, z⟩ := dome.marks
    exact z.distinct _ a _ b (y.echo - x.echo)
      (e.1 ▸ q.through.lives)
      (e.1 ▸ q.dir.trans e.2)
  · left; exact z

lemma Journey.reaches (h : Journey τ s t f)
    (d : Long s t) (X : Head s f (some n)) (Y : Tail t f (some m)) :
    Ev (circuit.Reaches n m) :=
  h.floats.compare d X Y

lemma Journey.bank (h : Journey τ s t f)
    (d : Long s t) (X : Head s f (some n)) (Y : Tail t f (some m)) :
    Ev (n.bank = m.bank) :=
  filter_all _ => (¡(h.reaches d X Y)).bank ¡circuit_valid

/-! ### Plug witnesses -/

/-- Wire endpoints. -/
structure Plug (τ : Hy Trial) (s t : Hy ℝ) (f : Hy Track)
    (G : Hy Gate) (T : Hy Terminal) (i j : Hy ℤ) : Prop where
  source : StampOn .logic G i
  target : Stamp T.gate j
  journey : Journey τ s t f
  at_out : Clips (output G i) s f
  at_in : Clips (input T j) t f

lemma plug (X : StampOn .logic G i) (Y : Stamp T.gate j)
    (ride : Travels g₀ s t f) (here : Here s τ)
    (z : Glint .fine (f.beam g₀ s) (outFace G i).stamp)
    (w : Glint .fine (f.beam g₀ t) (inFace T.gate j T.slot).stamp) :
    Plug τ s t f G T i j :=
  have h : Journey τ s t f := ⟨⟨(gates_out X).alive (b := f.beam g₀ s) X.alive z, here⟩, ride⟩
  ⟨X, Y, h, (gates_out X).clips h.left.alive ride.ok_left z,
    (gates_in T Y).clips h.right.alive ride.ok_right w⟩

namespace Plug
variable (h : Plug τ s t f G T i j)
include h

section
omit [Cal.Program] [Scope] [Colors] [Ribbons] [Marquee]
lemma src : Backed .stable G.start (output G i) := gates_out h.source
lemma dst : Backed .unstable (circuit.tip T) (input T j) := gates_in T h.target
end

lemma long : Long s t :=
  (h.journey.distinct h.src h.dst h.at_out h.at_in).resolve_right
    (ev_not.mp (.of_forall (by intro _ e; cases e)))

lemma bank : Ev (G.outBank = T.gate.bank) :=
  h.journey.bank h.long (h.src.tag h.at_out) (h.dst.tag h.at_in)

lemma left : Touch f s (outFace G i) :=
  h.src.touch h.journey.left.alive h.journey.ride.ok_left h.at_out

lemma right : Touch f t (inFace T.gate j T.slot) :=
  h.dst.touch h.journey.right.alive h.journey.ride.ok_right h.at_in

end Plug

lemma apart (X : StampOn .logic G i) (Y : Stamp T.gate j) :
    ¬ Glint .fine (outFace G i).stamp (inFace T.gate j T.slot).stamp := by
  intro k
  have a := (gates_out X).cycle_iff.mp X.alive
  obtain ⟨_, v, g⟩ := ((gates_out X).slide a).realize a
  have w := plug (T := T) X Y (Journey.same (era a) v).ride (era a).here g (g.trans k)
  exact ev_not.mp (.of_forall (lt_irrefl _)) w.long.lt

lemma out_nonred (X : StampOn .logic G i) (z : Glint .fine b (outFace G i).stamp) :
    ¬ Horizon b :=
  have h := gates_out X
  ((h.slide (h.cycle_iff.mp X.alive)).hit z).not_red (h.alive X.alive z) h.key
end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee]

namespace Valid
variable (h : Valid P)
include h

lemma time_origin :
    Ev ((Colors.face generic (.link P.link .stable) 0).center 0 = (sparkRight P).sight.t) := by
  filter_upwards [Marquee.center, h.right.use] with _ k x
  exact congrFun (k _ x) 0

lemma time : Ev (P.time = (sparkRight P).sight.t + cal.time P.echo) := by
  filter_upwards [RibbonsOK.timing.time_link, h, h.time_origin] with _ k x e
  rw [← e]; exact k _ x _ _

lemma clean_time [Scale] (t : Trial.Live τ) (e : End) :
    Ev ((socketFace τ (.link P.link e) P.echo).center 0 = P.time) := by
  filter_upwards [(ColorsOK.good t.tiny).timing.time_link, h, h.time, h.time_origin]
    with _ k h q r
  rw [q, ← r]; exact k _ h _ _

lemma anchors : Brief (cal.time P.echo) P.time := h.right.brief

variable [Scale]

lemma badge (q : Era P.time τ) :
    (Ev P.Eligible → Slotted τ P.link.src) ∧
    (¬ Ev P.Eligible → τ.Q P.link.src.bank ≐[sub] 1) :=
  q.badge (h.anchors.symm.near q.ok)

end Valid

variable [Scale]

structure Snap (τ : Hy Trial) (f : Hy Track) (P : Hy Spark) : Prop where
  valid : Valid P
  right : Clips (sparkRight P) P.time f
  era : Era P.time τ
  ok : Ev (f.Ok P.time)

lemma Journey.snap (h : Journey τ s t f) (k : Ev (P.time ∈ Icc s t)) (g : Hits f P) :
    Snap τ f P :=
  have v : Valid P := g.1
  ⟨v, v.right.clips (h.through k).alive (h.ride.ok_in_span k) g.2, h.through k, h.ride.ok_in_span k⟩

namespace Snap
variable (h : Snap τ f P)
include h

omit [Cal.Program] [Scope] [Colors] [Drum] [Marquee] in
lemma left : Clips (sparkLeft P) P.time f := h.right
lemma near_face : Touch f P.time P.face := h.valid.right.touch h.era.alive h.ok h.right
lemma far_face : Touch f P.time (farFace P) := h.valid.left.touch h.era.alive h.ok h.left

lemma head : Head P.time f (some P.link.dst) := h.valid.right.tag h.right
lemma tail : Tail P.time f (some P.link.src) := h.valid.left.tag h.left

end Snap

lemma hit_bank (X : StampOn .logic G i) (q : Travels g₀ s t f)
    (g : Glint .fine (f.beam g₀ s) (outFace G i).stamp)
    (z : Hits f P) (m : Ev (P.time ≤ t)) (d : Long s P.time) :
    Ev (G.outBank = P.link.src.bank) :=
  have x := gates_out X
  have a := x.alive X.alive g
  have h : Journey _ s t f := ⟨era a, q⟩
  (h.init (d.le.and m)).bank d (x.tag (x.clips a q.ok_left g)) (h.snap (d.le.and m) z).tail
end

/-! ## Licensing -/

/-- Annotated pin itinerary. -/
structure Logbook where
  s : ℝ
  t : ℝ
  f : Track
  x : Spark
  p : Spark
  y : Spark
  deriving Inhabited

variable {w' : Hy Logbook}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Drum] [Ribbons] [Annual] [Scale]

structure Entry (τ : Hy Trial) (a v : Hy ℝ) (w : Hy Logbook) : Prop where
  journey : Journey τ w.s w.t w.f
  pin : Pin v w.s w.t w.f w.x w.p w.y
  flash : Flash a
  fast : FastBeat g₀ a w.s w.t w.f

lemma Entry.p_mem (h : Entry τ k v w') : Ev (w'.p.time ∈ Icc w'.s w'.t) :=
  h.pin.sp.le.and h.pin.pt.le

variable [Cal.DeviceOK]

lemma fire_log (c : Era b.time τ) (m : Flash k) (h : Fire k v b) :
    ∃ w : Hy Logbook, Entry τ k v w ∧ OnBeam k b (w.f.beam g₀ w.t) := by
  obtain ⟨s, t, f, q, g⟩ := h
  obtain ⟨x, p, y, d⟩ := pin q
  have r : Era t τ := c.shift (to_glint g m.ok m.low).time.brief
  exact ⟨⟨s, t, f, x, p, y⟩, ⟨⟨r.atTime (q.1.dur q.1.right q.1.left), q.1⟩, d, m, q.2.1⟩, g⟩

lemma catch_log (c : Era b.time τ) (m : Flash k) (h : Catch k v b) :
    ∃ w : Hy Logbook, Entry τ k v w ∧ OnBeam k b (w.f.beam g₀ w.s) := by
  obtain ⟨s, t, f, q, g⟩ := h
  obtain ⟨x, p, y, d⟩ := pin q
  have r : Era s τ := c.shift (to_glint g m.ok m.low).time.brief
  exact ⟨⟨s, t, f, x, p, y⟩, ⟨⟨r, q.1⟩, d, m, q.2.1⟩, g⟩

end

namespace Entry
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee] [Scale]
variable {W : Hy Logbook} (h : Entry τ k v W)
include h

lemma snap : Snap τ W.f W.p := h.journey.snap h.p_mem h.pin.hit

lemma tail : ∃ n : Hy Node, Tail W.t W.f (some n) :=
  have ⟨_, l⟩ := (h.journey.last h.p_mem).floats.spine h.pin.pt h.snap.head
  ⟨_, l.last⟩

lemma tail_price (r : Tail W.t W.f (some n)) :
    Ev (layout.before volts n ≤ v) := by
  have k := (h.journey.last h.p_mem).reaches h.pin.pt h.snap.head r
  filter_upwards [k, volts_valid, h.pin.cost, h.snap.valid] with _ k v e p
  rw [← e, Spark.voltsHere, layout.voltage_link volts p]
  exact layout.before_reaches v k

lemma head_price (r : Head W.s W.f (some n)) :
    Ev (v ≤ layout.after volts n) := by
  have k := (h.journey.init h.p_mem).reaches h.pin.sp r h.snap.tail
  filter_upwards [k, volts_valid, h.pin.cost] with _ k v e
  rw [← e]
  exact layout.after_reaches v k

lemma clear (g : Glint .fine b (W.f.beam g₀ W.t)) : ¬ Horizon b :=
  have ⟨_, t⟩ := h.tail
  have r := h.journey.ride
  fun k => h.journey.floats.not_red r.right t ((h.journey.right.red r.ok_right).mp
    (transfer_horizon k g (beam_nz _ r.ok_right)))

lemma head (g : OnBeam k b (W.f.beam g₀ W.s)) (nr : ¬ Horizon b) :
    ∃ n : Hy Node, Head W.s W.f (some n) :=
  have ⟨_, z⟩ := h.journey.floats.path_of h.pin.long fun r =>
    nr (transfer_horizon ((h.journey.left.red h.journey.ride.ok_left).mpr r)
      (to_glint g h.flash.ok h.flash.low).symm g.1)
  ⟨_, z.first⟩

end Entry

lemma openingFlash [Scale] (ok : Scale.Ok) : Flash 0.001 :=
  flash ok _ le_rfl (by norm_num)

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee]

lemma in_price [Scale] (T : Hy Terminal) (y : Stamp T.gate j) (h : Fire 0.001 v b)
    (g : Glint .fine b (inFace T.gate j T.slot).stamp) :
    Ev (volts.target T ≤ v) := by
  have z := gates_in T y
  have a := z.alive y.alive g
  obtain ⟨_, w, m⟩ := fire_log (era a) (openingFlash a.ok) h
  have d := w.tail_price (z.tag (z.clips w.journey.right.alive w.journey.ride.ok_right
    ((to_glint m a.ok w.flash.low).symm.trans g)))
  filter_upwards [BuiltOK.valid, d, y.mem, volts_valid] with _ k d y v
  rw [← k.after_tip volts (circuit.mem_terms.mpr y)]
  exact (layout.after_le v _).trans d

theorem makeTicketOrder : TicketOrder where
  not_red a h :=
    have ⟨_, k, g⟩ := fire_log (era a) (openingFlash a.ok) h
    k.clear (to_glint g a.ok k.flash.low)
  order a u v := by
    have m := openingFlash a.ok
    obtain ⟨_, l, g⟩ := fire_log (era a) m u
    obtain ⟨_, r, h⟩ := catch_log (era a) m v
    have k := to_glint g a.ok m.low
    obtain ⟨_, x⟩ := l.tail
    obtain ⟨_, y⟩ := r.head h (l.clear k)
    have b := (blur_glint l.journey.right.air (.refl _)
      l.journey.ride.ok_right.left r.journey.ride.ok_left.left).mpr
      (k.symm.trans (to_glint h a.ok m.low))
    have p := r.journey.floats.order r.pin.long (x.blur b) y
    filter_upwards [l.tail_price x, r.head_price y, p, volts_valid] with _ l r p k
    exact le_trans (le_trans r (layout.after_reaches k p)) ((layout.after_le k _).trans l)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeTicketOrder
end

/-! ## Exclusivity with uniform margins

We first run an internal test of uniqueness on joins in the
reference sky. Endpoints of these joins needn't be standard.
It's convenient to test proximity using actual gaps in one
fixed "pilot" cycle, so that the slide results give us a quick proof
on the halo. Spill to standard margin. This works in every other
cycle too, up to an infinitesimal shift of the margin, since for
standard sights it's equivalent (to infinitesimal error) to test
gap from the corresponding reference mark in a reference cycle.
-/

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Drum] [Ribbons] [UIdx]

abbrev linkSight (x : Link) := motif (.link x)

def Preview (i : ℤ) (r : ℝ) (x : Link) (w : Sight) :=
  x ∈ circuit.links ∧ w.Ok ∧ w.t = (linkSight x).t ∧
  Spark.gap ⟨x, i⟩ (stillTrack w) ≤ r

def Barrel (i : ℤ) (r : ℝ) :=
  ∀ {x y w z}, Preview i r x w → Preview i r y z → Sight.Join sky w z → x = y

end

lemma Dome.link_lives {d : Generic.Scene} (h : Dome d) {x : Link} (hx : x ∈ d.c.links) (t : ℝ) :
    d.p.followsTo d.g (.link x) t := by
  obtain ⟨_, _, m⟩ := h.marks
  rcases le_total (d.p.time (.link x)) t with k | k
  · exact (m.marks.socket (.link x .stable) (d.c.link_mem_sockets.mpr hx)).lives _ k
  · exact (m.marks.socket (.link x .unstable) (d.c.link_mem_sockets.mpr hx)).lives _ (neg_le_neg k)

lemma Bud.equal {E : Type*} [NormedAddCommGroup E] {x₀ y₀ x y : Hy E}
    (h : Bud x₀ x) (g : Bud y₀ y) (e : Ev (x = y)) : Ev (x₀ = y₀) :=
  ((h.limit.symm.trans (.of_eq e)).trans g.limit).eq h.std g.std

section

lemma Glint.delta {b' c c' : Hy Beam} (h : Glint d b b') (k : Glint d c c') :
    Close d (b.gap c) (b'.gap c') := by
  refine (h.val.add k.val).of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  rw [Real.norm_eq_abs]
  refine abs_le'.mpr ⟨?_, ?_⟩
  · linarith only [Beam.gap_triangle b b' c, Beam.gap_triangle b' c' c, Beam.gap_comm c c']
  · linarith only [Beam.gap_triangle b' b c', Beam.gap_triangle b c c', Beam.gap_comm b b']

variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Drum] [Ribbons]

def gap_ref [UIdx] (x : Link) (w : Sight) := (castBeam 0 w).gap (castBeam 0 (linkSight x))

lemma era_gap (a : Slide P.echo w (f.beam g₀ P.time))
    (h : Slide P.echo (linkSight P.link) P.face.stamp) :
    Close .fine (P.gap f) (gap_ref P.link w) := by
  refine (a.glint.delta h.glint).trans (.of_eq (.of_forall ?_))
  intro
  simp only [gap_ref, Beam.gap, castBeam, ← tx_sub, add_sub_add_right_eq_sub]

end

lemma spark_ext {p q : Spark} (h : p.link = q.link) (k : p.echo = q.echo) : p = q := by
  cases p; cases q
  congr

lemma Lamp.half (h : Lamp r) : Lamp (r/2) := ⟨h.1.map (·/2), h.2.mono half_pos⟩

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Marquee] [Scale]

lemma Valid.alive (h : Valid P) (a : Alive (cal.time P.echo)) : Alive P.time :=
  ((era a).shift h.anchors).alive

lemma Valid.slide_spark (h : Valid P) (a : Alive P.time) :
    Slide P.echo (linkSight P.link) P.face.stamp :=
  h.right.slide a

lemma preview_snap {X : Hy Link} (a : Alive (cal.time i)) (d : Dim r) (h : Ev (Preview i r X w)) :
    Bud (linkSight X).t w.t ∧ Bud (linkSight X).e w.e :=
  have u : Valid ⟨X, i⟩ := h.left
  have m := u.right.clips (u.alive a) (h.right.left.mono fun k => k.still _)
    (fun z => d.real (z.trans (.of_le (.of_forall (Beam.gap_nonneg ..)) h.right.right.right)))
  ⟨(NearStd.refl m.st).congr (h.right.right.left.mono Eq.symm),
    m.bud.2.congr (h.right.left.mono fun k => normed_eq k.unit)⟩

lemma pilot (a : Alive (cal.time i)) :
    ∃ r : Hy ℝ, Lamp r ∧ Ev (Barrel i r) := by
  apply lamp
  intro r d
  simp only [Barrel, ev_forall, ev_imp]
  intro x y v w p q j
  obtain ⟨u, e⟩ := preview_snap a d p
  obtain ⟨t, b⟩ := preview_snap a d q
  have l : Ev (sky.p.followsTo sky.g (.link x) (linkSight y).t) :=
    filter_all _ => (¡Ceiling.dome).link_lives ¡(p.left) _
  have z := (u.prod (e.prod t)).map (Sky.std.map fun d => inputs (pRay d.g))
    (l.mono fun l => (Lives.p_cd1 l).continuousAt)
  filter_upwards [Bud.equal z b (j.mono Sight.Join.dir), Ceiling.dome, l, p.left, q.left]
    with _ k dome lives x₀ y₀
  obtain ⟨_, _, m⟩ := dome.marks
  have h := m.distinct _ (circuit.link_mem_cords.mpr x₀) _ (circuit.link_mem_cords.mpr y₀) 0
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact Cord.link.inj (h lives k)

lemma Valid.sample (h : Valid P) (a : Alive P.time) (ok : Ev w.Ok) (z : Std YY w)
    (e : Ev (w.t = (linkSight P.link).t)) :
    Close .fine (P.gap (stillTrack w)) (gap_ref P.link w) :=
  have v : View P.time (stillTrack w) P.echo w := by
    refine ⟨z, (Close.of_eq (d := .fine) ?_).real, .of_eq (ok.mono fun g => normed_eq g.unit)⟩
    filter_upwards [e, h.time] with _ e k
    rw [k, e, Calendar.time, add_sub_cancel_right]
    rfl
  era_gap (((era a).view_iff (ok.mono fun g => g.still _)).mp v) (h.slide_spark a)

lemma preview (a : Alive (cal.time i)) (h : Valid P) (q : Journey τ s t f)
    (m : Ev (P.time ∈ Icc s t)) (l : Lamp r) (g : Ev (P.gap f ≤ r/2)) :
    ∃ w : Hy Sight, View P.time f P.echo w ∧ Ev (Preview i r P.link w) := by
  have ok := q.ride.ok_in_span m
  obtain ⟨w, v⟩ := exists_view ok h.anchors
  have stamp := h.slide_spark (q.through m).alive
  have u := era_gap (((q.through m).view_iff ok).mp v) stamp
  have e := Bud.equal v.bud.1 stamp.time (.of_forall rfl)
  have n : Valid ⟨P.link, i⟩ := h
  have b := n.sample (n.alive a) (v.ok ok) v.std e
  refine ⟨w, v, h.and ((v.ok ok).and (e.and ?_))⟩
  filter_upwards [g, (b.trans u.symm).lt l.half.1 l.half.2] with _ g k
  linarith only [k, g]

lemma exclusive :
    ∃ ε : Hy ℝ, Std YY ε ∧ Ev (0 < ε) ∧
      ∀ {s t : Hy ℝ} {f : Hy Track} {p q : Hy Spark},
        Alive s → Travels g₀ s t f →
        Ev (p.Valid ∧ q.Valid ∧ p.echo = q.echo ∧
          p.time ∈ Icc s t ∧ q.time ∈ Icc s t) →
        Ev (p.gap f ≤ ε ∧ q.gap f ≤ ε) → Ev (p = q) := by
  by_cases k : ∃ s : Hy ℝ, Alive s
  swap
  · exact ⟨1, .const _, .of_forall one_pos, fun a => (k ⟨_, a⟩).elim⟩
  obtain ⟨x, k⟩ := k
  have a := ((era k).shift (cycle_brief x).symm).alive
  obtain ⟨r, l, g⟩ := pilot a
  refine ⟨_, l.half.1, l.half.2, ?_⟩
  simp only [ev_and]
  rintro s t f p q alive z ⟨p₁, q₁, e, x, y⟩ ⟨c, d⟩
  have h : Journey _ s t f := ⟨era alive, z⟩
  obtain ⟨_, v, P⟩ := preview a p₁ h x l c
  obtain ⟨_, w, Q⟩ := preview a q₁ h y l d
  have j := h.floats.join x y (v.swap e (.of_forall rfl)) w
  exact filter_all _ => spark_ext ((¡g) ¡P ¡Q ¡j) ¡e

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

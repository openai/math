module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Harp.Harp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle.RestoreShuttle

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Case
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoBoxTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveJukebox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The empty-label solver in station emission

Proof of the harp specification. This is part of the station spectral packet
solver in ADS demit. The empty label has no chirp; it uses the soft channel,
i.e. radial evolution **backwards** from the deep end towards the belt
through all the chamber.

Given a residual packet, we project to the empty part and apply the soft inverse
with tangential tests. We need:

* the packet laws, including widths through the taper;
* exact cancellation in-band on the bed;
* locality properties as seen from the active bench.

In particular the angular cost in the required packet width only goes DOWN
when moving to source points at greater depth — this directionality is crucial.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Harp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc T.Glide

open scoped XPay

open Spool Pict Ultra
open scoped Matrix

section

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {w : GaugeWidth} {u : K4} {x : K}

/-! ## The width test -/

/-- Anchors for widths of the indicated type. -/
def Anchor (f : Gateway) (w : GaugeWidth) (u : K4) : Prop :=
  u ∈ f.c.box ∧ (w = .glow → f.road.Act (u 2))

abbrev cell (f : Gateway) (w : GaugeWidth) (u : K4) : Set K4 :=
  (f.road.width w u).cart u

/-- A family of inputs through a width test. -/
structure Voice (f : Gateway) (w : GaugeWidth) (s : K → MF) : Prop where
  fits (t) : t ∈ delta → Soft.Fits f.c.emit (s t)
  bound : ∃ q, ∀ t ∈ delta, Price q (s t)
  arc {u : K4} : Anchor f w u → ∀ v, Arc v → Set.MapsTo v delta (cell f w u) →
    Arc (fun t => s t (f.c.b.pocketChart (v t)))

theorem act_pos (hx : f.road.Act x) : 0 ≤ x :=
  Fuzzy.nonneg hx.2 (half_pos (mon_pos _)).le

theorem bed_work (hx : f.c.Bed x) (h : 0 ≤ x) : f.c.emit.workX x :=
  f.c.emit.workX_iff.mpr ⟨Fuzzy.of_le ((neg_nonpos.mpr h).trans
    (mul_nonneg (by norm_num) f.c.L_pos.le)), hx.2⟩

theorem act_work (hx : f.road.Act x) : f.c.emit.workX x :=
  bed_work hx.1 (act_pos hx)

def bench (f : Gateway) : Set K4 := {u | f.road.Act (u 2)}

theorem act_top : Soft.Top f.c.emit (bench f) where
  work := act_work
  pos := act_pos
  thick a hv _ := by
    change f.road.Act _
    rw [hv]; exact a
  up := by
    intro u x hx h k
    change f.road.Act _
    rw [Function.update_self]
    exact ⟨⟨Fuzzy.trans_right hx.1.1 h, (f.c.emit.workX_iff.mp k).2⟩,
      Fuzzy.trans_right hx.2 h⟩

variable (cv : f.c.Valid)
include cv

theorem box_of_work (hw : f.c.emit.workX (u 2)) (ha : f.c.emit.wake (u 2) (u 3)) :
    u ∈ f.c.box := by
  refine cv.box_iff.mpr ⟨?_, ha⟩
  rcases le_total 0 (u 2) with s | s
  · exact ((f.c.emit.workX_iff.mp hw).2.price s f.c.emit.width_exact.price).mono
      (show _ ≤ f.c.ω * 0.272 by xpay f.c.y.pos [])
  · have p := ((f.c.emit.wake_iff cv).mp ha).price (neg_nonneg.mpr s)
      (f.c.emit.base_price cv _)
    rw [← neg_neg (u 2)]
    exact p.neg

theorem advance (hu : Anchor f w u) (hx : f.c.emit.workX x) (hi : u 2 ≤ x) :
    Anchor f w (Function.update u 2 x) := by
  refine ⟨box_of_work cv ?_ ?_, fun e => act_top.up (hu.2 e) hi hx⟩
  · rwa [Function.update_self]
  · rw [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
      f.c.emit.wake_iff cv]
    exact ((f.c.emit.wake_iff cv).mp (cv.box_iff.mp hu.1).2).trans_left (neg_le_neg hi)

theorem angular (hu : u ∈ f.c.box) : f.c.yWidth f.center (u 2) ≤ f.c.emit.tang :=
  (cv.angular_le f.center270 hu.2).trans (show _ ≤ f.c.ω * 0.269 by xpay f.c.y.pos [])

theorem edge : f.c.emit.wfee ≤ (f.road.width w u).radial :=
  (show f.c.ω * 0.272 ≤ _ by xpay f.c.y.pos []).trans (cv.radial_ge ..)

omit cv in
theorem tz_tang : 2 * f.c.η ≤ f.c.emit.tang :=
  show _ ≤ f.c.ω * 0.269 by xpay f.c.y.pos []

theorem endpoint (u : K4) :
    Low (f.road.width w u).radial (max |u 2| (f.c.emit.neg (u 3))) := by
  suffices Low (f.c.taperPrice (u 2) (u 3)) (max |u 2| (f.c.emit.neg (u 3))) from
    this.mono ((le_add_of_nonneg_right f.c.zeta_gt.le).trans (le_max_right ..))
  have t := (cv.taper_exact (u 2) (u 3)).low
  rcases le_total (u 2) (f.c.emitFloor (u 3)) with e | e
  · rw [max_eq_right e] at t
    have p := f.c.emit.neg_pos cv (u 3)
    refine (Fuzzy.of_le (le_max_right ..)).low p.le ?_
    change Low _ (1e-8 * f.c.emitFloor (u 3))
    zprice [t]
  · rw [max_eq_left e] at t
    exact (Fuzzy.of_le (le_max_left ..)).low (abs_nonneg _) t.abs

theorem probe {v : K → K4} (hu : v 0 ∈ f.c.box) (hw : f.c.emit.workX (v 0 2))
    (a : Arc v) (vm : Set.MapsTo v delta (cell f w (v 0))) :
    Soft.Probe f.c.emit v (f.road.width w (v 0)).radial :=
  ⟨a, hw, (cv.box_iff.mp hu).2, fun _ ht =>
    High.mono (cv.cart_disc _ _ _ (vm ht)) (show 2 * f.c.dfee ≤ _ by xpay f.c.y.pos []),
    fun _ ht => (vm ht).2.2.1, f.c.emit.width_exact.low.mono (edge cv), endpoint cv _⟩

variable {s : K → MF}

/-- The soft send tests clear with this width. In particular,
even when the test goes to a greater depth, its angular part stays
within the *original* angular width (possibly narrower). -/
theorem Voice.sends (hs : Voice f w s)
    {u : K → K4} (hu : Anchor f w (u 0)) (um : Set.MapsTo u delta (cell f w (u 0))) :
    Soft.Sends f.c.emit u (f.road.width w (u 0)).radial s := by
  intro v a d e
  have T {t} (ht : t ∈ delta) : v t 0 ∈ disc (2 * f.c.η) (u 0 0) :=
    disc_subset (um ht).1 ((d t ht 0 (by decide)).mono tz_tang)
  have Z {t} (ht : t ∈ delta) : v t 1 ∈ disc (2 * f.c.η) (u 0 1) :=
    disc_subset (um ht).2.1 ((d t ht 1 (by decide)).mono tz_tang)
  have Y {t} (ht : t ∈ delta) : v t 3 ∈ disc (f.c.yWidth f.center (u 0 2)) (u 0 3) :=
    disc_subset (um ht).2.2.2 ((d t ht 3 (by decide)).mono (angular cv hu.1))
  rcases e with ⟨x, hx, hi, r⟩ | r
  · apply hs.arc (advance cv hu hx hi) v a
    intro t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by decide)]
      exact T ht
    · rw [Function.update_of_ne (by decide)]
      exact Z ht
    · rw [r t ht, Function.update_self]
      exact mem_disc_self
    · change _ ∈ disc (f.c.yWidth f.center (Function.update (u 0) 2 x 2)) _
      rw [Function.update_self, Function.update_of_ne (by decide)]
      exact disc_anti (f.c.yWidth_anti f.center hi) (Y ht)
  · exact hs.arc hu v a (fun t ht => ⟨T ht, Z ht, r t ht, Y ht⟩)

variable {Λ : KC} {sub : MF → MF} (S : Soft.Works f.c.emit Λ sub)
variable [ArcTheory] [ElemTheory]

theorem recenter {v} (hu : Anchor f w u) (h : v ∈ cell f w u) :
    Anchor f w v ∧ cell f w v = cell f w u := by
  refine ⟨⟨cv.cart_box hu.1 h, fun e => ?_⟩, ?_⟩
  · have hood : f.c.place 0 v ∈ f.road.hood w (f.c.place 0 u) :=
      Road.slab_place cv (z := (0, v)) ⟨mem_disc_self, h⟩
    exact Gateway.hood_bench cv.room (hu.2 e) w hood
  · rw [cell, Road.width_eq cv h, ApertWidth.cart_eq h]

include S in
/-- Transfer inputs for tests through the solver. Off the work,
the tested arc is just zero by support. -/
theorem Voice.next (hs : Voice f w s) : Voice f w (sub ∘ s) where
  fits t ht := S.fits (hs.fits t ht)
  bound := hs.bound.imp fun _ h t ht => S.price (hs.fits t ht) (h t ht)
  arc hu v a vm := by
    obtain ⟨h, eq⟩ := recenter cv hu (vm zero_mem_delta)
    rw [← eq] at vm
    by_cases hw : f.c.emit.workX (v 0 2)
    · exact S.arc hs.fits (probe cv h.1 hw a vm) (hs.sends cv h vm) hs.bound
    · apply (Arc.const 0).congr
      intro t ht
      symm
      by_contra n
      have d := (S.fits (hs.fits t ht)).supp n
      change f.c.emit.workX (f.c.b.level _) at d
      rw [Door.level_chart cv.regular (cv.box_pocket (cv.cart_box h.1 (vm ht)))] at d
      exact hw (f.c.emit.workX_perturb d (High.sub_symm (disc_anti (edge cv) (vm ht).2.2.1)))

omit cv [ArcTheory] [ElemTheory] in
theorem reg (hu : u ∈ f.c.box) : Anchor f .regular u :=
  ⟨hu, by simp⟩

/- Due to taper, nonzero implies in-chart through the box. -/

omit [ArcTheory] [ElemTheory] in
include S in
theorem audible {g} (hg : Soft.Fits f.c.emit g) {X} (n : sub g X ≠ 0) :
    ∃ u ∈ f.c.box, f.c.b.pocketChart u = X := by
  have hw := (S.fits hg).supp n
  obtain ⟨u, h, rfl⟩ := Door.exists_pocket cv.regular (cv.halo_tube (f.c.emit.work_halo hw))
  change f.c.emit.workX (f.c.b.level _) at hw
  rw [Door.level_chart cv.regular h] at hw
  refine ⟨u, box_of_work cv hw ((f.c.emit.wake_iff cv).mpr (Fuzzy.of_le ?_)), rfl⟩
  have lo : -(f.c.emit.neg (u 3)) < u 2 := lt_of_not_ge fun e => n (S.taper hg hw e)
  exact (neg_lt.mp lo).le.trans (mul_le_mul_of_nonneg_right (by norm_num) (cv.tip_pos _).le)

include S in
theorem Voice.point (hs : Voice f .regular s) (X) :
    Arc (fun t => sub (s t) X) := by
  by_cases h : ∃ u ∈ f.c.box, f.c.b.pocketChart u = X
  · obtain ⟨u, hu, rfl⟩ := h
    exact (hs.next cv S).arc (reg hu) _ (.const u) (fun _ _ => ApertWidth.cart_self)
  · apply (Arc.const 0).congr
    intro t ht
    symm
    by_contra n
    exact h (audible cv S (hs.fits t ht) n)

open scoped Classical in
include S in
/-- In particular, outputs cannot jump on a test. -/
theorem jump {g g'} (hs : Voice f .regular (fun t => if t = 0 then g else g')) :
    sub g = sub g' := by
  obtain ⟨p, b⟩ := (hs.next cv S).bound
  funext X
  symm
  apply eq_of_price
  intro q
  obtain ⟨r, hr⟩ := exists_gt (max 0 (q - p))
  have m := (hs.point cv S X).price_sub (fun t ht => (b t ht).apply X)
    ((Price.mon r).high ((le_max_left ..).trans_lt hr)) zero_mem_delta
    (q := r) (by rw [sub_zero]; exact Price.mon _)
  rw [ite_eq_right (mon_pos _).ne', ite_eq_left rfl] at m
  exact m.mono (by linarith only [(le_max_right ..).trans_lt hr])

end

/-! ## A silent bundle

Input meeting all ordinary slab costs in the empty label on the spectral box.
Its deck and silent relations may just hold on that box.
-/

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {g : TLine} {u : K4} {Λ : KC} {sub : MF → MF}

/-- Silence everywhere in the two spectators. -/
def Quiet (g : TLine) : Prop :=
  ∀ t θ θ' a z, g (pack t θ (a + Pi.single 1 z)) = g (pack t θ' a)

def view (f : Gateway) (g : TLine) (t θ : K) (a : Sky) (u : K4) :=
  g (pack t θ a) (f.c.b.pocketChart u)

def Fine (f : Gateway) (w : GaugeWidth) (g : TLine) (t : K) : Prop :=
  ∀ ⦃u⦄, Anchor f w u → ∀ θ a,
    Hol (Function.uncurry (view f g t θ)) ((f.road.width w u).slab a u)

structure Velvet (f : Gateway) (g : TLine) : Prop where
  lifts : Lifts (Function.uncurry g)
  sync : Sync f.c.emit g
  bound : ∃ p, Price p g
  symm : Symm g
  fresh : Fresh f.c.emit g
  fine (t) : Fine f .regular g t
  holctrl {z} : z ∈ f.c.box → ∀ t θ a, Hol (fun r => view f g r θ a z) (disc 0 t)
  deck {z b} : z ∈ f.c.box → f.road.Deck b → ∀ t θ a,
    view f g t θ (a + b) z = view f g t θ a z
  silent {u : K4} : u ∈ f.c.box → ∀ t θ θ' a z,
    view f g t θ (a + Pi.single 1 z) u = view f g t θ' a u

theorem narrow_cell (cv : f.c.Valid) (hu : u ∈ f.c.box) {r : ℝ} (hr : f.c.f * 11 ≤ r) :
    box (fun i => if i = 2 then r else f.c.emit.tang) u ⊆ cell f .regular u := by
  intro v hv
  exact ⟨High.mono (hv 0) tz_tang, High.mono (hv 1) tz_tang,
    High.mono (hv 2) ((cv.radial_le ..).trans hr), High.mono (hv 3) (angular cv hu)⟩

namespace Velvet

variable (h : Velvet f g) (cv : f.c.Valid)
include h cv

theorem fits (k) : Soft.Fits f.c.emit (g k) where
  symm := h.symm k
  supp := h.fresh k
  bounded := h.bound.imp fun _ p => p.apply k
  lifts := ((LiftsOn.const k).pair LiftsOn.id).post h.lifts
  wide u hw ha := by
    have hu := box_of_work cv hw ha
    rw [← unpack k]
    intro v a vm
    exact h.fine _ (reg hu) _ (Pict.sky k) ((Arc.const _).pair a) fun t ht =>
      ⟨mem_disc_self, narrow_cell cv hu (show _ ≤ f.c.f * c 196 by xpay f.c.y.pos []) (vm ht)⟩

theorem voice {w} (k : K → Keys)
    (arcs : ∀ ⦃u⦄, Anchor f w u → ∀ v, Arc v → Set.MapsTo v delta (cell f w u) →
      Arc (fun t => g (k t) (f.c.b.pocketChart (v t)))) :
    Voice f w (g ∘ k) :=
  ⟨fun _ _ => h.fits cv _, h.bound.imp fun _ p _ _ => p.apply _, fun hu => arcs hu⟩

variable [ArcTheory] [ElemTheory]

/-- Vary parameters through an ordinary slab cost. -/
theorem along {r θ : K → K} {b : K → Sky} {t a}
    (hr : Arc r) (hb : Arc b) (rm : Set.MapsTo r delta (disc 0 t))
    (bm : Set.MapsTo b delta (disc f.c.η a)) :
    Voice f .regular (fun z => g (pack (r z) (θ z) (b z))) := by
  refine h.voice cv _ fun u hu v hv vm => ?_
  refine (arc_diag (fun z y => view f g (r z) 0 (b y) (v y))
    (fun z _ => h.fine _ hu _ a (hb.pair hv) fun y hy => ⟨bm hy, vm hy⟩)
    (fun y hy => h.holctrl (cv.cart_box hu.1 (vm hy)) t _ _ hr rm)).congr ?_
  intro z hz
  simpa only [Pi.single_zero, add_zero, view] using
    h.silent (cv.cart_box hu.1 (vm hz)) (r z) 0 (θ z) (b z) 0

variable (S : Soft.Works f.c.emit Λ sub)
include S

theorem width : Width f.c.F75 (sub ∘ g) := by
  refine S.width (h.fits cv) h.bound h.lifts ?_
  intro k u hw ha z hz zm
  let r := fun t => ctrl (z t).1
  let b := fun t => Pict.sky (z t).1
  let θ := fun t => headKey (z t).1
  have hu := box_of_work cv hw ha
  have hr : Arc r := hz.fst.apply _
  have hb : Arc b := fun i => hz.fst.apply _
  have rm : Set.MapsTo r delta (disc 0 (ctrl k)) :=
    fun t ht => (High.apply (zm ht).1 _).mono
      (show 0 ≤ f.c.F75 by xpay f.c.y.pos [])
  have bm : Set.MapsTo b delta (disc f.c.η (Pict.sky k)) := fun t ht =>
    high_pi_iff.mpr fun i => (High.apply (zm ht).1 _).mono
      (show _ ≤ f.c.F75 by xpay f.c.y.pos [])
  have v := h.along cv (θ := θ) hr hb rm bm
  refine (v.arc (reg hu) _ hz.snd (fun t ht => narrow_cell cv hu
    (show _ ≤ f.c.f * c 74 by xpay f.c.y.pos []) (zm ht).2)).congr ?_
  intro t ht
  change g (pack (ctrl (z t).1) (headKey (z t).1) (Pict.sky (z t).1)) _ = _
  rw [unpack]
  rfl

theorem fine_next {w t} (hf : Fine f w g t) : Fine f w (sub ∘ g) t := by
  intro u hu θ a z hz zm
  have v : Voice f w (fun y => g (pack t θ (z y).1)) :=
    h.voice cv _ fun _ hw _ ar m =>
      hf hw θ a (hz.fst.pair ar) fun y hy => ⟨(zm hy).1, m hy⟩
  exact (v.next cv S).arc hu _ hz.snd (fun _ hy => (zm hy).2)

theorem holctrl_next (t θ a X) :
    Hol (fun r => sub (g (pack r θ a)) X) (disc 0 t) :=
  fun _ r rm => (h.along cv r (.const a) rm (fun _ _ => mem_disc_self)).point cv S X

theorem localize {t θ θ' a b}
    (eq : ∀ u ∈ f.c.box, view f g t θ a u = view f g t θ' b u) :
    sub (g (pack t θ a)) = sub (g (pack t θ' b)) := by
  classical
  apply jump cv S
  simp only [← apply_ite g]
  apply h.voice cv
  intro u hu v hv vm
  have z := h.fine t hu θ a ((Arc.const _).pair hv) (fun y hy => ⟨mem_disc_self, vm hy⟩)
  refine z.congr fun y hy => ?_
  change view f g t θ a (v y) = g (if y = 0 then _ else _) _
  split
  · rfl
  · exact eq _ (cv.cart_box hu.1 (vm hy))

theorem quiet : Quiet (sub ∘ g) :=
  fun t θ θ' a z => h.localize cv S fun _ hu => h.silent hu t θ θ' a z

theorem next : Velvet f (sub ∘ g) where
  lifts := S.joint (h.fits cv) h.bound h.lifts
  sync := {
    turn := fun _ _ _ => S.turn (h.fits cv _) (h.fits cv _) _ (h.sync.turn ..)
    beat := fun a _ _ => congrArg sub (h.sync.beat a ..) }
  bound := h.bound.imp fun _ p k => S.price (h.fits cv k) (p.apply k)
  symm := fun k => (S.fits (h.fits cv k)).symm
  fresh := fun k => (S.fits (h.fits cv k)).supp
  fine := fun t => h.fine_next cv S (h.fine t)
  holctrl := fun _ t θ a => h.holctrl_next cv S t θ a _
  deck := fun _ d _ _ _ => congrFun (h.localize cv S fun _ hu => h.deck hu d ..) _
  silent := fun _ t θ θ' a z => congrFun (h.quiet cv S t θ θ' a z) _

end Velvet

omit [Request] [Design] [Forecast] in
theorem Quiet.constant (h : Quiet g) (t θ θ' a) : g (pack t θ a) = g (pack t θ' a) := by
  simpa only [Pi.single_zero, add_zero] using h t θ θ' a 0

/-- By silence the chimes at all other tickets vanish. -/
theorem Velvet.packet [FourierTheory] (h : Velvet f g) (hq : Quiet g)
    (ctrl : ∀ t θ a X, Hol (fun r => g (pack r θ a) X) (disc 0 t))
    (key : f.road.Keyed) : Packet f 0 g := by
  classical
  refine ⟨h.symm, h.sync, ?_⟩
  intro i j
  let W := Sweep.slice (component g i j)
  have loop (t θ a u) : f.road.loop (W t) θ a u = fun _ => view f g t θ a u i j :=
    funext fun _ => congrArg (fun m : MF => m (f.c.b.pocketChart u) i j) (hq ..)
  have env (t θ) {ℓ} (ticket : f.road.Tickets ℓ) :
      f.road.env (W t) ℓ θ =
        if 0 = ℓ then fun z : Sky × K4 => view f g t θ z.1 z.2 i j else 0 := by
    funext z
    rw [Road.env, Road.proj_point, loop, Road.chime_const key ticket]
    split
    · subst ℓ; rw [Road.phase_zero, neg_zero, KC.phase_zero, one_mul]
    · rw [mul_zero]; rfl
  have sings (t) : f.road.Sings 0 (W t) := by
    apply Road.Sings.of_loop
    · intro _ _ _ _
      rw [loop]
      exact .const key _
    · intro _ _ ticket hu θ a
      rw [env _ _ ticket]
      split
      · exact fun _ az m => (h.fine t (reg hu) θ a az m).entry i j
      · exact .const _
    · intro _ _ _ ticket hu d θ a
      rw [env _ _ ticket]
      split
      · exact congrArg (fun m : KM => m i j) (h.deck hu d t θ a)
      · rfl
  refine ⟨⟨h.lifts.entry i j, sings, ?_, ?_⟩, ?_, ?_⟩
  · exact fun t θ a X _ az m => (ctrl t θ a X az m).entry i j
  · intro t θ a X
    exact (Hol.const (g (pack t θ a) X i j)).congr fun r _ =>
      congrArg (fun m : MF => m X i j) (hq.constant t θ r a)
  · intro t ℓ u θ a ticket _ n
    change f.road.proj (W t) ℓ _ ≠ 0 at n
    rw [Road.proj_point, loop, Road.chime_const key ticket] at n
    by_cases e : 0 = ℓ
    · subst ℓ
      exact ⟨fun _ _ hn => (hn rfl).elim, fun _ => rfl⟩
    · exact (n (ite_eq_right e)).elim
  · exact fun k _ n => h.fresh k (fun e => n (congrArg (fun m : KM => m i j) e))

/-! ## On the bench

Compare the Cartesian solve back to the band calculation. -/

structure Trade (f : Gateway) (sub : MF → MF) (g : TLine) (t : K)
    (src dst : ED.Lane) : Prop where
  fits (k) : Soft.Fits f.c.emit (g k)
  source {u : K4} (θ a) : u ∈ f.c.box →
    Case.den.fwd f.c.b u (view f g t θ a u) = src (f.c.place a u)
  dest {u : K4} (θ a) : u ∈ f.c.box →
    Case.cov.fwd f.c.b u (view f (sub ∘ g) t θ a u) = dst (f.c.place a u)

namespace Trade

abbrev here (p : Place) := Spool.sky (origin p)

theorem place_mid (f : Gateway) (p : Place) : f.c.place (here p) (mid p) = p :=
  congrArg (fun z => z.2.2) (eval_sky f.c (origin p))

omit [Request] [Design] [Forecast] in
theorem hol_section (U : Set Place) : Hol (fun p => (here p, mid p)) U := by
  intro z hz _
  refine Arc.pair ?_ ?_
  · intro i
    fin_cases i
    · exact hz.fst.fst
    · exact .const _
    · exact hz.fst.snd
  · intro i
    fin_cases i
    · exact .const _
    · exact .const _
    · exact hz.snd.fst
    · exact hz.snd.snd

theorem hol_place (f : Gateway) (U : Set (Sky × K4)) :
    Hol (fun z => f.c.place z.1 z.2) U := fun _ hz _ =>
  (((((hz.snd.apply 0).mul (.const _)).mul (.const _)).add
    (hz.fst.apply 0)).pair (hz.fst.apply 2)).pair
      ((hz.snd.apply 2).pair (hz.snd.apply 3))

theorem minus {x y} (hx : Soft.Fits f.c.emit x) (hy : Soft.Fits f.c.emit y) :
    Soft.Fits f.c.emit (x - y) where
  symm X := (hx.symm X).sub (hy.symm X)
  supp := by
    intro X n
    by_contra ho
    have e : x X = 0 := by_contra fun e => ho (hx.supp e)
    have e' : y X = 0 := by_contra fun e => ho (hy.supp e)
    exact n (sub_eq_zero.mpr (e.trans e'.symm))
  bounded := by
    obtain ⟨p, b⟩ := hx.bounded
    obtain ⟨q, c⟩ := hy.bounded
    exact ⟨min p q, (b.mono (min_le_left ..)).sub (c.mono (min_le_right ..))⟩
  lifts := hx.lifts.sub hy.lifts
  wide u a b := (hx.wide u a b).sub (hy.wide u a b)

variable (cv : f.c.Valid) (S : Soft.Works f.c.emit Λ sub)
variable {t : K} {src dst : ED.Lane} {θ : K} {a : Sky} {p : Place}
variable (h : Trade f sub g t src dst)

include S in
theorem bench_congr {x y} (hx : Soft.Fits f.c.emit x) (hy : Soft.Fits f.c.emit y)
    (e : ∀ u ∈ bench f, x (f.c.b.pocketChart u) = y (f.c.b.pocketChart u))
    (hu : u ∈ bench f) :
    sub x (f.c.b.pocketChart u) = sub y (f.c.b.pocketChart u) := by
  have d := minus hx hy
  have m := S.add d hy
  rw [sub_add_cancel] at m
  apply eq_of_price
  intro q
  rw [m, Pi.add_apply, add_sub_cancel_right]
  exact S.price_top d act_top (fun v hv => by
    rw [Pi.sub_apply, show f.c.emit.b = f.c.b from rfl, e v hv, sub_self]; exact Price.zero) u hu

include cv

theorem mid_box (hp : p ∈ f.bench) : mid p ∈ f.c.box :=
  Gateway.box_of_act cv hp

theorem cart_disc {v} (hv : v ∈ cell f .glow u) : v ∈ disc (1e3 * geo f.c.y) u :=
  disc_anti (by norm_num; xpay f.c.y.pos []) (cv.cart_disc _ _ _ hv)

theorem domain (hu : u ∈ f.c.box) : u ∈ Pouch.domain f.c.b :=
  Case.of_high cv.regular (hu.2.high (by xpay f.c.y.pos []))

include h

theorem section_out (hp : p ∈ f.bench) :
    dst p = Case.cov.fwd f.c.b (mid p) (view f (sub ∘ g) t 0 (here p) (mid p)) := by
  rw [h.dest _ _ (mid_box cv hp), place_mid]

theorem eqn {l : K} (W : Soft.Works f.c.emit (l : KC) sub)
    (hx : f.c.Bed p.2.1) (hp : 0 ≤ p.2.1) :
    Soft.tt (den f (density f l (sub ∘ g)) t (origin p) + src p) = 0 := by
  let k := pack t 0 (here p)
  have hu : mid p ∈ f.c.box :=
    cv.box_iff.mpr ⟨hx.price, cv.wake_nonneg hp _⟩
  have hw : f.c.emit.workX (mid p 2) := bed_work hx hp
  have e := h.source 0 (here p) hu
  rw [place_mid] at e
  rw [← e]
  change Soft.tt (Case.den.fwd f.c.b (mid p)
    ((density f l (sub ∘ g)) k (f.c.b.pocketChart (mid p))) + _) = 0
  rw [← map_add]
  exact W.eqn (h.fits k) hw
    ((neg_nonpos.mpr (half_pos (f.c.emit.neg_pos cv _)).le).trans hp)

variable [PouchTheory]

theorem read (hu : u ∈ f.c.box) :
    view f g t θ a u = Case.den.back f.c.b u (src (f.c.place a u)) := by
  rw [← h.source θ a hu, Case.back_fwd _ cv.regular (cv.box_pocket hu)]

include S

theorem act {q} (pr : ∀ p ∈ f.bench, Price q (src p)) (hp : p ∈ f.bench) :
    Price (q - f.c.ω) (dst p) := by
  let k := pack t 0 (here p)
  rw [h.section_out cv hp]
  have cheap := S.price_top (q := q - 1e4 * geo f.c.y) (h.fits k) act_top (fun u hu => by
    have b := Gateway.box_of_act cv hu
    change Price _ (view f g _ _ _ _)
    rw [h.read cv b]
    exact Case.den.price_back cv.regular (domain cv b) (pr _ hu)) (mid p) hp
  apply (Case.cov.price_fwd cv.regular (domain cv (mid_box cv hp)) cheap).mono
  rw [sub_sub, sub_le_sub_iff_left]
  norm_num; xpay f.c.y.pos []

/-- Agreement of lane values as seen on the whole active bench
from two skies. -/
theorem compare {g' t' a' src' dst'} (h' : Trade f sub g' t' src' dst')
    (e : ∀ u ∈ bench f, src (f.c.place a u) = src' (f.c.place a' u))
    (hu : u ∈ bench f) :
    dst (f.c.place a u) = dst' (f.c.place a' u) := by
  have m := Gateway.box_of_act cv hu
  rw [← h.dest 0 _ m, ← h'.dest 0 _ m]
  refine congrArg _ (bench_congr S (h.fits (pack t 0 a)) (h'.fits (pack t' 0 a')) ?_ hu)
  intro v hv
  have b := Gateway.box_of_act cv hv
  change view f g t 0 a v = view f g' t' 0 a' v
  rw [h.read cv b, h'.read cv b, e v hv]

theorem agree {g' t' src' dst'} (h' : Trade f sub g' t' src' dst')
    (e : f.bench.EqOn src src') : f.bench.EqOn dst dst' := by
  intro p hp
  rw [← place_mid f p]
  exact h.compare cv S h' (fun _ hv => e hv) hp

theorem still (hs : ED.Still f.road src) : ED.Still f.road dst := by
  intro z z' x y hx
  rw [← place_mid f (z, x, y), ← place_mid f (z', x, y)]
  change _ = dst (f.c.place _ (mid (z, x, y)))
  exact h.compare cv S h (fun _ hv => hs _ _ _ _ hv) hx

theorem glow [ArcTheory] [ElemTheory] (hg : Velvet f g)
    (hs : ED.Glow f.road src) : ED.Glow f.road dst := by
  have fine : Fine f .glow g t := by
    intro u hu θ a
    have hm := (hs (f.c.place a u) (hu.2 rfl))
    have hp := hm.comp (hol_place f _) (fun _ hz => Road.slab_place cv (w := .glow) hz)
    refine (Case.den.hol_back cv.regular (domain cv hu.1) Hol.id.snd
      (fun _ hz => cart_disc cv hz.2) hp).congr ?_
    intro z hz
    exact (h.read cv (cv.cart_box hu.1 hz.2)).symm
  intro p hp
  have hu := mid_box cv hp
  have hw := hg.fine_next cv S fine ⟨hu, fun _ => hp⟩ 0 (here p)
  have hc := Case.cov.hol_fwd cv.regular (domain cv hu) Hol.id.snd
    (fun _ hz => cart_disc cv hz.2) hw
  refine (hc.comp (hol_section _) (fun _ hz => Road.section_slab
    (Gateway.radial_of_zone cv (.inl hp) _) hz)).congr ?_
  intro q hq
  exact (h.section_out cv (Gateway.hood_bench cv.room hp .glow hq)).symm

end Trade

/-! ## Projecting the sources -/

/-- The empty-label projection, on all spacetime. -/
def hum (f : Gateway) (F : TLine) : TLine :=
  fun k => Shuttle.proj f F 0 (ctrl k) (headKey k) (Pict.sky k)

/-- The rotating key. -/
def setting (f : Gateway) (t θ : K) (a : Sky) (z : K × K) :=
  pack t (θ + f.road.key.period * z.2) (a + Pi.single 1 (2 * K.pi * z.1))

variable {F F' : TLine} {n : ℕ}

theorem entry (t θ a X i j) :
    hum f F (pack t θ a) X i j = f.road.chime (fun z => F (setting f t θ a z) X i j) 0 :=
  rfl

theorem chime (t θ a X) :
    hum f F (pack t θ a) X = f.road.chime (fun z => F (setting f t θ a z) X) 0 :=
  Matrix.ext fun i j => f.road.chime_linear (Matrix.entryLinearMap KC KC i j)
    (fun z => F (setting f t θ a z) X) 0

theorem Like.hum {t s} (h : Like t F s F') :
    Like t (hum f F) s (hum f F') := by
  intro θ a
  funext X
  simp only [chime, setting, h _ _]

theorem hum_pair (h : Pict.Pair F F') (key : f.road.Keyed) :
    Pict.Pair (hum f F) (hum f F') := by
  intro k X i j
  rw [← unpack k]
  simp only [entry, ← h _ _ _ _, Road.chime_conj key, neg_zero]

theorem hum_sync (h : Sync f.c.emit F) : Sync f.c.emit (hum f F) where
  turn r a b := by
    funext X
    let L : KM →ₗ[KC] KM :=
      { toFun := a.turn.unmat
        map_add' := by intros; simp only [Rotate.Iso.unmat, mul_add, add_mul]
        map_smul' := by
          intros; simp only [Rotate.Iso.unmat, Matrix.mul_smul, Matrix.smul_mul]; rfl }
    change hum f F (pack (r 1) (r 0) (still a + b)) X =
      L (hum f F (pack (r 1) (r 0) b) (a.turn.pos X))
    rw [chime, chime, ← Road.chime_linear]
    simp only [setting, add_assoc, pack, h.turn]
    rfl
  beat {_} e r b := by
    funext X
    change hum f F (pack (r 1) (r 0) (_ + b)) X =
      hum f F (pack (r 1) (r 0) b) X
    rw [chime, chime]
    simp only [setting, add_assoc, pack, h.beat e]

theorem hum_env (t θ a u i j) :
    view f (hum f F) t θ a u i j =
      f.road.env (Sweep.slice (component F i j) t) 0 θ (a, u) := by
  rw [Road.env, Road.phase_zero, neg_zero, KC.phase_zero, one_mul]
  rfl

variable [FourierTheory]

theorem Quiet.hum (h : Quiet F) (key : f.road.Keyed) :
    hum f F = F := by
  classical
  funext k X
  rw [← unpack k, chime]
  simp only [setting, h _ _ (headKey k) _ _, Road.chime_const key (.zero _), ite_true]

theorem hum_price (h : Packet f n F) {p} (pr : Price p F) : Price p (hum f F) := by
  intro k X i j
  exact price_fourierCoeffZ ((((LiftsOn.const (headKey k, Pict.sky k, X)).pair
    LiftsOn.id).post f.road.lifts_scroll).post ((h.patch i j).hears (ctrl k)).lifts)
    (fun _ _ => pr _ _ i j) _

variable [Shuttle.Theory] (uf : f.Usable)
include uf

omit [FourierTheory] in
theorem hum_band (h : Packet f n F) (s t θ a) (hu : u ∈ f.c.box) :
    Shuttle.pull s f.c.b (hum f F (pack t θ a)) u =
      f.road.band 0 (Shuttle.read s f F t) (f.c.place a u) := by
  have e := (Shuttle.whole uf).band h.sync (fun i j => (h.patch i j).toWeft) s t θ a u hu 0
  rw [Road.stage_def, uf.won.keyed.arg_zero, KC.phase_zero, one_smul] at e
  exact e

omit [FourierTheory] in
theorem source (h : Cord f F) (t θ a) (hu : u ∈ f.c.box) :
    Case.den.fwd f.c.b u (view f (hum f F) t θ a u) =
      song f F t (f.c.place a u) :=
  hum_band uf h.packet .den t θ a hu

/-- With the output quiet everywhere, we can simply read it
as the empty-label band. -/
theorem dest (h : Packet f n g) (q : Quiet g) (t θ a) (hu : u ∈ f.c.box) :
    Case.cov.fwd f.c.b u (view f g t θ a u) =
      note f g t (f.c.place a u) := by
  have e := hum_band uf h .cov t θ a hu
  rw [q.hum uf.won.keyed] at e
  exact e

variable [PouchTheory]

/-- The empty label projection gives a silent bundle. -/
theorem Cord.velvet (h : Cord f F) : Velvet f (hum f F) where
  lifts := by
    have k : Lifts (fun z : Keys × K4 =>
        (ctrl z.1, (0 : f.register.Label), (headKey z.1, Pict.sky z.1, z.2))) :=
      .pair (LiftsOn.id.fst.apply _) (.pair (.const _) (.pair
        (LiftsOn.id.fst.apply _) (.pair (.pi fun _ => LiftsOn.id.fst.apply _) LiftsOn.id.snd)))
    exact .matrix fun i j => k.post ((h.packet.patch i j).proj_lifts uf.won)
  sync := hum_sync h.packet.sync
  bound := h.price.imp fun _ => hum_price h.packet
  symm k X := by
    apply Matrix.IsSymm.ext; intro i j
    rw [← unpack k, entry, entry]
    exact congrArg (fun w => f.road.chime w 0) (funext fun _ => (h.packet.symm _ _).apply i j)
  fresh := by
    intro k X hx
    by_contra e
    have m (k') : F k' X = 0 := by_contra fun n => e (h.packet.fresh k' n)
    apply hx
    rw [← unpack k, chime]
    simp only [m, Road.chime_zero]
  fine := by
    intro t u hu θ a z hz zm
    apply arc_matrix_iff.mpr; intro i j
    exact (((h.packet.patch i j).sings t).hol (.zero _) hu.1 θ a hz zm).congr
      (fun _ _ => (hum_env ..).symm)
  holctrl hu t θ a _ hz zm :=
    arc_matrix_iff.mpr fun i j =>
      (h.packet.patch i j).proj_ctrl uf.won.keyed hu t θ a 0 hz zm
  deck hu d t θ a := by
    apply Matrix.ext; intro i j
    rw [hum_env, hum_env]
    exact ((h.packet.patch i j).sings t).deck (.zero _) hu d θ a
  silent hu t θ θ' a z := by
    apply Case.den.fwd_injective uf.valid.regular (uf.valid.box_pocket hu)
    rw [source uf h _ _ _ hu, source uf h _ _ _ hu]
    simp [Chance.place]

/-! ## Holding a session -/

variable [ArcTheory] [ElemTheory] {l : K} (S : Soft.Works f.c.emit (l : KC) sub)
include S

/-- Read the silent bundle, then solve. -/
def pad (f : Gateway) (sub : MF → MF) : Pad :=
  fun F => sub ∘ hum f F

theorem deliver (h : Cord f F) :
    Reply f l F (pad f sub F) ∧
    ∀ t, Trade f sub (hum f F) t (song f F t) (note f (pad f sub F) t) := by
  have v := h.velvet uf
  have w := v.next uf.valid S
  have q := v.quiet uf.valid S
  have r := w.packet q (v.holctrl_next uf.valid S) uf.won.keyed
  have tr (t) : Trade f sub (hum f F) t (song f F t) (note f (pad f sub F) t) :=
    ⟨v.fits uf.valid, source uf h t, dest uf r q t⟩
  refine ⟨⟨r, v.width uf.valid S, ?_, q, ?_, ?_, ?_, ?_⟩, tr⟩
  · exact fun pr k => S.price (v.fits uf.valid k) ((hum_price h.packet pr).apply k)
  · exact fun t => (tr t).eqn uf.valid S
  · exact fun t {_} pr _ => (tr t).act uf.valid S pr
  · exact fun t => (tr t).still uf.valid S
  · exact fun t => (tr t).glow uf.valid S v

theorem ready : Ready f l (pad f sub) where
  reply h := (deliver uf S h).1
  pair h h' p k := S.pair ((h.velvet uf).fits uf.valid k)
    ((h'.velvet uf).fits uf.valid k) (hum_pair p uf.won.keyed k)
  localize _ _ h θ a := congrArg sub (h.hum θ a)

omit uf S

public section

theorem provide [Block] [Soft.Hand] : Theory where
  hold l hl := by
    have works {f : Gateway} (u : f.Usable) :
        Soft.Works f.c.emit (l : KC) (Soft.sub f.c.emit l) :=
      Soft.works u.valid (KC.conj_ofK _) (hl.ofK.mono (neg_nonpos.mpr f.c.geo_pos.le))
    refine ⟨fun f => pad f (Soft.sub f.c.emit l), (fun u => ready u (works u)), ?_⟩
    intro f _ _ _ _ t t' u u' h h' e
    have tr := (deliver u (works u) h).2 t
    have tr' := (deliver u' (works u') h').2 t'
    exact tr.agree u.valid (works u) ⟨tr'.fits, tr'.source, tr'.dest⟩ e

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Wave.Harp.provide

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Harp

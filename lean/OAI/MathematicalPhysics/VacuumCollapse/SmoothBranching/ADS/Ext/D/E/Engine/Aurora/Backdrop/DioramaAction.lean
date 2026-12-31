module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop.DioramaCalibration

/-!
# Acting on the slots

We check the elementary paths for the hop criterion. The stationary
actions mostly involve pixel sweeps and stable branch predicates. We
make sure that in the idle stage on the genuinely mixed G slots they
give glazed multipliers.

A tail travels on a rail only; at an active sample we recover the
rail in the slot. Upon normalizing by the slot fees the oscillatory
factor here is exactly a fee ratio from the speaking stem. This gives
the required regularity in slot tests. In particular during a wage
scan the fee ratio sweeps provided both the parent and child speak.
We can infer this from child admission; **no** further non-vanishing
of the path coefficient is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped Matrix Classical

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {j : Jar b} {m : Menu}

open Anchor Axis G.Head
open scoped ArrayFast ComplexConjugate

set_option linter.unusedSectionVars false -- uniform assumptions for the actors

variable [Size] [Socket] [Wire] [Pane.Factory] [ArcTheory] [RailTheory]

variable {s : Show j} {c : j.a.Cell} {l : Ticket b.page} {d : SeatPoint} {q : KV 4}

theorem Spot.ne {X} (u : Spot j l X c q) : l.1 ≠ 0 :=
  fun z => u.stamp.ne (z ▸ rfl)

theorem Spot.point (u : Spot j l d.2.2 c q) : j.Point c d q :=
  ⟨u.seated.1, u.scr⟩

theorem arc_oils : Oils Arc where
  const _ := .const _
  add := Arc.add
  mul := Arc.mul

theorem ok_oils (w : Wash) : Oils w.ok where
  const _ := .const _
  add := Wash.ok.add
  mul := Wash.ok.mul

variable (a : Backdrop j)

theorem back_home (r z pin d l) :
    (a.issued r (.home z) pin).back d l = d := by simp [issued, shift_home]

theorem home (r z pin d l) :
    (a.issued r (.home z) pin).mul d l =
      a.trim r l d.2.2 (a.halt z l d.2.2 pin.y) pin.i pin.j := rfl

theorem unroll (r p pin d l) : (a.issued r p pin).mul d l =
      a.trim r l d.2.2 (a.coeff p l d.2.2 pin.t pin.y) pin.i pin.j := rfl

variable {a}

section
variable {r : Ret} {p : Part} {pin : Pin} (n : (a.issued r p pin).mul d l ≠ 0)
include n

theorem coeff_live : a.coeff p l d.2.2 pin.t pin.y ≠ 0 :=
  fun z => n (by rw [unroll, z, map_zero]; rfl)

theorem heard : l.1 ≠ 0 := fun z => coeff_live n (a.coeff_rest z ..)

end

/-! ## Stopped actions

Regularity through scans needs only one entry: through a pose
this persists; through a wage shear we can still evaluate in the chart
and even use the same branch, whether there are entries or not.
-/

namespace Good

variable (h : a.Good) (hs : s.Sound)
include h hs

section
variable {w : Widths} (wm : w.Moderate b s.x) (wd : Weather.dust b ≤ w.time)
include wm wd

theorem arc_halt {d} (v : s.ZoomPose (w.scope b) d)
    {t} (ht : t ∈ delta) {job y} (e : s.Entry (d t) c job l.1 y)
    (i : CartInt l) (ne : l.1 ≠ 0)
    {x} (hx : Matwise Arc x) (z : Stop) :
    Matwise Arc (fun t => a.halt z l (d t).2.2 (x t)) := by
  obtain ⟨q, u⟩ := h.track_entry hs wm v ht e
  have p : Matwise Arc (fun t => a.now z l c (q t) (x t)) :=
    z.oils arc_oils (.const _) (h.lid_arc wm u).ofK (h.pixel_arc wd (anchor hs e ne) u) hx
  intro m n
  exact (p m n).congr fun _ hy => by
    dsimp only
    rw [h.halt_spot (h.here_entry hs ((h.prelude.awake hs).posed wm v ht hy e) (u.point hy) i ne).toSpot]

theorem arc_home {r z pin d t}
    (v : s.ZoomPose (w.scope b) d)
    (i : CartInt l) (ht : t ∈ delta)
    (u : Active s (a.issued r (.home z) pin) (d t) l) :
    Arc fun t => (a.issued r (.home z) pin).mul (d t) l := by
  have ne := heard u.nz
  obtain ⟨_, _, _, e⟩ := (show s.Admits (d t) l by simpa only [back_home] using u.admits).entry ne
  have f := h.arc_halt hs wm wd v ht e i ne (x:=fun _ => pin.y) (fun _ _ => .const _) z
  exact arc_oils.matSub f (h.arc_halt hs wm wd v ht e i ne f (.buzz r)) pin.i pin.j

end

section

variable {w : Wand b.page} (hw : w.Zone s d)
include hw

theorem keep_turn {job y} (e : s.Entry d c job l.1 y) (t r) :
    keep r (w.turn t l) ↔ keep r l := by
  simp only [keep, (h.branches hs hw e t).1, w.point]

theorem ink_turn {job y} (e : s.Entry d c job l.1 y) (t z) :
    a.ink z c (w.turn t l) = a.ink z c l := by
  obtain ⟨f, g⟩ := h.branches hs hw e t
  cases z <;> simp only [ink, w.single, f, h.keep_turn hs hw e]
  split
  · rename_i r; exact g r.1
  · rfl

end
end Good

/-- A wash passing through l at x. -/
structure Round (s : Show j) (w : Wand b.page) (d : SeatPoint) (l : Ticket b.page)
    (x : K) : Prop where
  zone : w.Zone s d
  start : x ∈ (w.wash j).set
  lattice : CartInt l
  sweep ⦃t⦄ : t ∈ (w.wash j).set → CartInt (w.turn (t-x) l)

variable {w : Wand b.page} {x : K}

theorem round (hw : w.Zone s d) (i : CartInt l) (hx : x ∈ (w.wash j).set) :
    Round s w d (w.turn x l) x :=
  ⟨hw, hx, w.int hw hx i, fun _ ht => by rw [w.sub]; exact w.int hw ht i⟩

theorem Round.spot (R : Round s w d l x) {X}
    (u : Spot j l X c q) {t} (ht : t ∈ (w.wash j).set) :
    Spot j (w.turn (t-x) l) X c q :=
  ⟨R.sweep ht, w.stamp u.stamp _, u.seated, u.scr⟩

namespace Good

variable (h : a.Good) (hs : s.Sound)
include h hs

section
variable (R : Round s w d l x)
include R

theorem turn_halt {job y} (e : s.Entry d c job l.1 y) (ne : l.1 ≠ 0)
    {v} (hv : Matwise (w.wash j).ok v) (z : Stop) :
    Matwise (w.wash j).ok (fun t => a.halt z (w.turn (t-x) l) d.2.2 (v t)) := by
  obtain ⟨q, pq⟩ := h.active_point e.toActive
  have u := (h.here_entry hs e pq R.lattice ne).toSpot
  have i : (w.wash j).ok (fun t => a.ink z c (w.turn (t-x) l)) := by
    simp only [h.ink_turn hs R.zone e]; exact .const _
  have g : Matwise (w.wash j).ok (fun t => a.now z (w.turn (t-x) l) c q (v t)) :=
    z.oils (ok_oils _) i (.const _)
      (h.wand_pixel hs R.zone R.start e ne pq.stalls.1) hv
  intro m n
  exact (g m n).congr fun _ ht => by dsimp only; rw [h.halt_spot (R.spot u ht)]

theorem turn_home {r z pin} (u : Active s (a.issued r (.home z) pin) d l) :
    (w.wash j).ok (fun t => (a.issued r (.home z) pin).mul d (w.turn (t-x) l)) := by
  have ne := heard u.nz
  obtain ⟨_, _, _, e⟩ := (show s.Admits d l by simpa only [back_home] using u.admits).entry ne
  have f := h.turn_halt hs R e ne (v:=fun _ => pin.y) (fun _ _ => .const _) z
  exact (ok_oils _).matSub f (h.turn_halt hs R e ne f (.buzz r)) pin.i pin.j

end

theorem glaze_halt {job y} (e : s.Entry d c job l.1 y)
    (i : CartInt l) (ne : l.1 ≠ 0) (z den v m n) :
    b.Glaze d.2.2 (fun p => den * a.halt z l p.2 v m n) where
  lift := (LiftsOn.const _).mul ((h.lift_halt (.const l) (fun _ _ => i)
    LiftsOn.id.snd (.const v) z).entry m n)
  arc _ sc _ _ hp hb := by
    obtain ⟨_, _, u, g⟩ := h.warm_entry hs e sc hp hb
    have a₁ := h.arc_halt hs (hazy_moderate hs) le_rfl (h.geo.weather.zoom u) zero_mem_delta
      (g _ zero_mem_delta).1 i ne (x:=fun _ => v) (fun _ _ => .const _) z m n
    exact (Arc.const _).mul (a₁.congr fun _ ht => by dsimp only; rw [(g _ ht).2])

end Good

/-! ## Idle G -/

private theorem no_copy {n : Node m} (k : n.kind = .star) : n.job.copy = 0 := by
  cases n using Node.cases with
  | kid => cases k
  | root job =>
    cases job <;> first | rfl | cases k

def Allowed (g : G.Head.Score m K) (i : Option (G.Hue m)) : Prop :=
  i = none ∨ (g.pegs = ∅ ∧ i = some g.anchor)

theorem Allowed.ne {g : G.Head.Score m K} {i} (h : Allowed g i) (p : g.play) : mden i g ≠ 0 := by
  rcases h with rfl | ⟨e, rfl⟩
  · exact one_ne_zero
  · exact (map_ne_zero (algebraMap K KC)).mpr
      (Score.mem_masks.mp (Score.anchor_mask (Score.soft_iff.mpr e) p))

theorem sounding {g : G.Head.Score m K} (p : g.play) : g ≠ 0 := by
  rintro rfl
  rw [Score.play_zero] at p; contradiction

namespace Good
variable (h : a.Good) (hs : s.Sound)
include h hs

section

variable (idle : s.program.stage = .idle)
include idle

theorem idle_receipt {job e y} (u : s.Entry d c job e y) (t : e.Single) :
    Slate.copy (receipt e) = 0 := by
  have v := (h.decoded hs u t).1
  have own : (ticketStem j c e).page.Owned e.point.node.job :=
    fun _ nz => (v.entry.witness.hit nz).job
  rw [← ticket_page c t, Wire.law.copy_owned own,
    no_copy (n:=e.point.node) (hs.program.star_of_idle idle v.hit.allows)]
  rfl

theorem idle_rail {job y} (e : s.Entry d c job l.1 y) (n : l.2 ≠ 0) : ¬OnRail l :=
  fun w => n (w.2.trans (h.idle_receipt hs idle e w.1))

/-- Socket is the only contributing multiplier which depends on the G score. -/
theorem idle_ink {job e y} (u : s.Entry d c job e y) (g : G.Head.Score b.page K) (z) :
    ∃ i f, Allowed g i ∧ ∀ g', CartInt g' → Same g g' →
      a.ink z c (e, g') = (mden i g')⁻¹ * f := by
  have n {g'} (t : Same g g') := h.idle_rail hs idle (l:=(e, g')) u (sounding t.play)
  have simple (z) (t : ∀ g', a.ink z c (e, g') = a.ink z c (e, g)) :
      ∃ i f, Allowed g i ∧ ∀ g', CartInt g' → Same g g' → a.ink z c (e, g') = (mden i g')⁻¹ * f :=
    ⟨_, a.ink z c (e, g), .inl rfl, fun _ _ _ => by simpa [mden] using t _⟩
  cases z with
  | buzz r =>
    refine ⟨_, 0, .inl rfl, fun _ _ t => ?_⟩
    simp [ink, keep, n t]
  | socket =>
    by_cases s : e.Single
    swap; · exact ⟨_, 0, .inl rfl, fun _ _ _ => by simp [ink, s]⟩
    obtain ⟨i, f, w, v⟩ := juice_glaze j (a.lens.α c) g
    refine ⟨i, f, w, fun _ ig t => ?_⟩
    simpa only [ink, ite_eq_left (And.intro s (n t)), sip, echoG, h.idle_receipt hs idle u s, sub_zero]
      using v _ ig t
  | slice | virt | comp => exact simple _ fun _ => rfl

theorem home_mixed (r z pin) : Mixed s (a.issued r (.home z) pin) where
  local' _ _ _ _ := a.back_home ..
  glaze := by
    rintro d ⟨e, g⟩ il _ pg ad
    by_cases ne : e = 0
    · refine ⟨_, _, glaze_const _ 0, .inl rfl, fun _ _ _ _ _ _ _ => ?_⟩
      rw [unroll, a.coeff_rest ne, map_zero, mul_zero]; rfl
    obtain ⟨c, _, _, u⟩ := ad.entry ne
    obtain ⟨i, f, t, ink⟩ := h.idle_ink hs idle u g z
    refine ⟨i, _, h.glaze_halt hs u il ne z (mden i g) pin.y pin.i pin.j, t, ?_⟩
    intro g' ig' same d' beat box _
    obtain ⟨ie, ig⟩ := cartInt_prod.mp il
    have u' := (h.prelude.awake hs).boxlet u beat.symm box
    obtain ⟨_, pq⟩ := h.active_point u'.toActive
    have p := h.here_entry hs u' pq il ne
    have p' := h.here_entry hs u' pq (l:=(e, g')) (cartInt_prod.mpr ⟨ie, ig'⟩) ne
    have k := h.idle_rail hs idle (l:=(e, g')) u (sounding same.play)
    dsimp only
    rw [home, a.trim_idle (fun w => k w.1), h.halt_spot p.toSpot, h.halt_spot p'.toSpot]
    simp only [now, Stop.atPixel, Matrix.smul_apply, smul_eq_mul]
    rw [ink g ig ⟨fun _ => rfl, fun _ => rfl, pg⟩, ink g' ig' same, mul_assoc _ f,
      mul_assoc _ f, mul_inv_cancel_left₀ (t.ne pg)]

theorem tails_zero {d'} (ad : s.Admits d' l) (n : l.2 ≠ 0) (r o p pin) :
    (a.issued r (.tail o p) pin).mul d l = 0 := by
  by_contra nz
  obtain ⟨_, _, _, e⟩ := ad.entry (heard nz)
  exact h.idle_rail hs idle e n (running (coeff_live nz))

theorem tails_mixed (r o p pin) : Mixed s (a.issued r (.tail o p) pin) where
  local' _ nz ad n := by
    rcases ad with ad|ad <;> exact (nz (h.tails_zero hs idle ad n ..)).elim
  glaze _ _ _ _ := ⟨_, _, glaze_const _ 0, .inl rfl, fun _ _ t _ _ _ ad =>
    (h.tails_zero hs idle ad (sounding t.play) ..).trans (mul_zero _).symm⟩

end

private theorem plays_home (r z pin r') : Plays s r' (a.issued r (.home z) pin) where
  carry _ _ _ u := by simpa [back_home] using u.admits
  mixed i := h.home_mixed hs i ..
  pose _ wm _ time _ _ _ v i ht u :=
    ⟨_, _, v, h.arc_home hs wm ((dust_le b).trans time) v i ht u,
      fun _ _ => ⟨a.back_home .., fun _ => rfl⟩⟩

theorem actor_home (r z pin r') : Actor s r' (a.issued r (.home z) pin) :=
  (h.plays_home hs ..).actor hs fun w _ _ _ hw i ht u =>
    ⟨_, _, hw, h.turn_home hs (round hw i ht) u,
      fun _ _ => ⟨a.back_home .., fun _ => by rw [w.sub]⟩⟩

end Good

/-! ## Calling a tail

An active tail gives a call on a row. Calls need not start
with an active coefficient or admitted slot: this lets us
follow them through the tests.
-/

/-- A call from d to d'. -/
structure Call (a : Backdrop j) (r : Ret) (p : Bool) (pin : Pin)
    (l : Ticket b.page) (d d' : SeatPoint) (c : j.a.Cell) (q q' : KV 4) : Prop where
  rail : OnRail l
  open' : ¬keep r l
  here : Spot j l d.2.2 c q
  there : Spot j l d'.2.2 c q'
  sample : a.fetch c l.1.point p q pin.t = q'
  sky : d.1 = d'.1
  clock : d.2.1 = d'.2.1

variable {d' : SeatPoint} {q' : KV 4} {r : Ret} {p : Bool} {pin : Pin} {o : Use}

namespace Call
variable (u : Call a r p pin l d d' c q q')
include u

theorem release : r.release l.1.point.node.date.val := by
  have v := u.open'
  cases r <;> try trivial
  rename_i t
  cases t
  · exact v ⟨u.rail, _, rfl, fun _ e => by cases e⟩
  · exact le_of_not_gt fun lt => v ⟨u.rail, _, rfl, fun _ e => by cases e; exact lt⟩

theorem bridge : Bridge j c l.1.point d d' q q' :=
  ⟨u.sample ▸ a.thread .., u.here.point, u.there.point, u.sky, u.clock⟩

end Call

namespace Good
variable (h : a.Good) (hs : s.Sound)
include h hs

theorem face_slot (i : CartInt l) (ad : s.Admits d l) (ne : l.1 ≠ 0) :
    d.2.2 ∈ face j l.1 :=
  let ⟨_, _, _, u⟩ := ad.entry ne
  let ⟨_, pq⟩ := h.active_point u.toActive
  (h.here_entry hs u pq i ne).face

local notation "P" => issued a r (Part.tail o p) pin

/-- Every active tail gives a call, even an errand. -/
theorem call (i : CartInt l) (u : Active s P d l) :
    ∃ c q q', Call a r p pin l d ((P).back d l) c q q' ∧
      Errand j c l.1.point d.2.2 ((P).back d l).2.2 := by
  have n := coeff_live u.nz
  obtain ⟨_, _, v⟩ := h.on_face i (h.returns i n (h.face_slot hs i u.admits (heard u.nz)))
  obtain ⟨v', e⟩ := h.samples v n
  refine ⟨_, _, _, ⟨running n, fun k => u.nz ?_, v.toSpot, v'.toSpot, rfl, rfl, rfl⟩, e⟩
  rw [unroll, h.trim_tail v k]
  rfl

local notation "stem₀" => ticketStem j c (Prod.fst l)

theorem spoke (u : Call a r p pin l d d' c q q') (ad : s.Admits d' l) :
    s.Speaks d stem₀ ∧ s.Speaks d' stem₀ ∧ (stem₀).word = l := by
  obtain ⟨_, _, _, e⟩ := ad.entry u.there.ne
  obtain ⟨rfl, _⟩ := h.forced hs e u.there.ne u.there.clue
  obtain ⟨t, eq⟩ := h.spoken hs e u.rail
  exact ⟨(h.along hs (k:=stem₀) u.bridge.symm t).1, t, eq⟩

theorem carry_tail (i : CartInt l) (v : Active s P d l) :
    s.Admits d l ∧ ∃ z, l = z.word ∧ Ride s r d ((P).back d l) z := by
  obtain ⟨c, _, _, u, e⟩ := h.call hs i v
  obtain ⟨t, t', eq⟩ := h.spoke hs u v.admits
  exact ⟨eq ▸ h.carries hs (k:=ticketStem j c l.1) u.bridge.symm t' (by rw [eq]; exact v.admits), _, eq.symm,
    ⟨u.sky, u.clock⟩, t, t', e.step, e.day, e.birth, u.release,
    _, _, u.bridge.left, u.bridge.right, u.bridge.thread⟩

/-- With child admission the relay sample for a test can be computed
using the stem fee ratio in place of the carrier. -/
theorem relay_rule (u : Call a r p pin l d d' c q q') {x}
    (f : s.Speaks d stem₀ → s.Speaks d' stem₀ → s.fee d stem₀ * conj (s.fee d' stem₀) = x) :
    (P).back d l = d' ∧
    (s.Admits d' l → (P).mul d l * s.dye d l =
      relay o x (a.tap c q) (a.weight c l.1.point (take o) p q pin.t)
        (a.lens.pixel c l.1 q) (a.lens.pixel c l.1 q') pin.y pin.i pin.j * s.dye d' l) := by
  refine ⟨Prod.ext u.sky (Prod.ext u.clock ?_), fun ad => ?_⟩
  · dsimp only [issued]
    rw [h.shift_spot u.here u.rail, u.sample, u.there.scr]
  obtain ⟨t, t', eq⟩ := h.spoke hs u ad
  have v := h.ratio_eq hs (k:=stem₀) u.bridge t
  rw [f t t', eq, ticket_page c u.rail.1] at v
  have e : carrier c l.1 q q' * s.dye d l = x * s.dye d' l := by
    change x = _ * carrier c l.1 q q' at v
    rw [v, mul_comm _ (carrier ..), mul_assoc, mul_assoc, (h.admission hs).payable.unit ad, mul_one]
  rw [unroll, a.trim_idle u.open', h.packet_spot u.here u.rail]
  simp only [packet, u.sample, relay, Matrix.smul_apply, smul_eq_mul]
  rw [mul_right_comm, e, mul_right_comm]

/-! ## Pose test -/

open Weather

section

variable {w : Widths} (wm : w.Moderate b s.x)
include wm

theorem spot_track {d q} (v : j.Track w s.x c d q)
    {t} (ht : t ∈ delta) (z : (q t) ∈ j.a.Seats c)
    (i : CartInt l) (st : j.Stamp l.1 c)
    {t'} (ht' : t' ∈ delta) :
    Spot j l (d t').2.2 c (q t') :=
  ⟨i, st, (h.geo.weather.tracking wm v).seats ht ht' z, (v.point ht').screen⟩

end

theorem called (u : Call a r p pin l d d' c q q') (ad : s.Admits d' l) :
    s.Entry d c (stem₀).job l.1 (stem₀).page := by
  obtain ⟨t, _, eq⟩ := h.spoke hs u ad
  have f := t.entry
  rw [show (stem₀).code = l.1 from congrArg Prod.fst eq] at f
  exact f

theorem pose_call {w : Widths} (wm : w.Moderate b s.x) (time : dust b ≤ w.time)
    {d} (v : s.ZoomPose (w.scope b) d) {t} (ht : t ∈ delta)
    (u : Call a r p pin l (d t) d' c q q') (ad : s.Admits d' l) :
    ∃ D z, s.ZoomPose (w.scope b) D ∧ Arc z ∧ ∀ t ∈ delta,
      (P).back (d t) l = D t ∧
      (s.Admits (D t) l → (P).mul (d t) l * s.dye (d t) l = z t * s.dye (D t) l) := by
  have sp := (h.spoke hs u ad).1
  have e := anchor hs (h.called hs u ad) u.here.ne
  obtain ⟨Q, T, eq⟩ := h.geo.weather.pose wm v ht u.here.point (pulse hs sp.active)
  let Q' := fun t => a.fetch c l.1.point p (Q t) pin.t
  let D := fun t => j.patron c (d t) (Q' t)
  have eq' : Q' t = q' := (congrArg (fun x => a.fetch c l.1.point p x pin.t) eq).trans u.sample
  obtain ⟨T', wt, f⟩ := h.fetching hs wm (k:=stem₀) T
    (h.persists hs wm v ht zero_mem_delta sp) p pin.t ⟨_, ht, show Q' t ∈ _ from eq' ▸ u.there.seated.1⟩
  change j.Track w s.x c D Q' at T'
  refine ⟨D, _, h.geo.weather.zoom T', relay_oils arc_oils o f
    (h.lid_arc wm T).ofK (wt (take o)).ofK
    (h.pixel_arc time e T) (h.pixel_arc time e T')
    (y:=fun _ => pin.y) (fun _ _ => .const _) pin.i pin.j, ?_⟩
  intro x hx
  have g : Call a r p pin l (d x) (D x) c (Q x) (Q' x) :=
    ⟨u.rail, u.open',
      h.spot_track hs wm T ht (eq ▸ u.here.seated) u.here.lattice u.here.stamp hx,
      h.spot_track hs wm T' ht (eq' ▸ u.there.seated) u.there.lattice u.there.stamp hx,
      rfl, rfl, rfl⟩
  exact h.relay_rule hs g (fun _ _ => rfl)

theorem plays_tail : Plays s r P where
  carry _ _ i v := (h.carry_tail hs i v).imp_right Or.inr
  mixed i := h.tails_mixed hs i ..
  pose _ wm _ time _ _ _ v i ht u :=
    let ⟨_, _, _, g, _⟩ := h.call hs i u
    h.pose_call hs wm ((dust_le b).trans time) v ht g u.admits

/-! ## Wage test -/

theorem turn_call (R : Round s w d l x)
    (u : Call a r p pin l d d' c q q') (ad : s.Admits d' l) (zone : w.Zone s d') :
    ∃ z, (w.wash j).ok z ∧ ∀ t ∈ (w.wash j).set,
      let l' := w.turn (t-x) l
      (P).back d l' = d' ∧
      (s.Admits d' l' → (P).mul d l' * s.dye d l' = z t * s.dye d' l') := by
  have e := h.called hs u ad
  obtain ⟨sp, sp', _⟩ := h.spoke hs u ad
  obtain ⟨z, hz, f⟩ := h.wand_fee hs R.zone R.start zone sp sp'
  -- Relay with fixed weight (direction fixed).
  refine ⟨_, relay_oils (ok_oils _) o hz (.const (a.tap c q))
    (.const (a.weight c l.1.point (take o) p q pin.t))
    (h.wand_pixel hs R.zone R.start e u.here.ne u.here.clue.patch)
    (h.wand_pixel hs R.zone R.start e u.here.ne u.there.clue.patch)
    (y:=fun _ => pin.y) (fun _ _ => .const _) pin.i pin.j, ?_⟩
  intro t ht
  have g : Call a r p pin (w.turn (t-x) l) d d' c q q' :=
    ⟨(h.branches hs R.zone e _).1.mpr u.rail,
     mt (h.keep_turn hs R.zone e _ _).mp u.open', R.spot u.here ht, R.spot u.there ht,
     by rw [w.point]; exact u.sample, u.sky, u.clock⟩
  have fee := f t ht
  rw [← w.ticket] at fee
  have v := h.relay_rule hs (o:=o) g fee
  rw [w.point] at v
  exact v

theorem turns_tail : Turns s P w := by
  intro d l x hw i hx u
  have R := round hw i hx
  obtain ⟨_, _, _, v, e⟩ := h.call hs R.lattice u
  have zone : w.Zone s ((P).back d (w.turn x l)) := by
    cases w
    · exact e.inside hw
    · exact hw
  obtain ⟨z, hz, f⟩ := h.turn_call hs (o:=o) R v u.admits zone
  simp only [w.sub] at f
  exact ⟨_, z, zone, hz, f⟩

theorem actor_tail : Actor s r P :=
  (h.plays_tail hs).actor hs fun _ => h.turns_tail hs

theorem actor (r p pin) : Actor s r (a.issued r p pin) := by
  cases p
  · exact h.actor_home hs ..
  · exact h.actor_tail hs

theorem troupe : Troupe s a.dock where
  buzz r := h.tour_buzz r fun _ => h.actor_home hs ..
  C r := h.touring (a.set_kernel .C) (h.actor hs r)
  T r := h.touring (a.set_kernel .T) (h.actor hs r)

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Backdrop

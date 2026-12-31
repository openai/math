module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tailor.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Satin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Gang.Pitch

/-!
# Apertures on glider pencils: widths and geometry

Criteria for using the apertures of `Glide.Tailor.Pattern`.
This includes:

* Sharp widths near a post: depth width relative to the depth. In
  particular the shortening of an arc, which only happens at low
  depth, does not harm these widths.
* Uniform widths (charged for the tape's cutoff).
* Geometry of exposures: on any ink we are in the right
  geometry, with deck relationships that exactly preserve
  aperture settings, and within a bounded number of tags.
* Results `illume` and `solo` on the installed halves, for given
  financing.

At a stage, the width charges needed for masking and the geometry
bounds are all available. Thus we get a layer of painted halves,
as required by `Glide.Lining`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tailor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open Ultra ZoomCalc Stage Silo DSL T.Glide
open Pigment Strip
variable [Zoom]

/-! ## The width test -/

lemma low_of_twice {x y : K} {p : ℝ} (l : Low p x) (hx : 0 < x)
    (h : x ≤ 2*y) : Low p y := by
  simpa using
    (l.div (Price.ofNat 2) two_ne_zero).of_abs_le
      (show |x/2| ≤ |y| from le_trans (by rw [abs_of_pos (by karith [hx])]; karith [h]) (le_abs_self y))

lemma half_lt {x y : K} {p : ℝ} (l : Low p x) (hx : 0 < x)
    (h : High p (y-x)) : x/2 < y := by
  have hl : Low p (x/2) := by simpa using l.div (Price.ofNat 2) two_ne_zero
  have r := h.abs_lt hl
  rw [abs_of_pos (show 0 < x/2 by karith [hx]), abs_lt] at r
  karith [r.1]

/-! ### Small variation on the domain in question -/

section
variable {X : Type} [Arcs X]
structure Easy (U : Set X) (x : X) (p : ℝ) (f : X → K) : Prop where
  hol : Hol f U
  diff : ∀ y ∈ U, High p (f y - f x)

namespace Easy
variable {U : Set X} {x : X} {p : ℝ} {f g : X → K} {c : K}
variable (h : Easy U x p f)

lemma const (c : K) : Easy U x p (fun _ => c) :=
  ⟨Hol.const _, fun _ _ => mem_disc_self⟩

lemma step [ElemTheory] (h : Easy U x 0 f) : Hol (fun y => step (f y)) U :=
  (hol_smoothTransition (f x)).comp h.hol (fun _ hy => h.diff _ hy)

include h

lemma add (k : Easy U x p g) : Easy U x p (fun y => f y + g y) := by
  refine ⟨h.hol.add k.hol, fun y hy => ?_⟩
  rw [add_sub_add_comm]
  exact (h.diff y hy).add (k.diff y hy)

lemma sub (k : Easy U x p g) : Easy U x p (fun y => f y - g y) := by
  refine ⟨h.hol.sub k.hol, fun y hy => ?_⟩
  rw [sub_sub_sub_comm]
  exact (h.diff y hy).sub (k.diff y hy)

lemma scale (q : Price 0 c) : Easy U x p (fun y => c * f y) := by
  refine ⟨(Hol.const _).mul h.hol, fun y hy => ?_⟩
  rw [←mul_sub]
  simpa only [zero_add] using q.mul_high (h.diff y hy)

lemma div (l : Low p c) : Easy U x 0 (fun y => f y / c) := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [div_eq_mul_inv]
    exact h.hol.mul (.const _)
  · rw [←sub_div]
    simpa only [sub_self] using (h.diff y hy).div l

end Easy
end
namespace Kit

/-- Sufficient width budget at `x`. -/
def Safe (k : Kit K) (p : ℝ) (x : K) : Prop :=
  (0 < x ∧ Low p x) ∨ Low p k.tape.low

variable {k : Kit K} {d p : ℝ} {x y t c : K}

lemma Safe.shift (s : k.Safe p x) (hy : High p (y-x)) : k.Safe p y := by
  rcases s with ⟨hx,l⟩|l
  · have h := half_lt l hx hy
    exact .inl ⟨by karith [hx,h], low_of_twice l hx (by karith [h])⟩
  · exact .inr l

variable [Request] [Design] [Block]

/-- Enough to prove width of the masks. -/
structure Stable (k : Kit K) (d : ℝ) : Prop extends k.Good where
  width : k.tape.width = k.w.Δ^6
  step_eq : k.tape.step = K.smoothTransition
  d0 : 0 ≤ d
  fee : ExactPrice d k.w.Δ
  gain {p : ℝ} {x c : K} : k.tape.Guard 45 k.i x c → Low p c →
    Hol k.gain (disc (p + 16*d) x)

namespace Stable
variable (g : k.Stable d)
include g

lemma safe (h : k.tape.Guard 49 k.i x c) (l : Low p c) :
    0 < x ∧ Low p x := by
  have b := h.here.size g.good.toGood
  have hc := g.good.post_pos h.1
  exact ⟨by karith [hc,b.2], low_of_twice l hc b.2⟩

lemma cover (s : k.Safe p x) (h : k.tape.Guard 49 k.i x c) :
    Low p c := by
  rcases s with ⟨hx,l⟩ | l
  · exact low_of_twice l hx (h.here.size g.good.toGood).1
  · refine l.of_abs_le ?_
    rw [abs_of_pos g.good.low]
    exact (g.good.bound h.1 h.2.1).1.trans (le_abs_self _)

lemma slot (s : k.Safe p x) : Low p (max x k.tape.low) := by
  rcases s with ⟨hx,l⟩ | l <;> refine l.of_abs_le (le_trans ?_ (le_abs_self _))
  · rw [abs_of_pos hx]
    exact le_max_left _ _
  · rw [abs_of_pos g.good.low]
    exact le_max_right _ _

lemma shift (s : k.Safe p x) (hy : y ∈ disc (p+64*d) x) :
    k.Safe p y :=
  s.shift ((mem_disc.mp hy).mono (by karith [g.d0]))

variable [ElemTheory]

lemma stripe (s : k.Safe p x) {r} (hr : r ∈ Set.Icc (0:K) 48) :
    Hol (k.strip r) (disc (p+64*d) x) := by
  intro a ha map
  have ray : k.tape.Ray a := by
    refine ⟨g.good, g.step_eq, ha, fun y hy z hz => ?_⟩
    have hi := (mem_disc.mp (map hz)).sub_trans (mem_disc.mp (map hy)).sub_symm
    refine g.good.fine hi ?_
    rw [g.width]
    exact ((g.fee.low.pow 6).mul (g.slot (g.shift s (map hy)))).mono
      (by norm_num; karith [g.d0])
  exact ray.shade hr k.i

/-- The switch which shortens the arc at low depth is analytic
even for disc size tied to the current level rather than to Hdiam:
at deeper levels we stay clear of the switch. -/
lemma switch (hx : 0 < x) (l : Low p x) :
    Hol (fun y => step (20 * (y / k.w.Hdiam - 0.25))) (disc p x) := by
  rcases le_total x k.w.Hdiam with h|h
  · have ld := l.of_abs_le (show |x| ≤ |k.w.Hdiam| from
      by rw [abs_of_pos hx, abs_of_pos g.diam]; exact h)
    refine (hol_smoothTransition (20 * (x / k.w.Hdiam - 0.25))).comp ?_ ?_
    · simp only [div_eq_mul_inv]
      exact (Hol.const _).mul ((Hol.id.mul (.const _)).sub (.const _))
    · intro y hy
      apply mem_disc.mpr
      rw [←mul_sub, sub_sub_sub_cancel_right, ←sub_div]
      simpa using (Price.ofNat 20).mul_high ((mem_disc.mp hy).div ld)
  · refine (Hol.const 1).congr (fun y hy => (step_one ?_).symm)
    have a : 1/2 ≤ y/k.w.Hdiam := (le_div_iff₀ g.diam).mpr
      (by karith [half_lt l hx (mem_disc.mp hy), h])
    karith [a]

lemma target_hol (hx : 0 < x) (l : Low p x) (i : Bool) :
    Hol (k.target i) (disc p x) := by
  have w := g.switch hx l
  cases i
  · exact Hol.const _
  · exact (w.mul (.const _)).add (((Hol.const _).sub w).mul (.const _))

section
omit [ElemTheory]

lemma price_target (i y) : Price 0 (k.target i y) := by
  have b := g.target_bounds i y
  refine Price.one.of_abs_le ?_
  rw [abs_one, abs_of_pos (g.gap_pos.trans_le b.1)]
  exact b.2.trans g.door_le

lemma price_gain (y) : Price 0 (k.gain y) := by
  refine (Price.ofNat 2).of_abs_le (le_trans ?_ (le_abs_self _))
  change _ ≤ 2
  rw [abs_of_pos (g.speed_pos y)]
  karith [(g.speed y).2]

lemma price_a : Price 0 k.h.ann.a := by
  refine Price.one.of_abs_le ?_
  rw [abs_one, abs_of_pos g.scale.1]
  exact g.scale.2

end

local notation "U" => Set.prod (disc (p+64*d) x) (disc (64*d) t)

omit [ElemTheory] in
lemma time : Easy U (x,t) d Prod.snd :=
  ⟨Hol.id.snd, fun _ hy => (mem_disc.mp hy.2).mono (by karith [g.d0])⟩

omit [ElemTheory] in
lemma easy_clock : Easy U (x,t) 0 (fun y => k.clock y.2) :=
  (g.time.scale (Price.ofNat 4)).div g.fee.low

variable [ArcTheory]

omit [ElemTheory] in
lemma reduce {f : K → K} {q : ℝ} (h : Hol f (disc q x))
    (hf : ∀ y, Price 0 (f y)) (hq : q ≤ p + 16*d) :
    Easy U (x,t) d (fun y => f y.1) := by
  have m : Set.MapsTo Prod.fst U (disc q x) :=
    fun _ hy => (mem_disc.mp hy.1).mono (by karith [hq,g.d0])
  exact ⟨h.comp Hol.id.fst m, fun _ hy =>
    (h.high_sub_disc (fun y _ => hf y) (m hy) mem_disc_self (mem_disc.mp hy.1)).mono
      (by karith [hq,g.d0])⟩

omit [ElemTheory] in
lemma time_gain (h : k.tape.Guard 45 k.i x c) (l : Low p c) (ht : |t| ≤ 4) :
    Easy U (x,t) d (fun y => k.gain y.1 * y.2) := by
  have f := g.reduce (t := t) (g.gain h l) g.price_gain le_rfl
  refine ⟨f.hol.mul Hol.id.snd, fun y hy => ?_⟩
  change High d (k.gain y.1 * y.2 - k.gain x * t)
  refine High.sub_trans (b := k.gain y.1 * t) ?_ ?_
  · rw [←mul_sub]
    simpa only [zero_add] using (g.price_gain _).mul_high (g.time.diff y hy)
  · rw [←sub_mul]
    have pt : Price 0 t := (Price.ofNat 4).of_abs_le (ht.trans (le_abs_self _))
    simpa only [add_zero] using (f.diff y hy).mul_price pt

variable {b r : K}

/-- Factor the angular gate; neither the corner at the min nor a
tiny gap margin eats into the width. -/
lemma yaw_gate (h : k.tape.Guard 45 k.i x c) (l : Low p c) (ht : |t| ≤ 4)
    (i : Bool) (hb : 1 ≤ b) :
    Hol (fun y => k.gate i b y.1 (k.yaw y.1 y.2)) U := by
  have xl := g.safe (h.mono g.good (by karith)) l
  have f := g.reduce (p := p) (t := t)
    (g.target_hol xl.1 xl.2 i) (g.price_target i) (by karith [g.d0])
  have gate {m} (hm : Easy U (x,t) d m) :
      Hol (fun y => k.gate i b y.1 (m y)) U :=
    ((Easy.const _).add ((hm.sub f).div g.fee.low)).step
  have w := g.time_gain h l ht
  simp only [g.gate_split hb]
  exact (gate ((Easy.const _).add w |>.scale g.price_a)).mul
    (gate ((Easy.const _).sub w |>.scale g.price_a))

omit [ArcTheory] in
lemma stripe_plane (s : k.Safe p x) (hr : r ∈ Set.Icc (0:K) 48) :
    Hol (fun y => k.strip r y.1) U :=
  (g.stripe s hr).comp Hol.id.fst (fun _ hy => hy.1)

/-- If this mask ever lights up (on the test domain), center the
angular calculation there. -/
lemma wash_plane (s : k.Safe p x) (i : Bool)
    (hr : r ∈ Set.Icc (0:K) 45) (hb : b ∈ Set.Icc (1:K) 8) :
    Hol (fun y => k.wash i r b y.1 y.2) U := by
  by_cases n : ∀ y ∈ U, k.wash i r b y.1 y.2 = 0
  · exact (Hol.const 0).congr (fun y hy => (n y hy).symm)
  push Not at n
  obtain ⟨y,hy,n⟩ := n
  have pos := lt_of_le_of_ne (g.wash_range ..).1 (Ne.symm n)
  have t' := (g.travel (g.yaw_pos pos hb.2)).2
  obtain ⟨c,v⟩ := g.good.active hr.1 (pos.trans_le g.wash_le).ne'
  have h := v.mono g.good hr.2
  have l := g.cover (g.shift s hy.1) (h.mono g.good (by karith))
  have gate := g.yaw_gate h l t' i hb.1
  rw [disc_eq hy.1, disc_eq hy.2] at gate
  exact (g.stripe_plane s ⟨hr.1, hr.2.trans (by karith)⟩).mul gate

theorem dye_plane (s : k.Safe p x) (i : Tint) : Hol (k.dye i) U := by
  have b := g.easy_clock (x := x) (p := p) (t := t)
  cases i with
  | hinge => exact b.step
  | plus => exact ((Easy.const _).sub b).step
  | minus => exact ((Easy.const _).add b).step
  | radial | shine => exact g.stripe_plane s ⟨by karith, by karith⟩
  | _ => exact g.wash_plane s _ ⟨by karith, by karith⟩ ⟨by karith, by karith⟩

/-- Paint width relative to the strip. -/
theorem sturdy (h : k.tape.Guard 45 k.i x c) (l : Low p c) (i : Tint) :
    Hol (k.dye i) U :=
  g.dye_plane (.inl (g.safe (h.mono g.good (by karith)) l)) i

end Stable

/-! ## Uniform widths -/

structure Wide (k : Kit K) (d p : ℝ) : Prop extends k.Stable d where
  p0 : 0 ≤ p
  low : Low p k.tape.low

namespace Wide
variable {q : ℝ} (g : k.Wide d p)
variable (hq : p+64*d ≤ q) {z : Coord K}

omit [Request] [Design] [Block] in
lemma plane_hol : Hol k.plane (disc q z) :=
  ((Hol.const _).mul ((Hol.id.fst.apply 2).neg.sub (.const _))).pair Hol.id.snd

include g hq

lemma plane_map :
    Set.MapsTo k.plane (disc q z)
      (disc (p+64*d) (k.plane z).1 ×ˢ disc (64*d) (k.plane z).2) := by
  intro y hy
  have H := mem_disc.mp hy
  refine ⟨mem_disc.mpr ?_, H.snd.mono (by karith [g.p0,hq])⟩
  change High _ (_*(-y.1 2-_) - _*(-z.1 2-_))
  rw [←mul_sub, sub_sub_sub_cancel_right]
  rw [show -y.1 2 - -z.1 2 = -(y.1 2 - z.1 2) by karith]
  exact (g.price_a.mul_high (H.fst.apply 2).neg).mono (by karith [hq])

variable [ArcTheory] [ElemTheory]

theorem paint_hol (i) : Hol (k.paint i) (disc q z) :=
  (g.dye_plane (.inr g.low) i).comp plane_hol (g.plane_map hq)

theorem tag_hol (j) : Hol (k.tag j) (disc q z) := by
  have e : Easy (disc q z) z 0 (fun y => y.1 0) :=
    ⟨Hol.id.fst.apply 0, fun _ h =>
      ((mem_disc.mp h).fst.apply 0).mono (by karith [hq,g.p0,g.d0])⟩
  have sub := e.sub (.const (center j))
  exact Hol.mul
    ((g.wash_plane (.inr g.low) _ ⟨by karith, by karith⟩ ⟨by karith, by karith⟩).comp
      plane_hol (g.plane_map hq))
    (((Easy.const _).add sub).step.mul ((Easy.const _).sub sub).step)

omit hq in
/-- On a plateau, the paint is positive on an entire neighborhood. -/
lemma persists {i} (h : k.paint i z = 1) :
    ∀ᶠ y in nhdsZ z, 0 < k.paint i y := by
  refine (Filter.eventually_mem_set.mpr (disc_mem_nhdsZ (p+64*d))).mono (fun y hy => ?_)
  have b (w) : Price 0 (k.paint i w) := by
    have hr := g.dye_range i (k.plane w)
    exact Price.one.of_abs_le (by rw [paint, abs_one, abs_of_nonneg hr.1]; exact hr.2)
  have hi := (g.paint_hol le_rfl i).high_sub_disc (fun w _ => b w)
    hy mem_disc_self (mem_disc.mp hy)
  rw [zero_add, sub_self, h] at hi
  have l : Low 0 (1 : K) := ExactPrice.one.low
  exact lt_trans (by karith) (half_lt l zero_lt_one hi)

variable {L : Hy (Kit ℝ)} (l : k.Link L)
include l

theorem uniform (i) : UniformZ q (fun z : K × Coord K => k.paint i z.2) where
  lifts := ⟨fun z => L.paint i z.2,
    fun _ _ _ r => l.paint i trivial r.snd⟩
  hol w := (g.paint_hol (z := w.2) hq i).comp Hol.id.snd (fun _ h => (mem_disc.mp h).snd)

theorem uniform_tag (j) : UniformZ q (fun z : K × Coord K => k.tag j z.2) where
  lifts := ⟨fun z => L.tag j z.2,
    fun _ _ _ r => l.tag j trivial r.snd⟩
  hol w := (g.tag_hol (z := w.2) hq j).comp Hol.id.snd (fun _ h => (mem_disc.mp h).snd)

theorem uniform_shine : UniformZ q (fun z : K × Launch K => k.paint .shine (z.2,0)) where
  lifts := ⟨fun z => L.paint .shine (z.2,0),
    fun _ _ _ r => l.paint .shine trivial (r.snd.pair .zero)⟩
  hol w := (g.paint_hol (z := (w.2,0)) hq .shine).comp (Hol.id.snd.pair (.const _))
    (fun _ h => (mem_disc.mp h).snd.pair (mem_disc.mp (mem_disc_self (x := (0:K)))))

end Wide
end Kit

/-! ## Putting the masks on the geometry

Below, a positive patch of ink (the widest light) implies
`Exposure`: we are actually on the shelf, and the view is the
right one. We will use this for

* location;
* deck and tagging (uniqueness of lifts);
* the band.
-/

variable [Request] [Design] [Forecast] [Block] [Spindle]
variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

/-- The conditions for installing a piece, without the width
charges depending on a particular toll. -/
structure SceneAt (u : Take) (dw : ℝ) : Prop extends
    (pattern u).Wide u.b.slip.dialPrices.Δ (pCut dw u.b.slip u.crop) where
  slats : Slatted u.b.hall u.b.slip.dial u.crop (pattern u).tape
  cut : Cut u
  render : Opened u
  link : (pattern u).Link (rawPattern u)
  shadow : Tailor.shadow u.b.print u.crop u.color = pattern u
  role : u.role = .fly
  studio : Studio u.b.hall dw Cinema.camera
  reel (v) : ∃ w, Reel u.b.hall dw w (u.b.nom v)
  regular : u.b.hall.ann.Regular u.b.slip.dialPrices.Δ
  room : 2 * tip u.b.hall ≤ u.b.hall.ann.a * u.b.hall.ann.quiet
  error : u.b.hall.d ^ s 626 ≤ 1/2
  time (x) : Price (-u.b.slip.dialPrices.Δ) ((spindleTable u).shiftT x)

def shot (a : Take) := (pattern a).drum.frame a.b.hall a.color

variable (a : Take) {dw : ℝ}
local notation "H" => a.b.hall
local notation "W" => a.b.slip.dial
local notation "B" => a.b.hall.ann
local notation "Δ" => a.b.slip.dialPrices.Δ
local notation "p" => pCut dw a.b.slip a.crop
local notation "V" => shot a
local notation "D" => pattern a
local notation "F" => stamped a

/-- Where we actually have paint. -/
structure Exposure (e : Bool) (v : K) (z : Coord K) : Prop where
  guard : ∃ c, Engaged a z c ∧ spindleGuard a 44 (pair a z).1 c
  height : (V e z).x ∈ Set.Ioc 0 (tip H)
  span : (V e z).Span H
  envelope : Viewer.Envelope H W a.crop (V e z)
  pos : observed H (a.b.nom v) (V e z) = (F e v).win.pos z

namespace SceneAt
variable {a} (g : SceneAt a dw) {e i : Bool} {v : K} {z y : Coord K}
include g

omit g [Cinema] in
lemma yaw : (V e z).margin B = (D).yaw (pair a z).1 z.2 :=
  (D).margin e (spindleTable a) z

lemma bounds : Bounds H W := g.toBounds

/-- A patch of ink: radial mask yields a seat within the slats,
angular mask keeps it within the view. -/
lemma expose (h : 0 < (F e v).ink z) : Exposure a e v z := by
  change 0 < (D).wash false 34 8 (pair a z).1 z.2 at h
  obtain ⟨c,m⟩ := g.good.active (by karith) (h.trans_le g.wash_le).ne'
  have ang : gap H - 8*(W).Δ < (V e z).margin B := by
    rw [yaw]
    exact g.wash_angle h
  have eng : Engaged a z c :=
    ⟨m.mono g.good (by karith), (g.travel (g.yaw_pos h (by karith))).1⟩
  obtain ⟨high,depth,floor⟩ := g.slats.height (m.mono g.good (by karith))
  change (V e z).x ∈ Set.Ioc 0 (tip H) at high
  have valid : (V e z).Good H :=
    ⟨by rw [abs_of_pos high.1]; karith [high.1,high.2],
     by karith [ang,g.bounds.gap_big,g.bounds.delta]⟩
  refine ⟨⟨c,eng,m.mono g.good (by karith)⟩, high,
    ⟨valid.1, by karith [valid.2,g.bounds.gap_pos]⟩,
    ⟨valid,depth,floor,by karith [ang,g.bounds.delta]⟩, ?_⟩
  -- The stationary view is carried to the actual arc.
  obtain ⟨_,r⟩ := g.reel v
  exact (g.studio.shadow r (model a.color) e _ valid).trans (g.cut.ride eng e v).symm

lemma checked (h : (F e v).Check z) : Exposure a e v z :=
  g.expose (zero_lt_one.trans_eq (g.check h).symm)

lemma shown (h : (lamp (F e v)).Shows z) : (F e v).Check z := by
  left
  rcases h with h|h|h
  · exact g.visible_light h
  · exact .inr h
  · exact .inl h

lemma clearance {b r : K}
    (h : 0 < (D).wash true r b (pair a z).1 z.2) :
    -b ≤ (V e z).clear H W := by
  apply (le_div_iff₀ g.bounds.delta).mpr
  have az : gapAt H W (V e z).x - b * (W).Δ < (V e z).margin B := by
    rw [yaw]
    exact g.wash_angle h
  karith [az]

lemma lights : Lights H W (a.b.nom v) a.color e a.crop (lamp (F e v)) (D).drum where
  gain x := ⟨le_trans (by karith) (g.speed x).1, (g.speed x).2.trans (by karith)⟩
  shine _ := rfl
  power h := g.power h
  peak {z} h c := by
    refine g.peak (f := spindleBare a e v) h ?_
    have l := (le_div_iff₀ g.bounds.delta).mp c
    change 0 * (W).Δ ≤ (V e z).margin B - _ at l
    rw [yaw, zero_mul] at l
    exact sub_nonneg.mp l
  short h := le_trans (by karith) (g.clearance h)
  shows h :=
    let ex := g.checked (g.shown h)
    ⟨ex.envelope, ex.pos⟩
  near h := le_trans (by karith) (g.clearance h)
  plus h := g.plus (f := spindleBare a e v) h
  minus h := g.minus (f := spindleBare a e v) h

lemma germ [ArcTheory] [ElemTheory] (h : (lamp (F e v)).Shows z) :
    observed H (a.b.nom v) ∘ V e =ᶠ[nhdsZ z] (F e v).win.pos :=
  (g.persists (i := .ink) (g.check (g.shown h))).mono (fun _ h => (g.expose h).pos)

lemma mark (h : Within a i (V e z)) :
    (F e v).mark i z = (D).dye .radial ((pair a z).1,0) := by
  refine g.level_wash ?_
  change (D).target i (pair a z).1 - (5-1)*(W).Δ ≤ (D).yaw (pair a z).1 z.2
  unfold Within at h
  rw [yaw] at h
  rw [show (5:K)-1 = 4 by karith]
  cases i <;> exact h

lemma projects (v) : Projects H (a.b.nom v) (Cinema.camera.move H (a.b.nom v)) := by
  obtain ⟨_,r⟩ := g.reel v
  exact g.studio.projects r

lemma circuit (e) : Circuit H (model a.color) (spindleTable a) e dw := by
  obtain ⟨_,r⟩ := g.reel 0
  exact g.studio.circuit r _ e

/-! ### Comparing lifts -/

/-- Deck displacement back in the launch labels. -/
structure Repeat (z y : Coord K) : Prop where
  pitch : z.1 2 = y.1 2
  time : z.1 1 = y.1 1
  flight : z.2 = y.2
  turn : Turn (z.1 0 - y.1 0)

omit g [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] in
lemma plane_congr (hp : z.1 2 = y.1 2) (ht : z.2 = y.2) :
    (D).plane z = (D).plane y := by
  unfold Kit.plane level
  rw [hp, ht]

lemma position (hz : Exposure a e v z) (hy : Exposure a i v y) :
    ((F e v).win.pos z = (F i v).win.pos y) ↔
    (V e z).cart B = (V i y).cart B := by
  rw [←hz.pos, ←hy.pos]
  exact (g.projects v).left.injective.eq_iff

lemma orbit (hz : Exposure a e v z) (hy : Exposure a e v y) :
    ((F e v).win.pos z = (F e v).win.pos y) ↔ Repeat z y := by
  refine (g.position hz hy).trans (((g.circuit e).deck hz.span hy.span).trans ?_)
  unfold scaleTime
  dsimp only
  constructor
  · rintro ⟨hp,ht,hf,r⟩
    have h : level B z.1 = level B y.1 := by unfold level; rw [hp]
    rw [h] at hf
    exact ⟨hp,ht,mul_left_cancel₀ (g.speed_pos _).ne' hf,r⟩
  · intro k
    refine ⟨k.pitch,k.time,?_,k.turn⟩
    unfold level
    rw [k.flight, k.pitch]

lemma cross (hz : Exposure a e v z) (hy : Exposure a i v y)
    (h : (F e v).win.pos z = (F i v).win.pos y) :
    let m : K := Wing.sign e * Wing.sign i
    z.1 2 = y.1 2 ∧ m * z.1 1 = y.1 1 ∧ Turn (m * z.1 0 - y.1 0) := by
  have cart := (g.position hz hy).mp h
  have leg := (g.studio.rules.uniq hz.span hy.span cart).1
  let z' := relabel e i (scaleTime H (D).gain z)
  have eq : (spindleTable a).view H (model a.color) i z' = V e z :=
    (g.circuit e).swap leg.symm hz.span
  obtain ⟨h₂,h₁,_,h₀⟩ := ((g.circuit i).deck (a := z') (by rw [eq]; exact hz.span)
    hy.span).mp (by rw [eq]; exact cart)
  exact ⟨h₂,h₁,h₀⟩

lemma echo (hz : (F e v).Check z) (hy : (F e v).Check y)
    (h : (F e v).win.pos z = (F e v).win.pos y) : (F e v).Echo z y :=
  let r := (g.orbit (g.checked hz) (g.checked hy)).mp h
  Kit.echo (plane_congr r.pitch r.flight)

lemma unique {j}
    (hz : 1/10 < (F e v).win.tag j z) (hy : 1/10 < (F e v).win.tag j y)
    (h : (F e v).win.pos z = (F e v).win.pos y) : z = y := by
  have r := (g.orbit (g.checked (.inr ⟨j,hz⟩)) (g.checked (.inr ⟨j,hy⟩))).mp h
  refine Prod.ext (funext fun n => ?_) r.flight
  fin_cases n
  · exact Kit.pane_unique (Kit.pane_nonzero hz) (Kit.pane_nonzero hy) r.turn
  · exact r.time
  · exact r.pitch

lemma place_tag (h : (F e v).Visible z) :
    ∃ y j, (F e v).win.pos z = (F e v).win.pos y ∧ 9/10 ≤ (F e v).win.tag j y := by
  obtain ⟨r,tr,j,hj⟩ := Kit.pane_one (z.1 0)
  let y : Coord K := (![r,z.1 1,z.1 2],z.2)
  have ry : Repeat z y := ⟨rfl,rfl,rfl,tr⟩
  have good : (F e v).win.tag j y = 1 := by
    change (D).label ((D).plane y) * Kit.pane j r = 1
    rw [←plane_congr ry.pitch ry.flight, g.labeled h, hj, mul_one]
  have tag : (F e v).Check y := .inr ⟨j,by rw [good]; karith⟩
  exact ⟨y,j,(g.orbit (g.checked (.inl h)) (g.checked tag)).mpr ry,by rw [good]; karith⟩

/-! ### Band -/

/-- Still in near pitches throughout the required level range. -/
lemma near {u} (hx : |(B).x u| ≤ 2 * tip H) : (B).Near u := by
  have h' := hx.trans g.room
  rw [Ann.x, abs_mul, abs_of_pos g.regular.a.pos] at h'
  have h := le_of_mul_le_mul_left h' g.regular.a.pos
  exact lt_of_le_of_lt (abs_sub_le u (B).pdag (B).p₀)
    (by karith [h,g.regular.pdag,g.regular.quiet.pos,g.regular.quiet_small])

/-- The stationary level of a location isn't too cheap (relative
to the depth cutoff). -/
lemma price_floor (h : Exposure a e v z) :
    Low p (V e z).x := by
  obtain ⟨_,_,hc⟩ := h.guard
  exact low_of_twice g.low g.good.low
    ((Tape.Guard.mono hc g.good (by karith)).lower g.good)

lemma actual_level (h : Exposure a e v z) :
    (H).level ((F e v).win.pos z) ∈ Set.Icc ((V e z).x / 2) (2 * tip H) := by
  rw [←h.pos]
  have l := (g.projects v).level ((V e z).cart B)
  rw [g.studio.rules.level h.span, abs_of_pos h.height.1] at l
  have r := abs_le.mp (l.trans (mul_le_mul_of_nonneg_right g.error h.height.1.le))
  change (H).level ((Cinema.camera.move H (a.b.nom v)).fwd ((V e z).cart B)) ∈ _
  exact ⟨by karith [r.1], by karith [r.2,h.height.2,h.height.1]⟩

lemma band (hv : (F e v).Glit z) {q : ℝ} (hq : 2*p + 6*Δ ≤ q) :
    let y := (F e v).win.pos z
    0 < (D).band y ∧ Price (-q) ((D).band y) ∧ Low q ((D).band y) ∧
      Hol (fun z => (D).band z.2) (disc q (v,y)) := by
  intro u
  have h : Exposure a e v z :=
    g.checked (.inl (hv.elim (fun h => g.visible_light (positive h))
      (fun h => .inr (positive h))))
  obtain ⟨l,r⟩ := g.actual_level h
  have lu : 0 < (H).level u := (half_pos h.height.1).trans_le l
  have ru : |(H).level u| ≤ 2 * tip H := by rw [abs_of_pos lu]; exact r
  refine ⟨pow_pos (mul_pos lu (pow_pos g.delta _)) _, ?_, ?_, ?_⟩
  · have cost : Price 0 ((H).level u) := (Price.ofNat 2).of_abs_le
      (ru.trans ((show 2*tip H ≤ 2 by karith [g.bounds.tip_range.2]).trans (le_abs_self _)))
    exact ((cost.mul (g.fee.price.pow 3)).pow 2).mono (by karith [hq,g.p0,g.d0])
  · have low := low_of_twice (g.price_floor h) h.height.1
      (show (V e z).x ≤ 2 * (H).level u by
        change _ ≤ (H).level u at l
        karith [l])
    exact ((low.mul (g.fee.low.pow 3)).pow 2).mono (by karith [hq])
  · have pitch := g.regular.pitch_reg.hol u (g.regular.near_wide (g.near ru))
    have lev : Hol (H).level (disc Δ u) :=
      (Hol.const _).mul (pitch.sub (.const _))
    exact ((lev.mul (.const _)).pow 2).comp Hol.id.snd
      (fun _ h => (mem_disc.mp h).snd.mono (by karith [hq,g.d0,g.p0]))

/-! ### Window growth

Time coordinates could be very large. We keep track of them through

1. the unbounded longitudinal coordinates at launch (after the
   shifts);
2. the stationary track (shifts through Gaussian coordinates);
3. the change of positions.

In each step we only need a uniform price bound on the displacement.
-/

lemma translate {u} (n : (B).Near u) {q : K4} (hq : q 2 = u)
    {t : K} (ht : Price 0 t) :
    Price (-Δ)
      ((B).gauss u ((B).ungauss u q + t • (B).drift u) 0 - q 0) := by
  have start : (u,q) ∈ (B).udom :=
    ⟨n, by simpa [hq] using g.regular.near.pos⟩
  have z : (B).ungauss u q 2 = 0 := by
    have r := g.regular.ungauss_n start
    simpa [hq] using r
  have endp : (u, (B).ungauss u q + t • (B).drift u) ∈ (B).gdom := by
    refine ⟨n, ?_⟩
    change |(B).ungauss u q 2 + t*0| < _
    simpa [z] using g.regular.near.pos
  have drift := ht.mul (g.regular.τ_pos (g.regular.near_wide n)).val
  refine Price.sub_trans ((g.regular.gauss_shift endp).apply 0) ?_
  refine Price.sub_trans ?_ ((g.regular.ungauss_shift start).apply 0)
  change Price (-Δ) ((B).ungauss u q 0 + t * (B).τ u - (B).ungauss u q 0)
  simpa using drift

omit g [Request] [Design] [Forecast] [Block] [Spindle]
  [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] in
lemma sign_cost : Price 0 (Wing.sign e : K) := by
  cases e
  · exact Price.one
  · exact Price.one.neg

lemma pitch_near (h : Exposure a e v z) : (B).Near (-z.1 2) :=
  g.near h.span.1

-- The intermediate equality avoids comparing the two vectors.

omit g [Request] [Design] [Forecast] [Block] [Spindle]
  [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] in
private lemma pocket_time (b : Ann K) (r : K4) (x y : K)
    (l : b.pocket (b.unpocket r) = r) :
    b.pocket ![b.unpocket r 0, b.unpocket r 1, x, y] 0 = r 0 :=
  let first := fun (u : K4) => u 0 * b.pocketUnit * b.red
  have q (u : K4) : first ![u 0, u 1, x, y] = first u := rfl
  (q (b.unpocket r)).trans (congrFun l 0)

lemma cart_time (h : Exposure a e v z) :
    Price (-Δ) ((V e z).cart B 0 - Wing.sign e * z.1 1) := by
  let s := ((model a.color).leg e).hinge
  let z' := scaleTime H (D).gain z
  let o := (spindleTable a).origin B e s z.1
  let r := (spindleTable a).track B e s z'
  have n := g.pitch_near h
  have u : (B).pocket (V e z).q ∈ (B).band := by
    change (B).Wide ((B).atDepth ((B).x (-z.1 2)))
    rw [(B).atDepth_x g.regular.a.pos.ne']
    exact g.regular.near_wide n
  have as_track : (V e z).cart B 0 = r 0 := by
    refine (g.regular.toCharted.time u).trans ?_
    exact pocket_time B r _ _ (g.regular.pocket_unpocket r)
  rw [as_track]
  refine Price.sub_trans (b := o 0) ?_ ?_
  · obtain ⟨_,b,_⟩ := h.guard
    have time : Price 0 z'.2 :=
      (Price.ofNat 2).of_abs_le (b.lap.trans ((g.bounds.lap _).trans (le_abs_self _)))
    exact g.translate n (q := o) rfl ((sign_cost.mul time).mono (by karith))
  · change Price _ (Wing.sign e * (_ + _) - _)
    rw [mul_add, add_sub_cancel_left]
    exact (sign_cost.mul (g.time _)).mono (by karith)

section
omit g [Request] [Design] [Forecast] [Block] [Spindle]
  [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

-- Two elementary sup bounds.

private lemma size_time (x : K4) : |x 0| ≤ Cart.size x := by
  unfold Cart.size
  let i : Cart.Index K4 := ⟨0, ⟨⟩⟩
  refine le_trans ?_ (Finset.le_sup' (b := some i) _ ?_)
  · exact le_rfl
  · exact @Finset.mem_univ _ (_) _

private lemma size_le {r : K} (h : |z.2| ≤ r) (k : ∀ i, |z.1 i| ≤ r) :
    Cart.size z ≤ r := by
  apply Finset.sup'_le
  rintro (_| (⟨i,_⟩|_)) -
  · exact (abs_nonneg _).trans h
  · exact k i
  · exact h

private lemma move {x y u : K} (h : |y - Wing.sign e * x| ≤ u) : |x| ≤ |y| + u := by
  have u₀ : |Wing.sign e * x| = |x| := by cases e <;> simp [Wing.sign]
  rw [← u₀, add_comm]
  simpa only [sub_zero] using (abs_sub_le (Wing.sign e * x) y 0).trans
    (add_le_add ((abs_sub_comm _ _).trans_le h) le_rfl)

end

lemma actual_time (h : Exposure a e v z) :
    Price (-Δ) ((F e v).win.pos z 0 - Wing.sign e * z.1 1) := by
  refine Price.sub_trans ?_ (g.cart_time h)
  rw [←h.pos]
  refine (Price.one.of_abs_le ?_).mono (by karith [g.d0])
  exact le_trans (size_time (observed H (a.b.nom v) (V e z) - (V e z).cart B)) (by
    refine ((g.projects v).shift _).trans ?_
    rw [g.studio.rules.level h.span, abs_of_pos h.height.1, abs_one]
    karith [g.error*h.height.1.le,h.height.2,g.bounds.tip_range.2])

lemma pitch_price (h : Exposure a e v z) : Price 0 (z.1 2) := by
  have w : |-z.1 2 - (B).p₀| < (B).wide := g.regular.near_wide (g.pitch_near h)
  have k : Price 0 (-z.1 2 - (B).p₀) :=
    by simpa only [neg_zero] using g.regular.wide.val.of_abs_le (w.le.trans (le_abs_self _))
  simpa using (k.add g.regular.p₀).neg

lemma growth {τ : K} {q : ℝ}
    (hq : Δ < q) (l : 0 < τ) (cost : ExactPrice q τ)
    (tag : (F e v).win.Tagged z) :
    Cart.size z ≤ (1 + |(F e v).win.pos z 0| + τ⁻¹)^2 := by
  have check : (F e v).Check z := .inr tag
  have hz := g.checked check
  let u := τ⁻¹
  let t := (F e v).win.pos z 0
  have up : 0 < u := inv_pos.mpr l
  have tp := abs_nonneg t
  have allow {x} (hx : Price (-Δ) x) : |x| ≤ u :=
    ((hx.high (neg_lt_neg hq)).abs_lt cost.inv.low).le.trans_eq (abs_of_pos up)
  have free {x} (hx : Price 0 x) : |x| ≤ |t| + u :=
    (allow (hx.mono (by karith [g.d0]))).trans (le_add_of_nonneg_left tp)
  have loose {x : K} (h : |x| ≤ 5) : |x| ≤ |t| + u :=
    free ((Price.ofNat 5).of_abs_le (h.trans (le_abs_self _)))
  suffices Cart.size z ≤ |t| + u by
    change _ ≤ (1 + |t| + u)^2
    karith [sq_nonneg (|t|+u),this,up,tp]
  apply size_le
  · refine loose ((g.reach (zero_lt_one.trans_eq (g.check check).symm)).trans ?_)
    karith
  · intro n
    fin_cases n
    · exact loose (Kit.bounded tag)
    · exact move (allow (g.actual_time hz))
    · exact free (g.pitch_price hz)

lemma bare : (F e v).bare = spindleBare a e v := g.cut.bare e v

end SceneAt

/-! ## Running at a given toll -/

variable (dw) (t : Toll)

local notation "G" => spindleGear a t

/-- Extra ingredients for passing the ensemble tests. In particular
we need phase coherence under deck turns (which act very simply on
launch labels). -/
structure Play : Prop where
  spins : Spins a t
  pitch : Δ < (G).pitch
  width : 2*p + 64*Δ ≤ ask G
  theta (e v) {l c} : spindleGuard a 46 (level B l) c →
    (spindleBare a e v).shot.theta l = (wheel a.b).grid a.color c l / a.tau
  dub (e v) {l l' c} : spindleGuard a 46 (level B l) c →
    |level B l| ≤ 2 * tip H →
    l 2 = l' 2 → l 1 = l' 1 → Turn (l 0 - l' 0) →
    (spindleBare a e v).Dub G l l'

namespace SceneAt
variable {a dw t} (g : SceneAt a dw) (w : Play a dw t)
include g w

lemma pays : p + 64*Δ ≤ ask G := by karith [w.width,g.p0]

lemma groom (e v) : (F e v).Groom G where
  fit := by rw [g.bare]; exact w.spins.fit e v
  seat h := by
    obtain ⟨_,b,_⟩ := (g.expose (positive h)).guard
    rw [g.bare]
    exact w.spins.seat e v b
  grid _ := by rw [g.bare]; exact w.spins.grid ..
  aperture := g.aperture _ (by karith [g.pays w,g.p0,g.d0])
  between _ _ _ _ h h' := g.between h h'
  light _ := g.wash_range ..
  flag _ := g.wash_range ..
  haze _ _ := g.wash_range ..
  mark _ _ := g.wash_range ..
  tag := g.tag_range
  haze_light i _ h := g.haze_light i h
  haze_mark h := g.haze_mark h
  flag_mark h := g.flag_mark h
  mark_light _ i _ h := g.mark_light i h
  plain h := by cases h
  check h := g.check h
  echo h k := g.echo h k
  dub h k x := by
    have hz := g.checked (.inl (g.visible_light h))
    have hy := g.checked (.inl (g.visible_light k))
    obtain ⟨_,_,r⟩ := hz.guard
    obtain ⟨b,u,_,d⟩ := (g.orbit hz hy).mp x
    rw [g.bare]
    exact w.dub e v (Tape.Guard.mono r g.good (by karith)) hz.span.1 b u d
  cover h := g.place_tag h
  unique _ _ _ h k := g.unique h k
  growth h :=
    g.growth w.pitch (w.spins.fit e v).tau_pos (w.spins.fit e v).tau h

lemma broad [ArcTheory] [ElemTheory] (e) : Half.Broad G (F e) where
  groom := g.groom w e
  platform := by simp only [g.bare]; exact w.spins.platform e
  atSeat h := by
    obtain ⟨_,b,_⟩ := (g.expose (positive h)).guard
    simp only [g.bare]
    exact w.spins.atSeat e _ b
  thread _ := by simp only [g.bare]; exact w.spins.thread ..
  tag := g.uniform_tag (g.pays w) g.link
  ink := g.uniform (g.pays w) g.link .ink
  light := g.uniform (g.pays w) g.link .light
  flag := g.uniform (g.pays w) g.link .flag
  mark i := g.uniform (g.pays w) g.link (.mark i)
  haze i := g.uniform (g.pays w) g.link (.haze i)
  canvas := g.uniform (g.pays w) g.link .canvas
  hinge := g.uniform (g.pays w) g.link .hinge
  plus := g.uniform (g.pays w) g.link .plus
  minus := g.uniform (g.pays w) g.link .minus
  shine := g.uniform_shine (g.pays w) g.link

omit g w [Request] [Design] [Forecast] [Block] [Spindle]
  [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] in
lemma signs {e i : Bool} {x y : K} (h : IntK (Wing.sign e * Wing.sign i * x - y)) :
    IntK (Wing.sign e * x - Wing.sign i * y) := by
  cases i
  · simpa only [Wing.sign, one_mul, mul_one] using h
  · have eq : Wing.sign e * x - Wing.sign true * y =
        -(Wing.sign e * Wing.sign true * x - y) := by
      rw [show (Wing.sign true : K) = -1 by rfl]
      karith
    rw [eq]
    exact h.neg

lemma duo (v) : Half.Duo G (fun e => F e v) where
  disjoint h := by cases h
  agree {e i z y} x h k := by
    have hz := g.checked (.inl (.inr h))
    have hy : Exposure a i v y := g.checked (k.imp_left Or.inr)
    obtain ⟨c,_,r⟩ := hz.guard
    have cz : spindleGuard a 46 (level B z.1) c := Tape.Guard.mono r g.good (by karith)
    let m : K := Wing.sign e * Wing.sign i
    obtain ⟨b,u,d⟩ := g.cross hz hy x
    have cy : spindleGuard a 46 (level B y.1) c := by
      unfold level
      rw [←b]
      exact cz
    refine signs ?_
    change IntK (m * (spindleBare a e v).shot.theta z.1 - (spindleBare a i v).shot.theta y.1)
    rw [w.theta _ _ cz, w.theta _ _ cy, ←mul_div_assoc, ←sub_div]
    let f := (wheel a.b).grid a.color c
    have eq : m * f z.1 - f y.1 = f (m • z.1 - y.1) := by
      simp only [f,Wheel.grid, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      karith
    rw [eq]
    exact (g.cut.periods r.1 r.2.1).tile _ d (by
      change Turn (Wing.sign e * Wing.sign i * z.1 1 - y.1 1)
      rw [u, sub_self, Turn, zero_div]
      exact IntK.zero)

/-! ## Results for the installed recipe -/

omit w

attribute [local instance] makeShow
variable [Fabric] [PiecerAll] [Fit]

lemma piece : Piecer.piece a.role = Show.piece := by
  rw [g.role, Fit.eq]

lemma half : a.half = F := by
  funext e v
  rw [Take.half, g.piece]
  change (Tailor.shadow a.b.print a.crop a.color).stamp (spindleBare a e v) = _
  rw [g.shadow]
  rfl

lemma bands : a.band = fun _ => (D).band := by
  funext v
  rw [Take.band, g.piece]
  change (Tailor.shadow a.b.print a.crop a.color).band = _
  rw [g.shadow]

lemma gear : a.gear t = G := by
  have port : (F false 0).port = _ := g.cut.port false 0
  rw [Take.gear, g.half, port, g.role]
  rfl

variable [ArcTheory] [ElemTheory]

theorem illume : Illuminated a (D).dye where
  bare e v := by rw [g.half, g.bare]
  gear _ := g.gear
  gain := rfl
  dyed e v := by
    rw [g.half]
    constructor <;> intros <;> rfl
  oiled := {
    range := g.dye_range
    sturdy := fun h l _ _ i => g.sturdy h l i }
  ink e v := by
    rw [g.half]
    intro z h
    have x := g.expose h
    exact ⟨x.envelope.good,x.guard⟩
  radial _ _ _ _ := by rw [g.half]; exact g.wash_le
  within _ _ _ := by rw [g.half]; exact fun h => g.mark h
  seen := {
    lights := by rw [g.half]; exact fun _ _ => g.lights
    germ := by rw [g.half]; exact fun h => g.germ h }
  band _ _ := by rw [g.bands]; rfl

include w in
theorem solo : a.Solo t where
  fit := by
    rw [Take.costume, g.half, g.bands, g.gear]
    refine ⟨rfl,g.broad w, g.duo w, ?_, ?_, ?_⟩
    · intro e v
      change (spindleBare a e v).guide.g = _
      rw [g.cut.guide]
      rfl
    · exact ⟨fun z => (rawPattern a).band z.2, fun _ _ _ r => g.link.band trivial r.snd⟩
    · intro v e z h
      exact g.band h (show _ ≤ ask G by karith [w.width,g.d0])
  sharp h := (h g.role).elim
  tau e v := by rw [g.half]; exact g.cut.tau e v
  half h e := by
    rw [g.half, g.piece]
    exact g.link.render (g.render.bare h e)
  band _ := by rw [g.bands, g.piece]; exact g.link.band

end SceneAt
end

open Ultra ZoomCalc Stage Silo DSL T.Glide
attribute [local instance] makeShow

variable [Request] [Design] [Forecast] [Block]

/-! ## Core geometry and prices -/

omit [Forecast] in
lemma order {i j : ℚ} (vi : Slot.Valid i) (vj : Slot.Valid j)
    (l : i < j) : s i ≤ s j :=
  (Slot.lt_step _).le.trans (s_step vi vj l)

section
variable [Zoom] [Desk] [Calendar]

/-- Some inputs at a stage. -/
structure Vault (h : Hall K) (y : Slip) : Prop where
  funds : Capital y
  anchor : h.d = Calendar.scale
  small : h.d ≤ 1e-100
  quiet : h.d ^ s 603 * 1000 ≤ h.ann.a * h.ann.quiet
  regular : h.ann.Regular (Calendar.dw * s 602)

namespace Vault
variable {h : Hall K} {y : Slip} (w : Vault h y)
include w

local notation "fee" => y.dialPrices.Δ

lemma fee_big : Calendar.dw * s 650 < fee := by
  have big : (1 : ℝ) ≤ c 60 :=
    Nat.one_le_cast.mpr (c_pos (by decide))
  have cost := mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg (α := ℝ) (s 650))
  have up := mul_le_mul_of_nonneg_left big
    (show 0 ≤ y.year.η by karith [w.funds.η,cost])
  karith [cost,w.funds.η,w.funds.Δ,up]

lemma fee_pos : 0 < fee :=
  (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)).trans_lt w.fee_big

lemma pitch (a) : fee < y.year.pen a 20000 := by
  karith [w.funds.pitch a,w.funds.charge,w.funds.cap,w.fee_pos]

lemma fee_gt {n : ℕ} (hn : n ≤ s 650) : n * Calendar.dw < fee := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) Calendar.dw_nonneg).trans_lt w.fee_big

lemma wide : h.ann.Regular fee := by
  refine w.regular.mono ?_
  rw [mul_comm]
  exact (w.fee_gt (order (by decide) (by decide) (by decide))).le

lemma d_price : ExactPrice Calendar.dw h.d :=
  w.anchor.symm ▸ Calendar.stamp_scale.exactPrice

lemma toll_price : Price (-fee) (toll h) :=
  (w.d_price.pow _).low.inv.mono
    (neg_le_neg (w.fee_gt (order (by decide) (by decide) (by decide))).le)

lemma pos : 0 < h.d := w.anchor.symm ▸ Calendar.stamp_scale.pos

lemma one : h.d ≤ 1 := by karith [w.small]

lemma error : h.d ^ s 626 ≤ 1/2 := by
  have e := pow_le_pow_of_le_one w.pos.le w.one (show 1 ≤ s 626 from s_pos (by decide))
  karith [e,w.small]

lemma gap_one : gap h ≤ 1 := pow_le_one₀ w.pos.le w.one

lemma gap_quiet : 1000 * gap h ≤ h.ann.a * h.ann.quiet := by
  have e : gap h ≤ h.d ^ s 603 :=
    pow_le_pow_of_le_one w.pos.le w.one (order (by decide) (by decide) (by decide))
  karith [e,w.quiet]

lemma room : 2 * tip h ≤ h.ann.a * h.ann.quiet := by
  have e : tip h ≤ gap h :=
    pow_le_pow_of_le_one w.pos.le w.one (order (by decide) (by decide) (by decide))
  karith [e,w.gap_quiet,(show 0 < tip h from pow_pos w.pos _)]

lemma buffer : 10^20 * y.dial.Δ < gap h := by
  have k : Price 0 (10^20 : K) := by simpa using (Price.ofNat (A := K) 10).pow 20
  have upper : Price fee (10^20 * y.dial.Δ) := by
    have d : Price fee y.dial.Δ := (ExactPrice.mon _).price
    simpa using k.mul d
  have gap_cost := w.fee_gt (n := s 611) (order (by decide) (by decide) (by decide))
  exact lt_of_le_of_lt (le_abs_self _)
    (lt_of_lt_of_eq ((upper.high gap_cost).abs_lt (w.d_price.pow _).low)
      (abs_of_pos (pow_pos w.pos _)))

theorem bounds : Bounds h y.dial where
  a := mon_pos _
  delta := mon_pos _
  diam := mul_pos (div_pos (Nat.cast_pos.mpr (c_pos (by decide))) two_pos) (mon_pos _)
  tiny := by karith [w.buffer,w.gap_one]
  tip_range := ⟨pow_pos w.pos _,pow_le_one₀ w.pos.le w.one⟩
  gap_big := by karith [w.buffer,(show 0 < y.dial.Δ from mon_pos _)]
  door := by
    karith [w.gap_quiet,w.regular.quiet_lt_door * w.regular.a.pos,
      (show 0 < gap h from pow_pos w.pos _)]
  offR := w.regular.offR
  offL := w.regular.offL
  scale := ⟨w.regular.a.pos,w.regular.a_le⟩

end Vault
end

/-! ## Stage inputs -/

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Spindle]
variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [T.Bridge.Outlook] [Geod.RoundTheory] [Margin] [Province.Trust]
variable [Chest] [Cash] [Shuttle] [Satin] [ArcTheory]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {i : ℤ} {w : ℝ} {a : Take}

/-- Put together the stage guarantees at a loaded take. -/
lemma ready (hp : p.OK) (ev : Event p i a.b w)
    (role : a.role = .fly) (color : a.color ∈ colors) :
    SceneAt a Calendar.dw ∧
    ∀ t, Roomy t i a.b.slip w a.crop Role.fly.rank → Play a Calendar.dw t := by
  have ok : Stagebill.OK ⟨i,a.b,w⟩ p := ev
  have r := Chest.reserves hp
  have spun := Shuttle.pencils hp ok (a := a) ⟨rfl,role,color⟩
  have sh := spun.cut.shelves
  have bank := Cash.audit hp ok
  have fin := r.depths ok
  have flight : Station a.b.hall Calendar.dw FlightTheory.threshold :=
    ev.hall.symm ▸ r.flight
  have cam : Station a.b.hall Calendar.dw Cinema.threshold :=
    ev.hall.symm ▸ r.camera
  have v : Vault a.b.hall a.b.slip := by
    obtain ⟨_,_,_,_,_,_,b,e⟩ := flight.data
    exact ⟨bank.capital, ev.hall.symm ▸ hp.depot.d_eq,
      ev.hall.symm ▸ hp.depot.d_small, ev.hall.symm ▸ hp.depot.quiet, e.regular.mono b⟩
  have cut := (fin.cutoff a.crop).2.2
  constructor
  · have slats : Slatted a.b.hall a.b.slip.dial a.crop (pattern a).tape :=
      ⟨v.bounds, sh.good _, sh.width _, sh.step _, sh.low _, sh.high _⟩
    have card : (shadowCard a.b.print).hall = a.b.hall := by
      rw [ev.card, ev.hall]
    exact {
      toBounds := v.bounds
      speed := spun.cut.range
      good := slats.good
      width := slats.width
      step_eq := slats.step
      d0 := v.fee_pos.le
      fee := ExactPrice.mon _
      gain := spun.cut.speed
      p0 := cut.1
      low := slats.lower.symm ▸ cut.2.low
      slats := slats
      cut := spun.cut
      render := spun.render
      link := link spun.render ev.edition.link bank.dial v.bounds.delta.ne' v.bounds.diam.ne'
      shadow := shadow_eq a card bank.dial
      role := role
      studio := Cinema.plays cam
      reel x := ⟨_, (r.film ok).reel x (le_max_left _ _) (le_max_right _ _)⟩
      regular := v.wide
      room := v.room
      error := v.error
      time x := v.toll_price.of_abs_le
        (((Satin.polish flight _).shiftT x).trans (le_abs_self _))
    }
  · intro t roomy
    refine ⟨spun.spins roomy, v.pitch _, ?_,
      fun e u _ _ h => Gang.Tuning.theta spun.cut e u h,
      fun e u _ _ _ h hx => (Gang.Tuning.dub spun.cut e u (Gang.set_stage hp ev) h hx _ · · · t)⟩
    change _ ≤ t.charge / 10^58
    have e := fin.bound roomy
    dsimp only at cut e
    karith [e,cut.1,v.fee_pos,ev.nonneg,Calendar.dw_nonneg * (Nat.cast_nonneg (α := ℝ) (s 650))]

variable [Fabric] [Fit]

lemma loaded (hp : p.OK) (ev : Event p i a.b w) (role : a.role = .fly) (h : a.plays) :
    SceneAt a Calendar.dw ∧
    ∀ t, Roomy t i a.b.slip w a.crop Role.fly.rank → Play a Calendar.dw t := by
  rw [Take.plays, role, Fit.eq, Show.colors] at h
  exact ready hp ev role h

lemma valid (hp : p.OK) (ha : a.Valid p) (role : a.role = .fly) :
    SceneAt a Calendar.dw := by
  obtain ⟨_,_,e⟩ := ha.event
  exact (loaded hp e role ha.plays).1

end

/-! ## The finished aperture system -/

variable [Fabric] [Fit] [ElemTheory]

theorem makeLining : Lining where
  scene hp := by
    refine ⟨fun a => (pattern a).dye, fun ha h => (valid hp ha h).illume, ?_, ?_⟩
    · intro a b ha hb role h x c r s
      have A := valid hp ha role
      have B := valid hp hb (h.role.symm.trans role)
      exact same h A.cut.shelves B.cut.shelves r s
        (Gang.Sync.gain A.cut B.cut h (Strip.Tape.Guard.mono r A.good (by karith))
          (Strip.Tape.Guard.mono s B.good (by karith)))
    · intro u e k
      let a : Take := ⟨.fly, color .right false, k, false, u.b⟩
      have A := (ready (a := a) hp e rfl (color_mem ..)).1
      exact timing A.slats A.render.tapes
  runs := by
    intro _ _ _ _ p hp u e a role t h
    obtain ⟨A,f⟩ := loaded hp (i := u.i) (w := u.w) (by rw [h.eq]; exact e) role h.plays
    exact A.solo (f t (by rw [←role]; exact h.roomy))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Tailor.makeLining

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Tailor

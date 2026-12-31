module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ChargeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Two-point motions

Continuing `Charge.API` for the gliding annulus argument.
Here we develop the tests themselves, including how to
translate them for kernel moves. A **pose** is a motion with
an anchor pair. There's

* an affine drift, straightening the endpoints of the chord;
* residual motion with capacity depending on hand and position;
* slow *relative* change of the gap between hands (regularized
  near zero).

There are two pricing regimes. For broad motions the capacity for
the dummy point accounts for the depth there; it is broad enough for
phase cancellation. Otherwise we allow a special capacity tracking
also composition via kernels.

`align` gives an affine reparametrization for an integration variable.
This deals in particular with transportation of stationary regions,
and it preserves width even after kernels that are very narrow right
at the depth boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Flight.Fleet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical ChirpPair ZoomCalc

variable [Zoom]

variable {σ β X R : Type} {F : Fleet β X} {q : ChirpPair.Request σ β X}

/-- `w` real, `v` dummy. -/
inductive Hand | w | v
deriving DecidableEq

namespace Hand

def other : Hand → Hand
  | w => v
  | v => w

omit [Zoom] in
@[simp] lemma flip (h : Hand) : h.other.other = h := by cases h <;> rfl

def get : Hand → K × K → K
  | w => Prod.fst
  | v => Prod.snd

def set : Hand → K × K → K → K × K
  | w => fun p y => (y, p.2)
  | v => fun p y => (p.1, y)

def gap (h : Hand) (p : K × K) := h.get p - h.other.get p

variable (h : Hand) (p : K × K) (y z : K)

@[simp] lemma get_set : h.get (h.set p y) = y := by cases h <;> rfl

@[simp] lemma other_set : h.other.get (h.set p y) = h.other.get p := by cases h <;> rfl

@[simp] lemma set_get : h.set p (h.get p) = p := by cases h <;> rfl

@[simp] lemma set_set : h.set (h.set p y) z = h.set p z := by cases h <;> rfl

lemma gap_other : h.other.gap p = -h.gap p := by simp [gap]

end Hand

/-- Anchor point and regularized separation price. -/
structure Seat where
  p : K × K
  d : ℝ

section Separations
open scoped Ultra.Auction

/-- Price d, clipped above at b. -/
def At (F : Fleet β X) (d : ℝ) (x : K) : Prop :=
  d ≤ F.b ∧ Price d x ∧ (d < F.b → Low d x)

attribute [local price_def] At

def Sep (F : Fleet β X) (d : ℝ) (p : K × K) : Prop := F.At d (p.1 - p.2)

variable {d e g : ℝ} {p p' : K × K} {x y : K}

lemma At.neg (h : F.At d x) : F.At d (-x) := by zprice [h]

lemma At.change (h : F.At d x) (h' : High d (y - x)) : F.At d y := by zprice [h, h']

lemma At.unique (h : F.At d x) (h' : F.At e x) : d = e := by zprice [h, h']

lemma Sep.le (h : F.Sep d p) : d ≤ F.b := h.1

lemma sep_iff (H : Hand) : F.Sep d p ↔ F.At d (H.gap p) := by
  cases H
  · rfl
  · change F.At d (p.1 - p.2) ↔ F.At d (p.2 - p.1)
    constructor <;> intro h <;> simpa only [neg_sub] using h.neg

lemma Sep.gap (h : F.Sep d p) (H : Hand) : F.At d (H.gap p) := (sep_iff H).mp h

lemma Sep.unique (h : F.Sep d p) (h' : F.Sep e p) : d = e := At.unique h h'

lemma At.triangle (h : F.At d x) (h' : F.At e y) (diff : ExactPrice g (y - x)) :
    min g e ≤ d ∧ (g < e → d = g) := by zprice [h, h', diff]

lemma Sep.triangle (h : F.Sep d p) (h' : F.Sep e p') (H : Hand)
    (same : H.other.get p' = H.other.get p)
    (diff : ExactPrice g (H.get p' - H.get p)) :
    min g e ≤ d ∧ (g < e → d = g) := by
  apply (h.gap H).triangle (h'.gap H)
  simpa [Hand.gap, same] using diff

lemma Sep.change (h : F.Sep d p) (H : Hand)
    (hd : High d (H.gap p' - H.gap p)) : F.Sep d p' :=
  (sep_iff H).mpr ((h.gap H).change hd)

lemma at_exists (F : Fleet β X) (x : K) : ∃ d, F.At d x := by
  by_cases hx : x = 0
  · exact ⟨F.b, by zprice [hx]⟩
  obtain ⟨d, hd⟩ := exists_exact hx
  exact ⟨min d F.b, by zprice [hd]⟩

lemma sep_exists (F : Fleet β X) (p : K × K) : ∃ d, F.Sep d p := at_exists ..

end Separations

lemma Hand.get_arc (h : Hand) {p : K → K × K} (hp : Arc p) : Arc (fun t => h.get (p t)) := by
  cases h
  · exact hp.fst
  · exact hp.snd

lemma Hand.set_arc (h : Hand) {p : K → K × K} (hp : Arc p) {y : K → K} (hy : Arc y) :
    Arc (fun t => h.set (p t) (y t)) := by
  cases h
  · exact hy.pair hp.snd
  · exact hp.fst.pair hy

variable [AddCommGroup X] [Prices X] [Arcs X]

/-- Fixed snapshot and test, with parameter bounds packaged. -/
structure Trip (F : Fleet β X) where
  i : β
  r : Route X
  test : r ∈ F.tests i
  τ : K → K
  x : K → X
  launch : r.Launch τ x
  slack : 0 ≤ F.slack
  near : 0 < F.b
  track : r ∈ F.routes i → F.Track r
  fee : 0 ≤ r.T

section
variable [Reps X R]

lemma Armed.slack_nonneg (h : F.Armed q) : 0 ≤ F.slack := h.edge.trans h.slack

def Armed.trip (h : F.Armed q) {i r τ x} (hr : r ∈ F.tests i) (l : r.Launch τ x) :
    Trip F where
  i := i
  r := r
  test := hr
  τ := τ
  x := x
  launch := l
  slack := h.slack_nonneg
  near := h.near
  track := h.track
  fee := by
    rcases hr with hm | ⟨x0,rfl⟩
    · exact (h.track hm).fee
    · apply sub_nonneg.mpr
      refine le_trans ?_ h.mist
      unfold Fleet.chirp
      price [h.near]

end

namespace Trip

variable (j : Trip F)

lemma bounds : 0 ≤ F.slack ∧ 0 < F.b ∧ 0 ≤ j.r.T := ⟨j.slack, j.near, j.fee⟩

lemma depth (y : K) : 0 ≤ j.r.depth y ∧ j.r.depth y ≤ 2 * j.r.T := by
  rcases j.test with h | ⟨_, e⟩
  · exact (j.track h).depth y
  have : j.r.depth y = 0 := by rw [← e]; rfl
  price [this, j.fee]

lemma lip {y z : K} (h : j.r.depth y < j.r.depth z) : Low (j.r.depth y) (y - z) := by
  rcases j.test with hr | ⟨_, e⟩
  · exact (j.track hr).lip h
  rw [← e] at h
  exact absurd h (lt_irrefl (0 : ℝ))

/-- Cheap consequence of depth lip. -/
lemma depth_of_gap {d : ℝ} {y z : K} (h : Price d (y - z)) :
    min (j.r.depth y) d ≤ j.r.depth z := by
  by_cases h' : j.r.depth z < j.r.depth y
  · zprice [j.lip h', h]
  · price [h']

/-- Movement of the coordinate system on bounded slopes. -/
def drift (t y : K) : K :=
  if Price 0 y then j.r.land (j.τ t) y - y else 0

lemma drift_land {y} (h : y ∈ j.r.zone) (t : K) :
    j.drift t y = j.r.land (j.τ t) y - y := by
  rcases j.test with hr | ⟨_, e⟩
  · exact ite_eq_left ((j.track hr).zone h)
  unfold drift
  simp [← e, Route.land, glacial]

lemma alpha_off [ArcTheory] : Arc (fun t => j.r.alpha (j.τ t)) ∧
    Arc (fun t => j.r.off (j.τ t)) := by
  rcases j.test with h | ⟨_, e⟩
  · exact ⟨(j.track h).alpha.comp j.launch.arcTime j.launch.time,
      (j.track h).off.comp j.launch.arcTime j.launch.time⟩
  rw [← e]
  exact ⟨.const _, .const _⟩

lemma drift_arc [ArcTheory] (y : K) : Arc (fun t => j.drift t y) := by
  unfold drift; split
  · exact ((j.alpha_off.1.mul (.const _)).add j.alpha_off.2).sub (.const _)
  · exact .const _

lemma slope_shift {t} (ht : t ∈ delta) :
    High (F.slack + j.r.T) (j.r.alpha (j.τ t) - 1) ∧
      High (F.slack + j.r.T) (j.r.off (j.τ t)) := by
  rcases j.test with h | ⟨_, e⟩
  · exact ⟨(j.track h).slope _ (j.launch.time ht), (j.track h).shift _ (j.launch.time ht)⟩
  rw [← e, glacial]; simp [High.zero]

lemma alpha_price {t} (ht : t ∈ delta) :
    ExactPrice 0 (j.r.alpha (j.τ t)) := by zprice [j.bounds, (j.slope_shift ht).1]

lemma drift_high {t} (ht : t ∈ delta) (y) :
    High (F.slack + j.r.T) (j.drift t y) := by
  unfold drift
  split
  · rename_i h
    unfold Route.land
    rw [add_sub_right_comm, ← sub_one_mul]
    zprice [h, j.slope_shift ht]
  · exact .zero

lemma drift_sec {t} (ht : t ∈ delta) {y z} {d : ℝ} (h : Price d (y - z)) :
    High (F.slack + j.r.T + d) (j.drift t y - j.drift t z) := by
  rcases le_total d 0 with hd | hd
  · zprice [hd, j.drift_high ht y, j.drift_high ht z]
  have both : Price 0 z ↔ Price 0 y := by zprice [hd, h]
  unfold drift
  simp only [both]
  split
  · unfold Route.land
    rw [sub_sub_sub_comm, add_sub_add_right_eq_sub, ← mul_sub, ← sub_one_mul]
    zprice [(j.slope_shift ht).1, h]
  · rw [sub_self]; exact .zero

/-- Residual at time t, anchor y, actual slope u. -/
def res (t y u : K) := (u - y) - j.drift t y

lemma res_arc [ArcTheory] (y : K) {u : K → K} (h : Arc u) : Arc (fun t => j.res t y (u t)) :=
  (h.sub (.const y)).sub (j.drift_arc y)

section
variable {d : ℝ} {t y z u v : K}

/-- Difference of motions split into drift and residual. -/
lemma res_gap : (u - v) - (y - z) =
    (j.drift t y - j.drift t z) + (j.res t y u - j.res t z v) := by
  simp only [res]
  rw [sub_sub_sub_comm (u-y), add_sub_cancel, sub_sub_sub_comm]

lemma back_gap (ht : t ∈ delta) (h : Price d (u - v))
    (hr : Price d (j.res t y u - j.res t z v)) :
    Price d (y - z) := by
  by_cases he : y - z = 0
  · zprice [he]
  obtain ⟨e, he⟩ := exists_exact he
  zprice [hr, h, he, j.drift_sec ht he.1, j.bounds,
    j.res_gap (u := u) (v := v) (t := t) (y := y) (z := z)]

end

/-! ## Capacity fees -/

def grass : Prop := 2 * j.r.T ≤ F.b

/-- Price to charge, **not** including slack. -/
def bill (P : Seat) : Hand → ℝ
  | .w => j.r.toll P.p.1
  | .v => if j.grass then j.r.toll P.p.2
          else j.r.T + min (j.r.depth P.p.1) (max P.d 0) / 2

lemma w_bill (P) : j.bill P .w = j.r.T + j.r.depth P.p.1 / 2 := rfl

lemma v_grass (hg : j.grass) (P) : j.bill P .v = j.r.T + j.r.depth P.p.2 / 2 :=
  ite_eq_left hg

lemma v_air (hg : ¬ j.grass) (P) :
    j.bill P .v = j.r.T + min (j.r.depth P.p.1) (max P.d 0) / 2 :=
  ite_eq_right hg

lemma caps (P h) : j.r.T ≤ j.bill P h ∧ j.bill P h ≤ 2 * j.r.T := by
  cases h
  · price [j.w_bill P, j.depth P.p.1]
  · by_cases hg : j.grass
    · price [j.v_grass hg P, j.depth P.p.2]
    · price [j.v_air hg P, j.depth P.p.1]

lemma air_caps (hg : ¬ j.grass) (P) :
    j.bill P .v ≤ j.bill P .w ∧ j.bill P .v ≤ j.r.T + max P.d 0 := by
  price [j.w_bill P, j.v_air hg P]

/-! ## Motion test -/

structure Pose (P : Seat) (p : K → K × K) : Prop where
  zone : P.p.1 ∈ j.r.zone
  sep : F.Sep P.d P.p
  arc : Arc p
  width (h : Hand) : ∀ t ∈ delta, High (F.slack + j.bill P h)
    (j.res t (h.get P.p) (h.get (p t)))
  gap (h : Hand) : ∀ t ∈ delta,
    High (F.slack + P.d) (h.gap (p t) - h.gap P.p)

namespace Pose

variable {j} {P : Seat} {p : K → K × K}

lemma sep_at (hp : j.Pose P p) {t} (ht : t ∈ delta) : F.Sep P.d (p t) :=
  hp.sep.change .w ((hp.gap _ _ ht).mono (by price [j.slack]))

lemma absolute (hp : j.Pose P p) (h : Hand) {t} (ht : t ∈ delta) :
    High (F.slack + j.r.T) (h.get (p t) - h.get P.p) := by
  have hi := hp.width h t ht
  unfold res at hi
  zprice [hi, j.drift_high ht (h.get P.p), (j.caps P h).1]

lemma w_price (hp : j.Pose P p) (r : j.r ∈ F.routes j.i) {t} (ht : t ∈ delta) :
    Price 0 (p t).1 := by
  have hi : High (F.slack + j.r.T) ((p t).1 - P.p.1) := hp.absolute .w ht
  zprice [hi, j.bounds, (j.track r).zone hp.zone]

lemma ride (hp : j.Pose P p) : F.Ride j.r j.τ j.x P.p.1 (fun t => (p t).1) where
  launch := j.launch
  zone := hp.zone
  arc := hp.arc.fst
  width t ht := by
    simpa only [res, Hand.get, j.drift_land hp.zone, sub_sub_sub_cancel_right]
      using! hp.width .w t ht

lemma dummy (hp : j.Pose P p) : F.dummy j.r j.τ P.p.2 (fun t => (p t).2) := by
  unfold Fleet.dummy
  split
  · rename_i hg
    intro t ht
    have := hp.width .v t ht
    rw [j.v_grass hg] at this
    change High (F.slack + j.r.toll P.p.2) (j.res t P.p.2 (p t).2) at this
    by_cases h : Price 0 P.p.2 <;>
      simpa [res, drift, h] using this
  · exact fun _ ht => hp.absolute .v ht

lemma gap_fine (hp : j.Pose P p) (hg : ¬ j.grass) {t} (ht : t ∈ delta) :
    High (F.slack + j.bill P .v) (((p t).1 - (p t).2) - (P.p.1 - P.p.2)) := by
  rw [j.res_gap (t := t)]
  apply High.add
  · rcases le_total 0 P.d with hd | hd
    · exact (j.drift_sec ht hp.sep.2.1).mono (by price [hd, j.air_caps hg P])
    · zprice [j.drift_high ht P.p.1, j.drift_high ht P.p.2, hd, j.air_caps hg P]
  · exact ((hp.width .w t ht).mono (add_le_add le_rfl (j.air_caps hg P).1)).sub (hp.width .v t ht)

end Pose
end Trip

/-! ## Aligning a move

Moving one hand, integrate over the new slope (child). The edge
gap price `g` and child separation price `d` are fixed (dyadic
piece). We now give the elementary geometry for translating the
integral while testing a pose. We also set up a price for vertical
perturbations of the child hand (used later for cancellation).
-/

/-- Move plan. -/
structure Hop where
  h : Hand
  g : ℝ
  d : ℝ

def Hop.keep (e : Hop) : Prop := e.d ≤ e.g

namespace Trip
variable (j : Trip F)

/-- Predicted depth of the new real point, when moving the real hand. -/
def cut (P : Seat) (e : Hop) : ℝ :=
  min (j.r.depth P.p.1) (max e.g 0)

/-- Predicted bill of new point (upper bound, often equality). -/
def quote (P : Seat) (e : Hop) : ℝ :=
  match e.h with
  | .w => j.r.T + j.cut P e / 2
  | .v =>
    if j.grass then 2 * j.r.T
    else j.r.T + min (j.r.depth P.p.1) (max e.d 0) / 2

lemma quote_bounds (P e) : j.r.T ≤ j.quote P e ∧ j.quote P e ≤ 2 * j.r.T := by
  unfold quote cut; split
  · price [j.depth P.p.1]
  · split
    · price [j.fee]
    · price [j.depth P.p.1]

/-- Aligned parent P and child Q. -/
structure Link (e : Hop) (P : Seat) (p : K → K × K) (Q : Seat)
    (y : K → K) : Prop where
  parent : j.Pose P p
  child : j.Pose Q (fun t => e.h.set (p t) (y t))
  d : Q.d = e.d
  side : e.h.other.get Q.p = e.h.other.get P.p
  cut : e.h = .w → j.r.depth Q.p.1 = j.cut P e
  gap : ExactPrice e.g (e.h.get Q.p - e.h.get P.p)
  motion : ∀ t ∈ delta, High (F.slack + e.g)
    ((y t - e.h.get (p t)) - (e.h.get Q.p - e.h.get P.p))

namespace Link
variable {j} {e : Hop} {P Q : Seat} {p : K → K × K} {y : K → K}

lemma triangle (h : j.Link e P p Q y) :
    min e.g e.d ≤ P.d ∧ (e.g < e.d → P.d = e.g) := by
  rw [← h.d]
  exact h.parent.sep.triangle h.child.sep e.h h.side h.gap

lemma arc (h : j.Link e P p Q y) : Arc y := by
  simpa using e.h.get_arc h.child.arc

lemma abs (h : j.Link e P p Q y) {t} (ht : t ∈ delta) :
    High (F.slack + j.r.T) (y t - e.h.get Q.p) := by
  simpa using h.child.absolute e.h ht

lemma gap_at (h : j.Link e P p Q y) {t} (ht : t ∈ delta) :
    ExactPrice e.g (y t - e.h.get (p t)) := by
  zprice [h.motion t ht, j.slack, h.gap]

lemma w_bill (h : j.Link e P p Q y) (hw : e.h = .w) :
    j.bill Q .w = j.quote P e ∧ j.quote P e ≤ j.bill P .w := by
  rw [j.w_bill, h.cut hw, j.w_bill, Trip.quote, hw]
  refine ⟨rfl, ?_⟩
  simp only [Trip.cut]
  price []

lemma v_anchor (h : j.Link e P p Q y) (hv : e.h = .v) : Q.p.1 = P.p.1 := by
  have := h.side
  rw [hv] at this
  exact this

lemma air_bill (h : j.Link e P p Q y) (hg : ¬ j.grass) :
    j.bill Q e.h = j.quote P e := by
  cases hm : e.h
  · exact (h.w_bill hm).1
  · simp [j.v_air hg, h.d, h.v_anchor hm, Trip.quote, hm, hg]

lemma paid (h : j.Link e P p Q y) : j.bill Q e.h ≤ j.quote P e := by
  by_cases hg : ¬ j.grass
  · exact (h.air_bill hg).le
  cases hm : e.h
  · exact (h.w_bill hm).1.le
  · simpa [Trip.quote, hm, not_not.mp hg] using (j.caps Q .v).2

/-- Near-diagonal motions don't lose dummy width in air. -/
lemma near (h : j.Link e P p Q y) (hg : ¬ j.grass) (hk : e.keep) :
    j.bill Q .v ≤ j.bill P .v := by
  rw [j.v_air hg, j.v_air hg, h.d]
  unfold Hop.keep at hk
  cases hm : e.h
  · rw [h.cut hm, Trip.cut]; price [hk, h.triangle]
  · rw [h.v_anchor hm]; price [hk, h.triangle]

lemma far (h : j.Link e P p Q y) (hg : ¬ j.grass) (hk : ¬ e.keep) :
    j.bill Q .v = j.quote P e := by
  cases hm : e.h
  · unfold Hop.keep at hk
    rw [← (h.w_bill hm).1, j.v_air hg, j.w_bill, h.cut hm, h.d]
    unfold Trip.cut
    price [hk]
  · rw [← h.air_bill hg, hm]

/-- If the child is shallow, movement is narrower. -/
lemma w_shallow (h : j.Link e P p Q y) (hw : e.h = .w)
    (hs : j.r.T < j.bill Q .w) :
    0 < e.g ∧ j.bill Q .w ≤ j.r.T + e.g / 2 := by
  rw [j.w_bill, h.cut hw, Trip.cut] at *
  price [hs]

lemma w_fine (h : j.Link e P p Q y) (hw : e.h = .w) {t} (ht : t ∈ delta) :
    High (F.slack + j.bill Q .w)
      ((y t - (p t).1) - (Q.p.1 - P.p.1)) := by
  have hp := h.parent.width .w t ht
  have hq := h.child.width e.h t ht
  rw [Hand.get_set] at hq
  rw [hw] at hq
  rw [j.res_gap (t := t)]
  apply High.add
  · rcases (j.caps Q .w).1.eq_or_lt with h0 | hs
    · rw [← h0]
      exact (j.drift_high ht _).sub (j.drift_high ht _)
    · have hgap := h.gap.1
      rw [hw] at hgap
      exact (j.drift_sec ht hgap).mono (by price [h.w_shallow hw hs])
  · exact hq.sub (hp.mono (by price [h.w_bill hw]))

end Link

/-- If the integrand is active, there are two fixed widths, and
possibly a propagation constraint, at such a contact. -/
structure Touch (e : Hop) (P : Seat) (t : K) (z : K × K) (y : K) : Prop where
  gap : ExactPrice e.g (y - e.h.get z)
  sep : F.Sep e.d (e.h.set z y)
  price : e.h = .w → Price 0 y
  move : e.h = .w → ∀ a,
    High (F.slack + j.quote P e) (y - j.r.land (j.τ t) a) →
      a ∈ j.r.zone ∧ j.r.depth a = j.cut P e

namespace Slide

def flag (e : Hop) : Prop := e.h = .w ∨ 0 ≤ e.d

def guide (e : Hop) : Hand :=
  if e.keep then e.h else e.h.other

def target (e : Hop) : ℝ :=
  if e.keep then e.g else e.d

def follow (P : Seat) (e : Hop) : Prop :=
  j.bill P (guide e) < target e

/-- We always match the drift. If the guide has capacity to move
farther than the target distance we follow also its residual. -/
def tail (P : Seat) (p : K → K × K) (e : Hop) (t : K) : K :=
  if follow j P e then j.res t ((guide e).get P.p) ((guide e).get (p t))
  else 0

def move (P : Seat) (p : K → K × K) (e : Hop) (a t : K) : K :=
  (if flag e then j.r.land (j.τ t) a else a) + tail j P p e t

variable {j} {P : Seat} {p : K → K × K} {e : Hop} {s a : K}

lemma tail_high (hp : j.Pose P p) (hs : s ∈ delta) :
    High (F.slack + j.bill P (guide e)) (tail j P p e s) := by
  unfold tail
  split
  · exact hp.width _ _ hs
  · exact .zero

lemma price_iff (hp : j.Pose P p) (hs : s ∈ delta) :
    Price 0 (move j P p e a s) ↔ Price 0 a := by
  have ht : Price 0 (tail j P p e s) :=
    (tail_high hp hs).price.mono (by price [j.bounds, j.caps P (guide e)])
  have ho : Price 0 (j.r.off (j.τ s)) :=
    (j.slope_shift hs).2.price.mono (by price [j.bounds])
  unfold move Route.land
  split
  · zprice [ht, ho, j.alpha_price hs]
  · zprice [ht]

structure Active (j : Trip F) (P : Seat) (p : K → K × K) (e : Hop)
    (s a : K) (y : K → K) : Prop where
  par : j.Pose P p
  time : s ∈ delta
  eqn : y = move j P p e a
  touched : j.Touch e P s (p s) (y s)

namespace Active
variable {y : K → K} (A : Active j P p e s a y)
include A

lemma price_w (hw : e.h = .w) : Price 0 a :=
  (price_iff (e := e) A.par A.time).mp (A.eqn ▸ A.touched.price hw)

lemma flag_ok (hj : j.r ∈ F.routes j.i) : flag e ↔ Price 0 a := by
  by_cases hw : e.h = .w
  · exact iff_of_true (Or.inl hw) (A.price_w hw)
  have hv : e.h = .v := by cases h : e.h <;> trivial
  rw [flag, or_iff_right hw, ← price_iff (e := e) A.par A.time, ← A.eqn]
  have := A.touched.sep
  rw [hv] at this
  change F.At e.d ((p s).1 - y s) at this
  unfold At at this
  zprice [this, A.par.w_price hj A.time, j.near]

lemma res_eq (t) : j.res t a (y t) = tail j P p e t := by
  rw [A.eqn, res, move, drift]
  rcases j.test with h | ⟨_, he⟩
  · simp only [A.flag_ok h]; split <;> abel
  · simp [← he, Route.land, glacial]

lemma relative {t} (ht : t ∈ delta) :
    High (F.slack + target e) (j.res t a (y t) -
      j.res t ((guide e).get P.p) ((guide e).get (p t))) := by
  rw [A.res_eq, tail]; split
  · rw [sub_self]; exact .zero
  · rename_i h
    have he : target e ≤ j.bill P (guide e) := not_lt.mp h
    exact High.zero.sub ((A.par.width _ _ ht).mono (add_le_add le_rfl he))

lemma guide_motion {t} (ht : t ∈ delta) :
    High (F.slack + target e)
      ((y t - (guide e).get (p t)) - (a - (guide e).get P.p)) := by
  have active : Price (target e) (y s - (guide e).get (p s)) := by
    unfold target guide; split
    · exact A.touched.gap.1
    · simpa [Hand.gap] using (A.touched.sep.gap e.h).2.1
  have d := j.back_gap A.time active
    ((A.relative A.time).price.mono (by price [j.slack]))
  rw [j.res_gap (t := t)]
  exact ((j.drift_sec ht d).mono (by price [j.fee])).add (A.relative ht)

lemma triangle :
    min e.g e.d ≤ P.d ∧ (e.g < e.d → P.d = e.g) :=
  (A.par.sep_at A.time).triangle A.touched.sep e.h (by simp) (by simpa using A.touched.gap)

lemma motion {t} (ht : t ∈ delta) :
    High (F.slack + e.g)
      ((y t - e.h.get (p t)) - (a - e.h.get P.p)) ∧
    High (F.slack + e.d)
      ((y t - e.h.other.get (p t)) - (a - e.h.other.get P.p)) := by
  have := A.guide_motion ht
  have eqn : ((y t - e.h.other.get (p t)) - (a - e.h.other.get P.p)) =
      ((y t - e.h.get (p t)) - (a - e.h.get P.p)) + (e.h.gap (p t) - e.h.gap P.p) := by
    unfold Hand.gap
    abel
  unfold guide target Hop.keep at this
  split at this
  · rename_i hk
    refine ⟨this, ?_⟩
    rw [eqn]
    exact (this.mono (by price [hk])).add ((A.par.gap _ _ ht).mono (by price [A.triangle, hk]))
  · rename_i hk
    refine ⟨?_, this⟩
    rw [eq_sub_of_add_eq eqn.symm]
    exact (this.mono (by price [hk])).sub ((A.par.gap _ _ ht).mono (by price [A.triangle, hk]))

lemma gap : ExactPrice e.g (a - e.h.get P.p) := by
  zprice [A.touched.gap, (A.motion A.time).1, j.slack]

lemma sep : F.Sep e.d (e.h.set P.p a) := by
  apply A.touched.sep.change e.h
  simpa only [Hand.gap, Hand.get_set, Hand.other_set] using
    ((A.motion A.time).2.sub_symm.mono (by price [j.slack]))

lemma cost_w (hw : e.h = .w) :
    j.quote P e ≤ j.bill P (guide e) := by
  simp only [quote, hw, cut]
  unfold guide Hop.keep
  split
  · rw [hw, j.w_bill]
    price []
  · rename_i hk
    rw [hw]; change _ ≤ j.bill P .v
    by_cases hg : j.grass
    · rw [j.v_grass hg]
      price [j.depth_of_gap A.par.sep.2.1, A.triangle, hk, j.depth P.p.2]
    · price [j.v_air hg P, A.triangle, hk]

lemma zone_cut (hw : e.h = .w) :
    a ∈ j.r.zone ∧ j.r.depth a = j.cut P e := by
  apply A.touched.move hw
  have h : High (F.slack + j.quote P e) (j.res s a (y s)) := by
    rw [A.res_eq]
    exact (tail_high A.par A.time).mono (add_le_add le_rfl (A.cost_w hw))
  simpa [res, drift, A.price_w hw] using h

omit A in
lemma grass_bill (hg : j.grass) (h : Hand) (Q) :
    j.bill Q h = j.r.T + j.r.depth (h.get Q.p) / 2 := by
  cases h
  · rfl
  · exact j.v_grass hg Q

lemma guide_gap :
    Price (target e) (a - (guide e).get P.p) := by
  unfold target guide; split
  · exact A.gap.1
  · simpa [Hand.gap] using (A.sep.gap e.h).2.1

lemma cost_follow (hf : follow j P e) :
    j.bill ⟨e.h.set P.p a, e.d⟩ e.h ≤ j.bill P (guide e) := by
  unfold follow at hf
  by_cases hg : j.grass
  · rw [grass_bill hg] at hf
    simp only [grass_bill hg, Hand.get_set]
    price [j.depth_of_gap A.guide_gap, j.depth ((guide e).get P.p), hf]
  cases hm : e.h
  · change j.r.T + j.r.depth a / 2 ≤ _
    rw [(A.zone_cut hm).2]
    simpa only [quote, hm] using A.cost_w hm
  · rw [j.v_air hg]
    change j.r.T + min (j.r.depth P.p.1) (max e.d 0) / 2 ≤ _
    unfold guide Hop.keep; split
    · rename_i hk
      rw [hm, j.v_air hg]
      price [A.triangle, hk]
    · rw [hm]
      change _ ≤ j.bill P .w
      price [j.w_bill P]

lemma cost_side :
    j.bill ⟨e.h.set P.p a, e.d⟩ e.h.other ≤ j.bill P e.h.other := by
  by_cases hg : j.grass
  · simp only [grass_bill hg, Hand.other_set, le_refl]
  cases hw : e.h
  · change j.bill ⟨(a, P.p.2), e.d⟩ .v ≤ j.bill P .v
    simp only [j.v_air hg, (A.zone_cut hw).2, cut]
    price [A.triangle]
  · exact le_rfl

lemma link (arc : Arc y) : j.Link e P p ⟨e.h.set P.p a, e.d⟩ y where
  parent := A.par
  d := rfl
  side := e.h.other_set ..
  cut hw := by simp only [hw]; exact (A.zone_cut hw).2
  gap := by simpa only [Hand.get_set] using A.gap
  motion t ht := by simpa only [Hand.get_set] using (A.motion ht).1
  child := by
    have elim (h : Hand) : h = e.h ∨ h = e.h.other := by cases h <;> cases e.h <;> simp [Hand.other]
    refine ⟨?_, A.sep, e.h.set_arc A.par.arc arc, ?_, ?_⟩
    · cases hw : e.h
      · exact (A.zone_cut hw).1
      · exact A.par.zone
    · intro h t ht
      rcases elim h with rfl | rfl
      · simp only [Hand.get_set, A.res_eq]
        by_cases hf : follow j P e
        · exact (tail_high A.par ht).mono (add_le_add le_rfl (A.cost_follow hf))
        · simp [tail, hf, High.zero]
      · simpa only [Hand.other_set] using
          (A.par.width e.h.other t ht).mono (add_le_add le_rfl A.cost_side)
    · intro h t ht
      rcases elim h with rfl | rfl
      · simpa [Hand.gap] using (A.motion ht).2
      · rw [Hand.gap_other, Hand.gap_other, ← neg_sub']
        apply High.neg
        simpa [Hand.gap] using (A.motion ht).2

end Active
end Slide

open Slide in
/-- Affine reparametrization for testing a hop while in motion. If at
any time the child hand has the required contact (gap price,
child separation price and guard propagation), that trajectory
belongs to a child Pose throughout, with anchor gap relations. -/
theorem Pose.align [ArcTheory] {j : Trip F} {P p} (hp : j.Pose P p) (e : Hop) :
    ∃ m c : K → K, Arc m ∧ Arc c ∧ (∀ s ∈ delta, High 0 (m s - 1)) ∧
      ∀ a,
        let y := fun t => m t * a + c t
        ∀ s ∈ delta, j.Touch e P s (p s) (y s) →
          j.Link e P p ⟨e.h.set P.p a, e.d⟩ y := by
  have arc : Arc (tail j P p e) := by
    unfold tail; split
    · exact j.res_arc _ ((guide e).get_arc hp.arc)
    · exact .const _
  suffices h :
      ∃ m c : K → K, Arc m ∧ Arc c ∧ (∀ s ∈ delta, High 0 (m s - 1)) ∧
        ∀ a s, m s * a + c s = move j P p e a s by
    obtain ⟨m,c,am,ac,m1,eqn⟩ := h
    refine ⟨m,c,am,ac,m1,?_⟩
    intro a y s hs hc
    exact (Active.mk hp hs (funext (eqn a)) hc).link ((am.mul (.const _)).add ac)

  by_cases hf : flag e
  · exact ⟨_, _, j.alpha_off.1, j.alpha_off.2.add arc,
      fun _ hs => (j.slope_shift hs).1.mono (by price [j.bounds]),
      by simp [move, hf, Route.land, add_assoc]⟩
  · exact ⟨_, _, .const 1, arc, by simp [High.zero], by simp [move, hf]⟩

/-! ## Smaller motions -/

def hold {s} (hs : s ∈ delta) : Trip F :=
  { j with
    τ := fun _ => j.τ s
    x := fun _ => j.x s
    launch :=
      { arcTime := .const _
        time := fun _ _ => j.launch.time hs
        arc := .const _
        near := fun _ _ => j.launch.near _ hs } }

/-- Width for testing if oscillation is nonstationary at the price of
the hop, child separation, and predicted capacity. -/
def ticket (P : Seat) (e : Hop) := F.slack + max (max e.g e.d) (j.quote P e)

variable {j} {P : Seat} {p : K → K × K}

theorem Pose.hold (hp : j.Pose P p) {s} (hs : s ∈ delta) :
    (j.hold hs).Pose P (fun _ => p s) where
  zone := hp.zone
  sep := hp.sep
  arc := .const _
  width h _ _ := hp.width h s hs
  gap h _ _ := hp.gap h s hs

theorem Pose.near (hp : j.Pose P p) {p'} (arc : Arc p')
    (h : ∀ k : Hand, ∀ t ∈ delta,
      High (F.slack + max P.d (j.bill P k)) (k.get (p' t) - k.get (p t))) :
    j.Pose P p' where
  zone := hp.zone
  sep := hp.sep
  arc := arc
  width k t ht := by
    have := ((h k t ht).mono (add_le_add le_rfl (le_max_right ..))).add (hp.width k t ht)
    simpa [res, ← add_sub_assoc] using this
  gap k t ht := by
    suffices High (F.slack + P.d) (k.gap (p' t) - k.gap (p t)) from
      by simpa using this.add (hp.gap k t ht)
    rw [Hand.gap, Hand.gap, sub_sub_sub_comm]
    zprice [h k t ht, h k.other t ht]

theorem Link.vertical {e Q y} (h : j.Link e P p Q y)
    {s} (hs : s ∈ delta)
    {v : K → K} (arc : Arc v)
    (close : ∀ t ∈ delta, High (j.ticket P e) (v t - y s)) :
    (j.hold hs).Link e P (fun _ => p s) Q v where
  parent := h.parent.hold hs
  child := by
    apply (h.child.hold hs).near (e.h.set_arc (.const _) arc)
    intro k t ht
    have either : k = e.h ∨ k = e.h.other := by cases k <;> cases e.h <;> simp [Hand.other]
    rcases either with rfl | rfl
    · simp only [Hand.get_set]
      exact (close t ht).mono (by
        change F.slack + max Q.d (j.bill Q e.h) ≤ _
        unfold ticket
        price [h.d, h.paid])
    · rw [Hand.other_set, Hand.other_set, sub_self]
      exact .zero
  d := h.d
  side := h.side
  cut := h.cut
  gap := h.gap
  motion t ht := by
    have := ((close t ht).mono ?_).add (h.motion s hs)
    · simpa [← add_sub_assoc] using this
    · unfold ticket
      price []

def reroute (j : Trip F) {x : K → X} (hx : j.r.Launch j.τ x) : Trip F :=
  { j with x, launch := hx }

theorem Pose.reroute (hp : j.Pose P p) {x : K → X} (hx : j.r.Launch j.τ x) :
    (j.reroute hx).Pose P p where
  zone := hp.zone
  sep := hp.sep
  arc := hp.arc
  width := hp.width
  gap := hp.gap

end Trip

/-! ## The diagonal

One weight-free way of returning from two points to one. -/

theorem Ride.diagonal {j : Trip F} {u w}
    (rw : F.Ride j.r j.τ j.x u w) :
    j.Pose ⟨(u, u), F.b⟩ (fun t => (w t, w t)) where
  zone := rw.zone
  sep := by
    change F.At F.b (u-u)
    rw [sub_self]
    exact ⟨le_rfl, .zero, fun h => False.elim (lt_irrefl _ h)⟩
  arc := rw.arc.pair rw.arc
  width k t ht := by
    have hi : High (F.slack + j.r.toll u) (j.res t u (w t)) := by
      simpa only [Trip.res, j.drift_land rw.zone, sub_sub_sub_cancel_right] using rw.width t ht
    rcases k with _ | _
    · exact hi
    · by_cases hg : j.grass
      · rw [j.v_grass hg]; exact hi
      · exact hi.mono (add_le_add le_rfl (j.air_caps hg _).1)
  gap k t _ := by cases k <;> simp [Hand.gap, Hand.other, Hand.get, High.zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Flight.Fleet

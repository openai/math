module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFHarpStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.FiddleFabric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy.Fusion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLightGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Paired sectors

We finish `ExtraTheory` (ADS janchor: Angular rates of balanced products).

* Extra sheets: after allowing the zero field, we use patches
  (allowed support and a width certificate in one stripped phase).
* For the tiny label (costly leaves cancel), use double beats of one
  family, and record which one. For mixed labels we use duets in the
  common chamber.
* Regular operations preserve such patches and so does the parametrix
  up to safety.
* Opposing extras have narrow moment. So do extras paired with
  opposing safety.
* Solo products land in safety plus extras; this is the only place
  where we need to extract such a description from the underlying
  single-leaf sectors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Fiddle

set_option autoImplicit false

noncomputable section

/-!
# Intervals between costly waves

Symbol and momentum geometry for paired sectors
(ADS janchor: Angular rates of balanced products).

There are two different gaps.

* Between the squares of nested radial momenta. This gives
  nonstationarity whenever opposing fabrics leave an unbalanced
  radial momentum from the outer family.
* From mismatch of the pitches. This puts every mixed phase
  strictly off the characteristic set of the oscillator. It is
  crucial that the equations used here are for **stripped**
  fields in a *common* chamber frame.

We prove radial cancellation and ellipticity for use with
the paired sectors.
-/

section
open scoped KArith

open ZoomCalc Dairy
variable [Zoom]

variable {w N : ℝ} {P : Plane}

/-! ## Signs and phases -/

def Finger (t : K) : Prop := t = 1 ∨ t = -1

def Double (t : K) : Prop := t = 2 ∨ t = -2

theorem Finger.pos : Finger 1 := .inl rfl
theorem Finger.neg_unit : Finger (-1) := .inr rfl

theorem Finger.price {t} (h : Finger t) : Price 0 t :=
  sign_unit h

theorem Finger.sq {t} (h : Finger t) : t ^ 2 = 1 := by
  rcases h with rfl | rfl <;> ring

theorem Finger.neg {t} (h : Finger t) : Finger (-t) := by
  rcases h with rfl | rfl <;> simp [Finger]

theorem Double.price {t} (h : Double t) : Price 0 t := by
  rcases h with rfl | rfl <;> zprice []

theorem Double.sq {t} (h : Double t) : t ^ 2 = 4 := by
  rcases h with rfl | rfl <;> ring

def tone (i : Stamp) : K := i.1.val

theorem tone_opp (i : Stamp) : tone i.opp = - tone i := by
  simp [Stamp.opp, tone]

theorem finger (i : Stamp) : Finger (tone i) := by
  rcases Int.units_eq_one_or i.1 with h|h <;> simp [Finger, tone, h]

def interval (i : Stamp) (r t : K) : K :=
  tone i * (r - t)

theorem opposite (i : Stamp) {r t} (hr : Finger r) (h : t = -r) :
    Double (interval i r t) := by
  rcases hr with rfl|rfl <;> rcases finger i with f|f <;>
    norm_num [h, Double, interval, f]

theorem interval_zero (i : Stamp) (r) :
    interval i r r = 0 := by simp [interval]

theorem Finger.either {r t} (hr : Finger r) (ht : Finger t) :
    t = r ∨ t = -r := by
  rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;> simp

theorem interval_either (i : Stamp) {r t} (hr : Finger r) (ht : Finger t) :
    interval i r t = 0 ∨ Double (interval i r t) :=
  (hr.either ht).imp (by rintro rfl; exact interval_zero ..) (opposite i hr)

/-- One phase. -/
def saw (P : Plane) (w : ℝ) (i : Stamp) (y t : K) : Rhythm :=
  fun v => tone i * i.2.leg P w y t v

/-- Mixed phase. -/
def duet (P : Plane) (w : ℝ) (i j : Stamp) (r t : K) : Rhythm :=
  saw P w i i.2.y r + saw P w j i.2.y t

/-- Sum of beats. -/
def sound (P : Plane) (w : ℝ) (i j : Trio) (r t : K) : Rhythm :=
  fun v => beat w i r v + beat w j t (P.nudge (j.y - i.y) v)

theorem response (P w) (i : Stamp) (y r t) :
    saw P w i y r + saw P w i.opp y t =
      fun v => beat w i.2 (interval i r t) (P.nudge (i.2.y - y) v) := by
  funext v
  simp only [Pi.add_apply, saw, tone_opp, show i.opp.2 = i.2 from rfl,
    Trio.leg, beat, interval]
  ring

theorem response_here (P w) (i : Stamp) (r t) :
    saw P w i i.2.y r + saw P w i.opp i.2.y t =
      beat w i.2 (interval i r t) := by
  simp [response, Plane.nudge]

theorem duet_opp (P w i j r t r' t') :
    duet P w i j r t + duet P w i.opp j.opp r' t' =
      sound P w i.2 j.2 (interval i r r') (interval j t t') := by
  rw [duet, duet, show i.opp.2 = i.2 from rfl,
    add_add_add_comm, response_here, response]
  rfl

theorem beat_zero (w i) : beat w i 0 = 0 :=
  funext fun _ => zero_mul _

theorem sound_inner (P w i j r) :
    sound P w i j r 0 = beat w i r := by
  funext v
  simp [sound, beat_zero]

/-! ## Nested momenta -/

/-- Two families in a chamber, in inner-outer order. -/
structure Pair (P : Plane) (w N : ℝ) (i j : Trio) : Prop extends Stride w N where
  valid : P.Valid w
  first : i.Large N
  second : j.Large N
  nest : Trio.Nest P N i j
  pitch : Price 0 (j.y - i.y)

variable {i j : Trio}

namespace Pair

theorem shell (h : Pair P w N i j) {v : Grid} (hx : i.Allowed w v.1) :
    let gap := j.q ^ 2 * j.energy (P.nudge (j.y - i.y) v).1 - i.q ^ 2 * i.energy v.1
    0 < gap ∧ Low (-2 * N) gap := by
  rw [show (P.nudge _ v).1 = v.1 + (i.y - j.y) * P.ξ v.2 / P.ρ v.2 by
    simp only [Plane.nudge, Plane.d]; ring]
  apply h.nest.separate
  exact hx.imp_right (fun he => he.high h.pos)

variable [LegTheory]

theorem inner (h : Pair P w N i j) : i.Momentum w N :=
  LegTheory.momentum h.first h.pos h.room

theorem outer (h : Pair P w N i j) : j.Momentum w N :=
  LegTheory.momentum h.second h.pos h.room

theorem out_step (h : Pair P w N i j) {v : Grid} (hx : i.Allowed w v.1) :
    let e := j.q ^ 2 * j.energy (P.nudge (j.y - i.y) v).1 - i.mom w v.1 ^ 2
    0 < e ∧ Low (-2 * N) e := by
  dsimp only
  rw [← sub_sub_sub_cancel_right _ _ (i.q ^2 * i.energy v.1)]
  zprice +sign [(h.shell hx).1, (h.shell hx).2, h.inner.gap hx, h.pos]

theorem landing (h : Pair P w N i j) {v : Grid} (hx : i.Allowed w v.1) :
    let y := (P.nudge (j.y - i.y) v).1
    j.Allowed w y ∧ ¬Price w (j.energy y) := by
  dsimp only
  simp only [Trio.Allowed]
  zprice +sign [(h.out_step hx).1, (h.out_step hx).2, h.second.charge,
    sq_nonneg (i.mom w v.1), h.pos]

theorem gap (h : Pair P w N i j) {v : Grid} (hx : i.Allowed w v.1) :
    let e := j.mom w (P.nudge (j.y - i.y) v).1 ^ 2 - i.mom w v.1 ^ 2
    0 < e ∧ Low (-2 * N) e := by
  dsimp only
  rw [← sub_add_sub_cancel _ (j.q ^ 2 * j.energy (P.nudge (j.y - i.y) v).1)]
  zprice +sign [(h.out_step hx).1, (h.out_step hx).2, h.outer.gap (h.landing hx).1, h.pos]

omit [LegTheory] in
theorem gap_linear {a b r t : K}
    (ha : Price (-N) a) (hb : Price (-N) b)
    (g : 0 < b ^ 2 - a ^ 2 ∧ Low (-2 * N) (b ^ 2 - a ^ 2))
    (hr : r = 0 ∨ Double r) (ht : Double t) :
    Low (-N) (r * a + t * b) := by
  rcases hr with rfl|hr
  · rw [zero_mul, zero_add]
    zprice +sign [g, sq_nonneg a, ht.sq]
  have eq : (r * a + t * b) * (t * b - r * a) = 4 * (b ^ 2 - a ^ 2) := by
    rw [add_comm, ← sq_sub_sq, mul_pow, mul_pow, ht.sq, hr.sq, mul_sub]
  zprice [eq, g.2, ha, hb, hr.price, ht.price]

end Pair

/-! ## Radial cancellation -/

def WidthX (m : ℝ) (f : Strip) : Prop :=
  ∀ x s : K, Hol (fun y => f (y, s)) (disc m x)

variable {m : ℝ} {f g : Strip}

theorem WidthX.mul (h : WidthX m f) (k : WidthX m g) :
    WidthX m (f * g) :=
  fun _ _ => (h _ _).mul (k _ _)

theorem WidthX.nudge (h : WidthX m f) (P : Plane) (δ) :
    WidthX m (fun v => f (P.nudge δ v)) := by
  intro x s
  refine (h (x - δ * P.d s) s).comp (.sub .id (.const (δ * P.d s))) ?_
  exact fun _ hy => by simpa only [mem_disc, sub_sub_sub_cancel_right] using hy

theorem volume_zero [OscTheory] [ArcTheory] (h : Stride w N)
    {f : K → KC} {φ : K → K}
    (hl : Lifts f) (hb : BoundSupportZ f)
    (u : UniformZ w φ)
    (price : ∀ x, Price (-N) (difZ φ x 1))
    (gap : ∀ x, f x ≠ 0 → Low (-N) (difZ φ x 1))
    (ampl : ∀ x, Hol (fun y => KC.phase (-φ y) * f y) (disc (mesh w N) x)) :
    (∫ᶻ x, f x) = 0 := by
  refine volumeZ_eq_zero_of_nonstationary hl hb (fun x hx => ⟨mesh w N, ?_⟩)
  have eq : (fun y => KC.phase (φ y) • (KC.phase (-φ y) * f y)) = f := by
    funext y
    rw [smul_eq_mul, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]
  rw [← eq]
  refine nonstationaryZ_of_phase (p := -N + w) h.fine ?_ (u.hol x) ?_ (ampl x) (v := 1) .one ?_
  · unfold mesh
    karith [h.pos, h.room]
  · intro y hy
    refine (u.hol x).price_sub_of_difZ ?_ hy mem_disc_self (mem_disc.mp hy).price
    intro z _ d hd
    rw [show d = d • (1:K) by simp, (u.holAt z).difZ_dir_smul]
    simpa only [zero_add] using hd.smul (price z)
  · zprice [gap x hx, h.strict]

namespace Pair

variable [ArcTheory]

theorem slide (m : i.Momentum w N) (r d : K) :
    UniformZ w (fun x => r * i.R w (x - d)) ∧
    ∀ x, difZ (fun y => r * i.R w (y - d)) x 1 = r * i.mom w (x - d) := by
  refine ⟨?_, fun x => ?_⟩
  · simp only [sub_eq_add_neg]
    exact (UniformZ.const _).mul' (m.uniform.translate _)
  · rw [← m.deriv]
    have h := (HolAt.const r).difZ_mul (m.uniform.holAt (x - d)) 1
    rw [difZ_const, zero_mul, zero_add] at h
    refine (difZ_congr_line ?_).trans h
    exact Filter.Eventually.of_forall fun _ => by rw [add_sub_right_comm]

variable [LegTheory]

theorem at_angle (h : Pair P w N i j) (r t s) :
    let φ := fun x => sound P w i j r t (x, s)
    UniformZ w φ ∧ ∀ x, difZ φ x 1 =
      r * i.mom w x + t * j.mom w (P.nudge (j.y - i.y) (x, s)).1 := by
  obtain ⟨a, da⟩ := slide h.inner r 0
  simp only [sub_zero] at a da
  obtain ⟨b, db⟩ := slide h.outer t ((j.y - i.y) * P.d s)
  exact ⟨a.add' b, fun x =>
    ((a.holAt _).difZ_add (b.holAt _) 1).trans (congrArg₂ (· + ·) (da x) (db x))⟩

/-- A remaining outer beat annihilates the radial integral. -/
theorem quiet [OscTheory] (h : Pair P w N i j)
    {r t : K} (hr : r = 0 ∨ Double r) (ht : Double t)
    (hl : Lifts f) (supp : Supported w i f)
    (width : WidthX (mesh w N) (back (sound P w i j r t) f))
    (s) : (∫ᶻ x, f (x, s)) = 0 := by
  obtain ⟨u, d⟩ := h.at_angle r t s
  refine volume_zero h.toStride
    (hl.comp (.pair .id (.const s)) (fun _ _ => trivial))
    ⟨_, fun _ hx => h.inner.price_x (supp _ hx)⟩ u ?_ ?_ (fun x => width x s)
  · intro x
    rw [d x]
    exact (pmul (hr.elim (fun he => he ▸ Price.zero) Double.price) (h.inner.price _)).add
      (pmul ht.price (h.outer.price _))
  · intro x hx
    rw [d x]
    exact gap_linear (h.inner.price _) (h.outer.price _) (h.gap (supp (x, s) hx)) hr ht

end Pair

/-! ## Polarization -/

def cone (P : Plane) (v : Grid) (k q b t : K) :=
  k ^ 2 + P.rail q b v + drive P q v * t

theorem cone_flip (P : Plane) (v k q b t) :
    cone P v (-k) (-q) (-b) (-t) = cone P v k q b t := by
  unfold cone Plane.rail drive
  ring

/-- Polarization identity when inner torque vanishes. -/
theorem cone_add (P : Plane) (v k₁ k₂ q₁ q₂ b t₁ t₂) :
    q₁ * q₂ * cone P v (k₁ + k₂) (q₁ + q₂) b (t₁ + t₂) =
    (q₁ + q₂) * (q₂ * cone P v k₁ q₁ 0 t₁ + q₁ * cone P v k₂ q₂ b t₂) -
      ((q₂ * k₁ - q₁ * k₂) ^ 2 + P.E v.2 * (q₁ * b) ^ 2) := by
  unfold cone Plane.rail drive
  ring

theorem cone_gap (B : P.Bounds) {v k₁ k₂ q₁ q₂ b t₁ t₂}
    (h₁ : High (-2 * N) (cone P v k₁ q₁ 0 t₁))
    (h₂ : High (-2 * N) (cone P v k₂ q₂ b t₂))
    (c₁ : ExactPrice (-N) q₁)
    (c₂ : Price (-N) q₂)
    (tilt : Low (-N) b) :
    Low (-2 * N) (cone P v (k₁ + k₂) (q₁ + q₂) b (t₁ + t₂)) := by
  have e : Low 0 (P.E v.2) := by
    unfold Plane.E
    zprice [(B.ρ_unit v.2).exactPrice, (B.A_unit v.2).exactPrice]
  have e' : 0 ≤ P.E v.2 := by unfold Plane.E; positivity
  have pos : Low (-4 * N) ((q₂ * k₁ - q₁ * k₂) ^ 2 + P.E v.2 * (q₁ * b) ^ 2) := by
    zprice +sign [sq_nonneg (q₂ * k₁ - q₁ * k₂), sq_nonneg (q₁ * b), e, e', c₁, tilt]
  have tiny : High (-4 * N)
      ((q₁ + q₂) * (q₂ * cone P v k₁ q₁ 0 t₁ + q₁ * cone P v k₂ q₂ b t₂)) := by
    zprice [c₁, c₂, h₁, h₂]
  have product : Low (-4 * N) (q₁ * q₂ * cone P v (k₁ + k₂) (q₁ + q₂) b (t₁ + t₂)) := by
    rw [cone_add]
    zprice [pos, tiny]
  zprice [product, c₁, c₂]

theorem cone_stable (B : P.Bounds) (hN : 0 < N)
    {v : Grid} (hx : Price 0 v.1) {k q b t}
    (gap : Low (-2 * N) (cone P v k q b t))
    (hq : Price (-N) q) (hb : Price (-N) b) (ht : Price (-N) t)
    {q' b'} (dq : Price 0 (q' - q)) (db : Price 0 (b' - b)) :
    Low (-2 * N) (cone P v k q' b' t) := by
  let a := 2 * P.f v.2 * P.ρ v.2 ^ 3 * v.1
  have hp : Price 0 a := by
    unfold a
    zprice [hx, (B.f.value v.2).price, (B.ρ.value v.2).price]
  have hq' : Price (-N) q' := by zprice [dq, hN, hq]
  have hb' : Price (-N) b' := by zprice [db, hN, hb]
  let r := (q' + q) * v.1 ^ 2 - b * a + 2 * P.ρ v.2 ^ 2 * t
  let s := (b' + b) * P.E v.2 - q' * a
  have hr : Price (-N) r := by
    unfold r
    zprice [hq, hq', hb, hp, hx, ht, (B.ρ.value v.2).price]
  have hs : Price (-N) s := by
    unfold s
    zprice [hb, hb', hq', hp, (B.E.value v.2).price]
  have diff : Price (-N) (cone P v k q' b' t - cone P v k q b t) := by
    rw [show _ - _ = (q' - q) * r + (b' - b) * s by
      unfold cone drive Plane.rail r s a; ring]
    exact (pmul dq hr).add (pmul db hs)
  zprice [diff, gap, hN]

/-! ## Mixed ellipticity -/

/-- A single characteristic phase on an inner allowed set. -/
structure Characteristic (P : Plane) (w N : ℝ) (i : Trio) (φ : Rhythm)
    (q b : K) : Prop extends Ready w N φ where
  periodic_X (x : K) : CircuitPeriodic (fun s => dX φ (x, s))
  periodic_S (x : K) : CircuitPeriodic (fun s => dS φ (x, s))
  charge : ExactPrice (-N) q
  ray (v : Grid) (hx : i.Allowed w v.1) : High (-2 * N) (symbol P q b φ v)

namespace Characteristic
variable [ArcTheory]

theorem elliptic (s : Stride w N) (B : P.Bounds) (m : i.Momentum w N)
    {φ₁ φ₂ q₁ q₂ b}
    (h : Characteristic P w N i φ₁ q₁ 0)
    (k : Characteristic P w N i φ₂ q₂ b)
    (tilt : ExactPrice (-N) b)
    {q' b'} (dq : Price 0 (q' - (q₁ + q₂))) (db : Price 0 (b' - b)) :
    Bright P w N i (φ₁ + φ₂) q' b' := by
  have x v : dX (φ₁ + φ₂) v = dX φ₁ v + dX φ₂ v :=
    (h.uniform.holAt v).difZ_add (k.uniform.holAt v) _
  have a v : dS (φ₁ + φ₂) v = dS φ₁ v + dS φ₂ v :=
    (h.uniform.holAt v).difZ_add (k.uniform.holAt v) _
  have q := h.charge.price.add k.charge.price
  exact {
    toStride := s
    momentum := m
    uniform := h.uniform.add' k.uniform
    radial v := by rw [x]; exact (h.radial v).add (k.radial v)
    angular v hx := by rw [a]; exact (h.angular _ hx).add (k.angular _ hx)
    periodic_X y t n hn := by
      simp only [x]
      exact congrArg₂ _ (h.periodic_X y t n hn) (k.periodic_X y t n hn)
    periodic_S y t n hn := by
      simp only [a]
      exact congrArg₂ _ (h.periodic_S y t n hn) (k.periodic_S y t n hn)
    charge := by zprice [s.high, q, dq]
    tilt := by zprice [s.high, tilt, db]
    gap v hv := by
      have hx := m.price_x hv
      rw [symbol, x, a]
      exact cone_stable B s.high hx
        (cone_gap B (h.ray v hv) (k.ray v hv) h.charge k.charge.price tilt.low) q tilt.price
        ((h.angular _ hx).add (k.angular _ hx)) dq db
  }

theorem reverse {φ q b} (h : Characteristic P w N i φ q b) :
    Characteristic P w N i (-φ) (-q) (-b) := by
  have x v : dX (-φ) v = -dX φ v := (h.uniform.holAt v).difZ_neg _
  have a v : dS (-φ) v = -dS φ v := (h.uniform.holAt v).difZ_neg _
  exact {
    uniform := h.uniform.neg'
    radial v := by rw [x]; exact (h.radial v).neg
    angular v hx := by rw [a]; exact (h.angular _ hx).neg
    periodic_X y t n hn := by simp only [x]; exact congrArg _ (h.periodic_X y t n hn)
    periodic_S y t n hn := by simp only [a]; exact congrArg _ (h.periodic_S y t n hn)
    charge := h.charge.neg
    ray v hv := by
      change High _ (cone _ _ _ _ _ _)
      rw [x, a, cone_flip]
      exact h.ray v hv
  }

theorem of_leg [LegTheory] (s : Stride w N) (p : P.Valid w)
    {a : Stamp} (hi : a.2.Large N)
    (pitch : Price 0 (a.2.y - i.y))
    (land : ∀ v : Grid, i.Allowed w v.1 →
      a.2.Allowed w (P.nudge (a.2.y - i.y) v).1)
    {r} (hr : Finger r) :
    Characteristic P w N i (saw P w a i.y r) a.q ((a.2.y - i.y) * a.q) := by
  have H := LegTheory.leg p hi s.pos s.room pitch hr.price
  have M := LegTheory.momentum hi s.pos s.room
  have hc : Characteristic P w N i (a.2.leg P w i.y r) a.2.q
      ((a.2.y - i.y) * a.2.q) := {
    uniform := H.uniform
    radial := H.price_x
    angular := H.price_s
    periodic_X := H.periodic_x
    periodic_S := H.periodic_s
    charge := hi.charge
    ray v hv := by
      rw [symbol, drive, H.eikonal, mul_pow, hr.sq, one_mul]
      exact (M.gap (land v hv)).high (by karith [s.pos])
  }
  unfold saw
  rw [show a.q = tone a * a.2.q from rfl]
  rcases finger a with h|h
  · simp only [h, one_mul]
    exact hc
  · simp only [h, neg_one_mul, mul_neg]
    exact hc.reverse

end Characteristic

/-- Mixed fabric is bright: the total symbol has a gap. -/
theorem Pair.bright [ArcTheory] [PlaneTheory] [LegTheory]
    {a b : Stamp} (h : Pair P w N a.2 b.2)
    {r t} (hr : Finger r) (ht : Finger t)
    {q β} (dq : Price 0 (q - (a.q + b.q)))
    (dβ : Price 0 (β - (b.2.y - a.2.y) * b.q)) :
    Bright P w N a.2 (duet P w a b r t) q β := by
  have inner := Characteristic.of_leg (i := a.2) h.toStride h.valid h.first
    (by rw [sub_self]; exact .zero) (fun v hv => by simpa [Plane.nudge]) hr
  rw [sub_self, zero_mul] at inner
  have outer := Characteristic.of_leg h.toStride h.valid h.second h.pitch
    (fun _ hv => (h.landing hv).1) ht
  exact Characteristic.elliptic h.toStride h.valid.bounds h.inner inner outer
    (by zprice [h.pitch, h.nest.pitch, outer.charge]) dq dβ

end

/-!
# Patches

Lifting to fields on the full space. We also give the opposing-patch
interaction proof for the angular moment. This needs both the radial
gap and the angular width of the fabric.
-/

section
open ZoomCalc Dairy

variable [Zoom]
variable {w N : ℝ} {P : Plane} {i j : Trio} {l k : Label}
variable {φ χ : Rhythm} {f g : Scalar}

/-- A field on one paired-sector sheet. -/
structure Patch (P : Plane) (w N : ℝ) (i : Trio) (φ : Rhythm) (l : Label)
    (f : Scalar) : Prop where
  profile : Profile l f
  fabric : Fabric w N i φ (P.strip l i.y f)

/-! ## Orbit support -/

/-- Localized around the orbit at `y`. -/
def Local (P : Plane) (y : K) (f : Scalar) : Prop :=
  ∀ X, f X ≠ 0 → Price 0 (P.xiCoord y X)

theorem Local.physical [PlaneTheory] (p : P.Valid w) {y} (hf : Local P y f)
    {X} (hx : f X ≠ 0) :
    Price 0 (X 2 - y * P.ξ (X 3)) := by
  have h := pmul (hf _ hx) (p.bounds.ρ_unit (X 3)).price
  rwa [Plane.xiCoord, div_mul_cancel₀ _ (p.ρ_pos _).ne'] at h

theorem Local.meet [PlaneTheory] (p : P.Valid w) {y z}
    (hf : Local P y f) (hg : Local P z g) (h : f * g ≠ 0) :
    Price 0 (y - z) := by
  obtain ⟨X, hX⟩ := Function.ne_iff.mp h
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hX
  have h0 := (hg.physical p b).sub (hf.physical p a)
  rw [sub_sub_sub_cancel_left, ← sub_mul] at h0
  zprice [h0, (p.bounds.ξ_unit (X 3)).exactPrice]

theorem local_of_span [StripTheory] (p : P.Valid w)
    (hf : Profile l f) {y} (span : SpanX 0 (P.strip l y f)) :
    Local P y f := by
  intro X hx
  simpa only [neg_zero] using span _ (((StripTheory.laws p hf y).detect X).mp hx)

def Allowed (P : Plane) (w : ℝ) (i : Trio) (f : Scalar) : Prop :=
  ∀ X, f X ≠ 0 → i.Allowed w (P.xiCoord i.y X)

theorem coord_station (p : P.Valid w) (y v) :
    P.xiCoord y (P.station y v) = v.1 := by
  change (P.ρ v.2 * v.1 + y * P.ξ v.2 - y * P.ξ v.2) / P.ρ v.2 = _
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (p.ρ_pos _).ne']

theorem Allowed.supp (p : P.Valid w) (hf : Allowed P w i f) :
    Supported w i (P.strip l i.y f) := by
  intro v hv
  rw [← coord_station p i.y v]
  exact hf _ (mul_ne_zero_iff.mp hv).2

theorem coord_change (P : Plane) (y z X) :
    (P.nudge (z - y) (P.xiCoord y X, X 3)).1 = P.xiCoord z X := by
  simp only [Plane.nudge, Plane.d, Plane.xiCoord]
  ring

namespace Patch

theorem span (hf : Patch P w N i φ l f) (m : i.Momentum w N) :
    SpanX 0 (P.strip l i.y f) :=
  hf.fabric.supp.span m

theorem centered [StripTheory] (hf : Patch P w N i φ l f)
    (p : P.Valid w) (m : i.Momentum w N) :
    Local P i.y f :=
  local_of_span p hf.profile (hf.span m)

theorem laws [StripTheory] (hf : Patch P w N i φ l f) (p : P.Valid w) :
    StripLaws P l i.y f (P.strip l i.y f) :=
  StripTheory.laws p hf.profile _

theorem bolt [StripTheory] (hf : Patch P w N i φ l f) (p : P.Valid w) :
    Bolt w N i φ (P.retune i.y l).ell (P.strip l i.y f) :=
  ⟨hf.fabric, (hf.laws p).toStripShape⟩

theorem of_strip [StripTheory] (p : P.Valid w) (l) {u}
    (h : Bolt w N i φ (P.retune i.y l).ell u) :
    ∃ f, Patch P w N i φ l f ∧ P.strip l i.y f = u := by
  obtain ⟨f, pf, rfl⟩ := StripTheory.onto p l i.y h.toStripShape
  exact ⟨f, ⟨pf, h.toFabric⟩, rfl⟩

/-! ## Patch calculus -/

theorem sub (hf : Patch P w N i φ l f) (hg : Patch P w N i φ l g) :
    Patch P w N i φ l (f - g) := by
  refine ⟨hf.profile.sub hg.profile, ?_⟩
  rw [P.strip_sub]
  exact hf.fabric.sub hg.fabric

theorem radial (hf : Patch P w N i φ l f) (p : P.Valid w) (s : Stride w N) :
    Patch P w N i φ l (rad f) := by
  refine ⟨hf.profile.still_smul still_rad (Reg.id.apply 2), ?_⟩
  have eq : P.strip l i.y (rad f) = fun v =>
      (P.ρ v.2 * v.1 + i.y * P.ξ v.2) • P.strip l i.y f v :=
    funext fun _ => mul_smul_comm ..
  rw [eq]
  exact hf.fabric.scale_uniform s (.add'
    (.mul' p.ρ_reg.uniform.pre_snd UniformZ.id.fst)
    (.mul' (.const _) p.ξ_reg.uniform.pre_snd))

theorem angular (hf : Patch P w N i φ l f) (s : Stride w N)
    {u : K → KC} (hu : UniformZ w u) (per : CircuitPeriodic u) :
    Patch P w N i φ l (ang u f) := by
  refine ⟨hf.profile.still_mul (still_angle per) (reg_angle hu), ?_⟩
  rw [show ang u f = (fun X => u (X 3)) * f from rfl, P.strip_mul_left rfl]
  exact hf.fabric.times ((Width2.of_uniform hu.pre_snd).mono s.fine le_rfl)

theorem retimed [StripTheory] [ElemTheory]
    (hf : Patch P w N i φ l f) (p : P.Valid w) (s : Stride w N)
    (hc : k.q = l.q) (ha : Price (-w) ((k.b - l.b) * i.y)) (hb : Price (-w) (k.ell - l.ell)) :
    Patch P w N i φ k (retime l k f) := by
  have prof := hf.profile.flo_mul (flo_carrier hc) (reg_carrier l k)
  rw [sub_add_cancel] at prof
  refine ⟨prof, ?_⟩
  rw [show retime l k f = carrier l k * f from rfl, P.strip_mul_left hc]
  exact hf.fabric.times ((StripTheory.retime p _ ha hb).mono (s.pos.le.trans s.fine) le_rfl)

theorem prod_slow (hf : Patch P w N i φ l f)
    (m : Loom w N i φ)
    (hg : Profile k g)
    (slow : ∀ v : Grid, Price 0 v.1 →
      Hol (P.strip k i.y g) (disc w v.1 ×ˢ disc w v.2)) :
    Patch P w N i φ (k + l) (g * f) := by
  refine ⟨hg.mul hf.profile, ?_⟩
  rw [P.strip_mul]
  exact hf.fabric.times_on m fun _ hx =>
    (slow _ (m.momentum.price_x hx)).mono fun _ hu => ⟨disc_anti m.fine hu.1, hu.2⟩

theorem prod (hf : Patch P w N i φ l f)
    (hg : Profile k g)
    (width : Width2 (mesh w N) w (back χ (P.strip k i.y g))) :
    Patch P w N i (φ + χ) (l + k) (f * g) := by
  refine ⟨hf.profile.mul hg, ?_⟩
  rw [P.strip_mul]
  exact {
    supp := fun _ hv => hf.fabric.supp _ (mul_ne_zero_iff.mp hv).1
    width := by rw [back_mul]; exact hf.fabric.width.mul width
  }

theorem prod_opp (hf : Patch P w N i φ l f)
    (hg : Patch P w N i χ (-l) g) :
    Patch P w N i (φ + χ) 0 (f * g) :=
  add_neg_cancel l ▸ hf.prod hg.profile hg.fabric.width

section Differential

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem stir (p : P.Valid w) (y) : UniformZ w (P.stir y) :=
  .add' (.mul' (.const _) (p.ξ_reg.uniform.difZ_dir _).pre_snd)
    (.mul' (p.ρ_reg.uniform.difZ_dir _).pre_snd UniformZ.id.fst)

variable [PlaneTheory]

theorem speed (p : P.Valid w) (l y) : UniformZ w (P.speed l y) := by
  have x : UniformZ w (fun v : Grid => v.1) := UniformZ.id.fst
  have r := p.ρ_reg.uniform
  have u := p.calculus.f.uniform
  have k := p.calculus.k.uniform
  have ξ := p.ξ_reg.uniform
  have a := u.sub' (k.mul' ξ)
  have c := ((UniformZ.const 1).div (r.pow 3)
    (fun t => (p.bounds.ρ_unit t).exactPrice.pow _)).sub' (k.mul' r)
  have z := r.pre_snd.mul' x
  have b := ((UniformZ.const 1).div (p.A_reg.uniform.pow 2)
    (fun t => (p.bounds.A_unit t).exactPrice.pow _)).sub' (u.mul' ξ)
  refine .add' (.mul' (.const _) b.pre_snd) (.mul' (.const _)
    (.sub' ?_ ((stir p y).pow _)))
  exact .add' (.add' (.mul' (.mul' (.const _) a.pre_snd) z)
    (.mul' (.mul' (.const _) a.pre_snd) ξ.pre_snd)) ((c.pre_snd.mul' x).mul' z)

theorem deriv [ElemTheory] [StripTheory]
    (hf : Patch P w N i φ l f) (p : P.Valid w) (m : Loom w N i φ) (d) :
    Patch P w N i φ l (Cal.D d f) := by
  refine ⟨hf.profile.D d, ?_⟩
  have F := hf.fabric
  have H := F.times (Width2.const KC.I)
  have L := hf.laws p
  have e (v : Grid) := (p.bounds.ρ_unit v.2).exactPrice
  have s := m.toStride
  have cases : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases cases d with rfl | rfl | rfl | rfl
  · rw [funext L.deriv₀]
    exact H.scale (.const _)
  · rw [funext L.deriv₁]
    exact H.scale (.const _)
  · rw [funext L.deriv₂]
    exact ((F.radial m).scale_uniform s (p.ρ_reg.uniform.pre_snd.inv e)).add
      (H.scale_uniform s (.mul' (.const _) (stir p _)))
  · rw [funext L.deriv₃]
    exact ((F.angular m).sub ((F.radial m).scale_uniform s
      ((stir p _).div p.ρ_reg.uniform.pre_snd e))).add
      (H.scale_uniform s (speed p _ _))

end Differential

end Patch

/-! ## Primitive and oscillator -/

namespace Patch

variable [StripTheory]

section
variable [ArcTheory] [ElemTheory] [PlaneTheory]

theorem primitive [IntegrationTheory]
    (p : P.Valid w) {r} (d : Drum w N i r)
    (hf : Patch P w N i (beat w i r) 0 f) :
    ∃ u, Patch P w N i (beat w i r) 0 u ∧
      Width2 w w (P.strip 0 i.y (f - Cal.D 2 u)) := by
  obtain ⟨a, ha, width⟩ := d.primitive p (hf.bolt p)
  obtain ⟨u, hu, rfl⟩ := of_strip p 0 ha
  refine ⟨u, hu, ?_⟩
  rw [P.strip_sub, funext (hu.laws p).deriv₂]
  simp only [show (0:Label).q = 0 from rfl, zero_mul, zero_smul, add_zero]
  exact width

variable [TransferTheory] [FilterTheory]

theorem osc (hf : Patch P w N i φ l f)
    (p : P.Valid w) (m : Loom w N i φ) (σ) :
    Patch P w N i φ l (P.osc l σ f) := by
  refine ⟨p.profile_osc σ hf.profile, ?_⟩
  rw [strip_act p hf.profile]
  exact hf.fabric.action m p _ _ _

variable {σ : K} {b : ℝ}

theorem bright
    (p : P.Valid w)
    (e : Bright P w N i φ l.q (l.b - i.y * l.q))
    (hf : Patch P w N i φ l f) (hσ : Price 0 σ) (price : Price b f) :
    ∃ u g, Patch P w N i φ l u ∧ Patch P w N i φ l g ∧ Price (b + w / 2) g ∧
      P.osc l σ u - (f + g) = 0 := by
  have h := hf.laws p
  obtain ⟨a, ha, shape, cost⟩ := e.inverse p hσ hf.fabric h.toStripShape ((h.price _).mp price)
  obtain ⟨u, hu, rfl⟩ := of_strip p l ⟨ha, shape⟩
  have hg := (hu.osc p e.toLoom σ).sub hf
  refine ⟨_, _, hu, hg, ((hg.laws p).price _).mpr ?_, by abel⟩
  rwa [P.strip_sub, strip_act p hu.profile]

theorem drum [IntegrationTheory] [GenericAPI.BoundTheory]
    (p : P.Valid w)
    {t} (d : Drum w N i t) (hq : Price 0 l.q) (hb : Price 0 (l.b - i.y * l.q))
    (hf : Patch P w N i (beat w i t) l f) (hσ : Price 0 σ) (price : Price b f) :
    ∃ u g, Patch P w N i (beat w i t) l u ∧ Patch P w N i (beat w i t) l g ∧ Price (b + w / 2) g ∧
      Patch P w N i (beat w i t) l (P.osc l σ u - (f + g)) ∧
      Width2 w w (P.strip l i.y (P.osc l σ u - (f + g))) := by
  obtain ⟨a, r, ha, hr, width, cost⟩ := d.inverse p hq hb hσ
    (hf.bolt p) (((hf.laws p).price _).mp price)
  obtain ⟨u, hu, rfl⟩ := of_strip p l ha
  obtain ⟨v, hv, rfl⟩ := of_strip p l hr
  have hg := ((hu.osc p d.loom σ).sub hf).sub hv
  refine ⟨_, _, hu, hg, ((hg.laws p).price _).mpr ?_, ?_⟩
  · rwa [P.strip_sub, P.strip_sub, strip_act p hu.profile]
  · rw [show _ - (_ + _) = v by abel]
    exact ⟨hv, width⟩

end

/-! ## Opposing patches -/

theorem narrow (p : P.Valid w) {r} (hf : Patch P w N i (beat w i r) 0 f) :
    Narrow w f :=
  StripTheory.narrow p hf.profile _ (beat_sweep hf.fabric)

theorem beat_same (p : P.Valid w) {r t}
    (hf : Patch P w N i (beat w i r) l f)
    (hg : Patch P w N i (beat w i t) (-l) g) :
    Narrow w (f * g) := by
  have h := hf.prod_opp hg
  rw [show beat _ _ _ + beat _ _ _ = beat w i (r + t) from funext fun _ => (add_mul ..).symm] at h
  exact h.narrow p

section Gap

variable [LegTheory] [ArcTheory] [OscTheory]

theorem quiet (h : Pair P w N i j) {r t}
    (hr : r = 0 ∨ Double r) (ht : Double t)
    (hf : Profile 0 f)
    (supp : Supported w i (P.strip 0 i.y f))
    (width : WidthX (mesh w N) (back (sound P w i j r t) (P.strip 0 i.y f))) :
    Narrow w f := by
  have lift := (StripTheory.laws h.valid hf i.y).reg.lifts
  have hz : moment f = 0 := by
    funext s
    rw [moment, StripTheory.moment h.valid hf i.y, h.quiet hr ht lift supp width, smul_zero]
    rfl
  rw [Narrow, hz]
  exact UniformZ.const _

theorem mixed {a b : Stamp} (h : Pair P w N a.2 b.2)
    {r t r' t'} (hr : Finger r) (ht : Finger t) (hr' : Finger r') (ht' : Finger t')
    (hf : Patch P w N a.2 (duet P w a b r t) l f)
    (hg : Patch P w N a.2 (duet P w a.opp b.opp r' t') (-l) g) :
    Narrow w (f * g) := by
  have prod := hf.prod_opp hg
  rw [duet_opp] at prod
  rcases interval_either b ht ht' with e|e
  · rw [e, sound_inner] at prod
    exact prod.narrow h.valid
  exact quiet h (interval_either a hr hr') e prod.profile prod.fabric.supp
    prod.fabric.width.horizontal

end Gap

variable [PlaneTheory] [ElemTheory]

omit [StripTheory] in
theorem slip_width (p : P.Valid w) (hq : Price 0 l.q) {δ} (hd : Price 0 δ)
    {m} (hm : 0 ≤ m) (y) :
    WidthX m (fun v => KC.phase (P.slip l y δ v)) := by
  intro x s
  let a := (δ ^ 2 * l.q / 2 - δ * (l.b - y * l.q)) * P.W s
  let b := δ * l.q * P.D s
  let c := δ * P.d s / 2
  have hb : Price 0 b :=
    pmul (pmul hd hq) (p.bounds.D.value s).price
  change Hol (fun z => KC.phase (a + b * (z - c))) _
  refine (hol_phase (a + b * (x - c))).comp
    (.add (.const _) (.mul (.const _) (.sub .id (.const _)))) ?_
  intro z hz
  simp only [mem_disc, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right]
  simpa only [zero_add] using hb.mul_high (mem_disc.mp (disc_anti hm hz))

theorem moved (p : P.Valid w) (s : Stride w N)
    (hf : Patch P w N i φ l f)
    (hq : Price 0 l.q) {y} (hy : Price 0 (i.y - y)) :
    WidthX (mesh w N)
      (back (fun v => φ (P.nudge (i.y - y) v)) (P.strip l y f)) := by
  have width := WidthX.nudge hf.fabric.width.horizontal P (i.y - y)
  have eq : back (fun v => φ (P.nudge (i.y - y) v)) (P.strip l y f) =
      (fun v => KC.phase (P.slip l y (i.y - y) v)) *
      fun v => back φ (P.strip l i.y f) (P.nudge (i.y - y) v) := by
    funext v
    rw [back, (hf.laws p).transition y v, mul_left_comm]
    rfl
  rw [eq]
  exact (slip_width p hq hy (s.pos.le.trans s.fine) y).mul width

theorem beat_nested [LegTheory] [ArcTheory] [OscTheory]
    (h : Pair P w N i j) (hq : Price 0 l.q)
    {r t} (hr : Double r) (ht : Double t)
    (hf : Patch P w N i (beat w i r) l f)
    (hg : Patch P w N j (beat w j t) (-l) g) :
    Narrow w (f * g) := by
  refine quiet h (.inr hr) ht (add_neg_cancel l ▸ hf.profile.mul hg.profile) ?_ ?_
  · rw [← add_neg_cancel l, P.strip_mul]
    exact fun _ hv => hf.fabric.supp _ (mul_ne_zero_iff.mp hv).1
  · rw [← add_neg_cancel l, P.strip_mul,
      show sound P w i j r t = beat w i r +
        fun v => beat w j t (P.nudge (j.y - i.y) v) from rfl, back_mul]
    exact WidthX.mul hf.fabric.width.horizontal (hg.moved h.valid h.toStride hq.neg h.pitch)

end Patch

end

/-!
# The quilt

Putting the patches together into the extra sector and
showing why the products of two single-leaf inputs are covered.
-/

section

open ZoomCalc Dairy

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {w : ℝ} {c : Cellar} {k l : Label}
variable {a : Plaque} {i j : Trio} {u v : Stamp} {f g : Scalar}
variable {φ : Rhythm} {r t : K}

abbrev Sheet (s : Stage) (w : ℝ) := Patch s.toPlane w s.bandN

/-! ## Setting -/

theorem stride (e : Env s w c) : Stride w s.bandN where
  pos := e.pos
  room := by eprice [e.upper, s.weight_pos]

theorem family_momentum [LegTheory] (e : Env s w c) (hi : c.family i) :
    i.Momentum w s.bandN :=
  LegTheory.momentum (e.large hi) e.pos (stride e).room

theorem drum [LegTheory] (e : Env s w c) (hi : c.family i) (hr : Double r) :
    Drum w s.bandN i r where
  toStride := stride e
  momentum := family_momentum e hi
  coeff := hr.price

theorem pair (e : Env s w c) (hi : c.family i) (hj : c.family j)
    (pitch : Price 0 (j.y - i.y)) (nest : Trio.Nest s.toPlane s.bandN i j) :
    Pair s.toPlane w s.bandN i j where
  toStride := stride e
  valid := e.plane
  first := e.large hi
  second := e.large hj
  pitch := pitch
  nest := nest

theorem duo (e : Env s w c) (h : Mix s c l u v) :
    Pair s.toPlane w s.bandN u.2 v.2 :=
  pair e h.first h.second (h.pitch₂.sub_symm.sub_trans h.pitch₁) h.nest

omit [Request] [Design] [Forecast] in
theorem tilt_eq (hq : l.q ≠ 0) (y) :
    l.b - y * l.q = (l.pitch - y) * l.q := by
  rw [sub_mul, Label.pitch, div_mul_cancel₀ _ hq]

theorem bright [ArcTheory] [PlaneTheory] [LegTheory]
    (e : Env s w c) (h : Mix s c l u v) (hr : Finger r) (ht : Finger t) :
    Bright s.toPlane w s.bandN u.2 (duet s.toPlane w u v r t) l.q (l.b - u.2.y * l.q) := by
  refine (duo e h).bright hr ht h.close ?_
  rw [tilt_eq h.charge.ne_zero,
    show _ - _ = (l.pitch - u.2.y) * (l.q - (u.q + v.q)) -
      ((u.2.y - l.pitch) * u.q + (v.2.y - l.pitch) * v.q) by ring]
  exact (pmul h.pitch₁ h.close).sub h.torque

section
omit [Request] [Design] [Forecast]

theorem tiny_q (h : Tiny c l) : Price 0 l.q :=
  h.elim (fun e => e ▸ Price.zero) (fun hs => hs.1.price)

theorem near_price {y} (hl : Near l y) (hne : l ≠ 0) :
    Price 0 (l.pitch - y) :=
  hl.resolve_left hne

theorem closer {y z} (hl : Near l y) (hp : Price 0 (y - z)) : Near l z :=
  hl.imp_right fun hy => hy.sub_trans hp

theorem meet_add {y} (m : Meet k l) (hk : k ≠ 0)
    (hp : Price 0 (k.pitch - y)) : Near (k + l) y := by
  obtain ⟨_, nk, _, nb⟩ := m
  exact closer nb ((near_price nk hk).sub_symm.sub_trans hp)

end

theorem near_shift (addr : Addr s c l a) {y} (n : Near l y) (sh : Shift s l k) :
    Near k y :=
  .inr (((addr.shift_pitch sh).mono (margins s).shift.le).sub_trans
    (near_price n sh.nonzero))

/-! ## Safety at tiny labels -/

/-- Width needed for a factor that may multiply a patch. -/
structure Slow (s : Stage) (w : ℝ) (y : K) (l : Label) (f : Scalar) : Prop where
  profile : Profile l f
  width (v : Grid) (hx : Price 0 v.1) :
    Hol (s.strip l y f) (disc w v.1 ×ˢ disc w v.2)

theorem chamber_strip (hf : Profile 0 f) (s : Stage) (y) :
    chamberSlice s y f = s.strip 0 y f := by
  rw [Plane.strip_null]
  exact funext fun v => hf.flo.still.section_eq (s.station y v)

section
variable [PlaneTheory] [ArcTheory] [IntegrationTheory] {y : K}

theorem slow_trail (e : Env s w c) (hy : c.chamber y) (hf : Trail s w w f) :
    Slow s w y 0 f where
  profile := hf.toProfile
  width v hx := by
    rw [← chamber_strip hf.toProfile s]
    exact e.trail_chamber hf e.pos.le hy (by rwa [sub_self]) _

theorem trail (e : Env s w c) (hy : c.chamber y) (hf : Profile 0 f)
    (span : SpanX 0 (s.strip 0 y f))
    (width : Width2 w w (s.strip 0 y f)) :
    Trail s w w f := by
  refine e.trail_of_chamber hf e.pos.le le_rfl hy ?_ ?_
  · rw [chamber_strip hf]
    exact fun x t => width (x, t)
  · rw [chamber_strip hf]
    exact fun x t h => by simpa only [neg_zero] using span (x, t) h

end

section
variable [LegTheory] {y : K}

/-- At a base hard address, safety is much better radially than
we need for width. It also gives local support. -/
theorem hard_base (e : Env s w c) (h : Small c l)
    (hf : Safety s w l .base f) (pitch : Price 0 (l.pitch - y)) :
    Slow s w y l f ∧ SpanX 0 (s.strip l y f) := by
  obtain ⟨prof, sector⟩ := hf.hard (q_nonzero h.nonzero)
  obtain ⟨span, width⟩ := (LegTheory.low e.plane h.1 pitch prof le_rfl e.pos.le).mp
    (by rw [mul_zero]; exact sector)
  exact ⟨⟨prof, fun _ _ => width.mono e.pos.le le_rfl _⟩, span⟩

variable [PlaneTheory] [ArcTheory] [IntegrationTheory]

theorem slow_pair (e : Env s w c) (h : Tiny c l) (hy : c.chamber y)
    (n : Near l y) (hf : Safety s w l .two f) :
    Slow s w y l f := by
  rcases h with rfl|h
  · rw [safety_soft] at hf
    exact slow_trail e hy hf
  · have ne := q_nonzero h.nonzero
    obtain ⟨p, wnd⟩ := hf.hard ne
    exact ⟨p, fun v _ => ((LegTheory.low e.plane h.1 (near_price n ne) p e.pos.le le_rfl).mp
      wnd).2 v⟩

theorem safe_pair (e : Env s w c) (h : Tiny c l) (hy : c.chamber y)
    (n : Near l y) (hf : Profile l f)
    (span : SpanX 0 (s.strip l y f))
    (width : Width2 w w (s.strip l y f)) :
    Safety s w l .two f := by
  rcases h with rfl|h
  · rw [safety_soft]
    exact trail e hy hf span width
  · have ne := q_nonzero h.nonzero
    rw [safety_slot ne (show ¬Plaque.two.IsMix from id)]
    refine ⟨hf, (LegTheory.low e.plane h.1 (near_price n ne) hf e.pos.le le_rfl).mpr
      ⟨?_, width⟩⟩
    exact fun v hv => (span v hv).mono (neg_le_neg e.pos.le)

theorem slow_base [StripTheory] (e : Env s w c)
    (m : Meet k l) (h : Tiny c k)
    (hf : Safety s w k .base f) (hy : c.chamber y)
    (n : Near l y) (loc : Local s.toPlane y g) (hne : f * g ≠ 0) :
    Slow s w y k f ∧ Near (k + l) y := by
  rcases h with rfl | h
  · rw [safety_soft] at hf
    rw [zero_add]
    exact ⟨slow_trail e hy (hf.mono e.pos.le), n⟩
  · have center : Price 0 (k.pitch - k.pitch) := by rw [sub_self]; exact .zero
    obtain ⟨slow, span⟩ := hard_base e h hf center
    have pitch := (local_of_span e.plane slow.profile span).meet e.plane loc hne
    exact ⟨(hard_base e h hf pitch).1, meet_add m (q_nonzero h.nonzero) pitch⟩

end

/-! ## Extra generators -/

/-- Recipe chooses the family frame and phase. -/
inductive Motif (s : Stage) (w : ℝ) (c : Cellar) :
    Plaque → Trio → Rhythm → Prop
  | radial {i : Trio} {r} (family : c.family i) (hr : Double r) :
    Motif s w c .two i (beat w i r)
  | mixed {u v : Stamp} {r t} (hr : Finger r) (ht : Finger t) :
    Motif s w c (.mix u v) u.2 (duet s.toPlane w u v r t)

/-- A patch in one paired-sector recipe; we also allow zero. -/
def Extra (s : Stage) (w : ℝ) (c : Cellar) (l : Label) (a : Plaque) (f : Scalar) : Prop :=
  f = 0 ∨ ∃ i φ, Motif s w c a i φ ∧ Near l i.y ∧ Sheet s w i φ l f

namespace Motif

theorem extra (m : Motif s w c a i φ)
    (n : Near l i.y) (hf : Sheet s w i φ l f) : Extra s w c l a f :=
  .inr ⟨_, _, m, n, hf⟩

theorem family (m : Motif s w c a i φ) (addr : Addr s c l a) :
    c.family i := by
  cases m with
  | radial hi => exact hi
  | mixed => exact Mix.first addr

theorem chamber (m : Motif s w c a i φ) (e : Env s w c) (addr : Addr s c l a) :
    c.chamber i.y :=
  e.chamber (m.family addr)

theorem loom [LegTheory] [ArcTheory] [PlaneTheory]
    (m : Motif s w c a i φ) (e : Env s w c) (addr : Addr s c l a) :
    Loom w s.bandN i φ := by
  cases m with
  | radial hi hr => exact (drum e hi hr).loom
  | mixed hr ht => exact (bright e addr hr ht).toLoom

end Motif

theorem Extra.zero : Extra s w c l a 0 :=
  .inl rfl

/-! ## Localization and size -/

namespace Local

variable [PlaneTheory] {y : K}

theorem sealed (e : Env s w c) (hy : c.chamber y)
    (hf : Local s.toPlane y f) : Sealed s f := by
  refine ⟨_, (margins s).pitch_collar, fun X hx => ?_⟩
  have core := (hf.physical e.plane hx).mono (neg_nonpos.mpr (margins s).pitch.le)
  refine plus_price ?_ core
  simpa only [add_zero] using (e.reach hy).mul (e.plane.bounds.ξ_unit (X 3)).price

theorem off (e : Env s w c) (hy : c.chamber y)
    (hf : Local s.toPlane y f) : Off f := by
  intro X hx
  by_contra hn
  have mul := plus_price hx (hf.physical e.plane hn).sub_symm
  have unit := e.plane.bounds.ξ_unit (X 3)
  have py : Price 0 y := by
    simpa only [sub_zero, mul_div_cancel_right₀ _ unit.ne] using mul.div unit.exactPrice.low
  exact e.far hy (py.mono (neg_nonpos.mpr (margins s).n.le))

end Local

namespace Extra

theorem coarse [StripTheory] [LegTheory] [PlaneTheory] [ArcTheory] [ElemTheory]
    (e : Env s w c) (addr : Addr s c l a)
    (h : Extra s w c l a f) :
    Jar s l f ∧ Off f ∧ UniformZ (s.fy 0.2) f ∧ (l ≠ 0 → Wide s.bandR l f) := by
  rcases h with rfl | ⟨i, φ, m, n, hf⟩
  · exact ⟨.zero, fun _ _ => rfl, UniformZ.const _, fun _ =>
      ⟨.zero, fun _ h => (h rfl).elim, fun _ _ => Hol.const 0⟩⟩
  have loom := m.loom e addr
  have loc := hf.centered e.plane loom.momentum
  have hy := m.chamber e addr
  refine ⟨⟨hf.profile, loc.sealed e hy⟩, loc.off e hy, ?_⟩
  have r := (margins s).n_pitch
  have span : SpanX s.pitchR (s.strip l i.y f) := fun _ hv =>
    (hf.span loom.momentum _ hv).mono (neg_le_neg (margins s).pitch.le)
  obtain ⟨u, wd⟩ := StripTheory.coarse e.valid (or_iff_not_imp_left.mpr (e.audible addr))
    hf.profile (e.reach hy) span ((hf.fabric.coarse loom).mono r r)
  exact ⟨u.mono' (by eprice [s.weight_pos]), fun hl => wd (e.audible addr hl)⟩

/-! ## Stability -/

theorem radial (h : Extra s w c l a f) (e : Env s w c) : Extra s w c l a (rad f) := by
  rcases h with rfl | ⟨i, φ, m, n, hf⟩
  · exact .inl (funext fun _ => smul_zero _)
  exact m.extra n (hf.radial e.plane (stride e))

theorem angular (h : Extra s w c l a f) (e : Env s w c)
    {b : K → KC} (hb : UniformZ w b) (per : CircuitPeriodic b) :
    Extra s w c l a (ang b f) := by
  rcases h with rfl | ⟨i, φ, m, n, hf⟩
  · exact .inl (funext fun _ => mul_zero _)
  exact m.extra n (hf.angular (stride e) hb per)

variable [StripTheory]

theorem shift [ElemTheory]
    (e : Env s w c) (addr : Addr s c l a)
    (h : Extra s w c l a f) (sh : Shift s l k) :
    Extra s w c k a (retime l k f) := by
  rcases h with rfl | ⟨i, φ, m, n, hf⟩
  · exact .inl (funext fun _ => mul_zero _)
  exact m.extra (near_shift addr n sh) (hf.retimed e.plane (stride e) sh.charge
    ((sh.transverse.mul (e.reach (m.chamber e addr))).mono (by eprice [e.pos, s.weight_pos]))
    (sh.twist.mono (neg_nonpos.mpr e.pos.le)))

variable [LegTheory] [PlaneTheory] [ArcTheory]

theorem deriv [TransferTheory] [FilterTheory] [ElemTheory]
    (e : Env s w c) (addr : Addr s c l a)
    (h : Extra s w c l a f) (d) :
    Extra s w c l a (Cal.D d f) := by
  rcases h with rfl | ⟨i, φ, m, n, hf⟩
  · exact .inl (D_zero d)
  exact m.extra n (hf.deriv e.plane (m.loom e addr) d)

theorem mul [IntegrationTheory]
    (e : Env s w c) (addr : Addr s c l a) (base : Tiny c k)
    (meet : Meet k l) (hf : Safety s w k .base f) (hg : Extra s w c l a g) :
    Extra s w c (k + l) a (f * g) := by
  rcases hg with rfl | ⟨i, φ, m, n, hg⟩
  · exact .inl (mul_zero _)
  by_cases hz : f * g=0
  · exact .inl hz
  have loom := m.loom e addr
  obtain ⟨slow, n'⟩ := slow_base e meet base hf (m.chamber e addr) n
    (hg.centered e.plane loom.momentum) hz
  exact m.extra n' (hg.prod_slow loom slow.profile slow.width)

/-! ## Pairings -/

theorem moment_safe [IntegrationTheory]
    (e : Env s w c) (addr : Addr s c l a)
    (hf : Extra s w c l a f) (hg : Safety s w (-l) a.opp g) :
    Narrow w (f * g) := by
  rcases hf with rfl | ⟨i, φ, m, n, hf⟩
  · rw [zero_mul]; exact .zero
  have loom := m.loom e addr
  cases m with
  | radial hi hr =>
    have slow := slow_pair e (Tiny.neg addr) (e.chamber hi) n.neg hg
    have h := hf.prod_slow loom slow.profile slow.width
    rw [neg_add_cancel] at h
    rw [mul_comm]
    exact h.narrow e.plane
  | mixed =>
    have hard := q_nonzero (Mix.charge addr).ne_zero
    rw [safety_mix (neg_ne_zero.mpr hard) (by trivial)] at hg
    rw [hg, mul_zero]
    exact .zero

theorem pairing [OscTheory] [ElemTheory]
    (e : Env s w c) (addr : Addr s c l a)
    (hf : Extra s w c l a f) (hg : Extra s w c (-l) a.opp g) :
    Narrow w (f * g) := by
  rcases hf with rfl | ⟨i, φ, m, n, hf⟩
  · rw [zero_mul]; exact .zero
  rcases hg with rfl | ⟨j, χ, m', n', hg⟩
  · rw [mul_zero]; exact .zero
  by_cases hz : f * g=0
  · rw [hz]; exact .zero
  cases m with
  | radial hi hr =>
    cases m' with
    | radial hj ht =>
      by_cases he : i=j
      · subst j
        exact hf.beat_same e.plane hg
      have pitch := (hf.centered e.plane (family_momentum e hi)).meet e.plane
        (hg.centered e.plane (family_momentum e hj)) hz
      rcases e.nest hi hj he pitch with h | h
      · exact hf.beat_nested (pair e hi hj pitch.sub_symm h) (tiny_q addr) hr ht hg
      · rw [mul_comm]
        exact hg.beat_nested (pair e hj hi pitch h) (tiny_q addr).neg ht hr (by rwa [neg_neg])
  | mixed hr ht =>
    cases m' with
    | mixed hr' ht' =>
      exact hf.mixed (duo e addr) hr ht hr' ht' hg

/-! ## The equations -/

variable [IntegrationTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem primitive
    (e : Env s w c) (addr : Addr s c 0 a) (hf : Extra s w c 0 a f) :
    ∃ u, Extra s w c 0 a u ∧ Trail s w w (f - Cal.D 2 u) := by
  rcases hf with rfl | ⟨i, φ, m, n, hf⟩
  · exact ⟨0, .zero, by rw [D_zero, sub_zero]; exact .zero⟩
  cases m with
  | mixed => exact (q_nonzero (Mix.charge addr).ne_zero rfl).elim
  | radial hi hr =>
    have d := drum e hi hr
    obtain ⟨u, hu, width⟩ := hf.primitive e.plane d
    have err := hf.sub (hu.deriv e.plane d.loom 2)
    exact ⟨u, (Motif.radial hi hr).extra n hu,
      trail e (e.chamber hi) err.profile (err.span d.momentum) width⟩

theorem step [GenericAPI.BoundTheory]
    (e : Env s w c) (addr : Addr s c l a)
    {σ : K} (hσ : Finger σ) (hl : l ≠ 0)
    (hf : Extra s w c l a f) {p} (price : Price p f) :
    ∃ u g, Extra s w c l a u ∧ Extra s w c l a g ∧ Price (p + w / 2) g ∧
      Safety s w l a (s.osc l σ u - (f + g)) := by
  rcases hf with rfl | ⟨i, φ, m, n, hf⟩
  · exact ⟨0, 0, .zero, .zero, .zero, by
      rw [osc_zero, add_zero, sub_zero]
      exact safety_linear.zero⟩
  have ex {u} := m.extra (f := u) n
  cases m with
  | mixed hr ht =>
    obtain ⟨u, g, hu, hg, cost, eq⟩ := hf.bright e.plane (bright e addr hr ht) hσ.price price
    exact ⟨u, g, ex hu, ex hg, cost, by rw [eq]; exact safety_linear.zero⟩
  | radial hi hr =>
    have d := drum e hi hr
    have q := tiny_q addr
    have b : Price 0 (l.b - i.y * l.q) := by
      rw [tilt_eq (addr.q hl)]
      exact pmul (near_price n hl) q
    obtain ⟨u, g, hu, hg, cost, err, width⟩ := hf.drum e.plane d q b hσ.price price
    exact ⟨u, g, ex hu, ex hg, cost, safe_pair e addr (e.chamber hi) n err.profile
      (err.span d.momentum) width⟩

end Extra

theorem sheets [StripTheory] [LegTheory] [PlaneTheory] [ArcTheory] [ElemTheory]
    [OscTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericAPI.BoundTheory]
    (e : Env s w c) (addr : Addr s c l a) :
    SheetLaws s w c (Extra s w c) l a where
  jar hf := (hf.coarse e addr).1
  off hf := (hf.coarse e addr).2.1
  soft _ hf := (hf.coarse e addr).2.2.1
  wide hl hf := (hf.coarse e addr).2.2.2 hl
  radial hf := hf.radial e
  angular hf := hf.angular e
  deriv := Extra.deriv e addr
  shift hf _ _ := Extra.shift e addr hf
  mul base _ := Extra.mul e addr base
  moment_safe := Extra.moment_safe e addr
  moment := Extra.pairing e addr
  primitive := by rintro f rfl; exact Extra.primitive e addr
  osc_step hs hl hf hp := Extra.step e addr hs hl hf hp

/-! ## Multiplying single costly sectors -/

abbrev Leaf (s : Stage) (w : ℝ) (u : Stamp) :=
  u.2.Sheet s.toPlane w (tone u)

abbrev Curl (s : Stage) (w : ℝ) (u : Stamp) :=
  u.2.Bend s.toPlane w s.bandN (tone u)

/-- Piece in the decomposition of a single costly sector. -/
inductive Part (s : Stage) (w : ℝ) (u : Stamp) (l : Label) (f : Scalar) : Prop
  | leaf {r : K} (hr : Finger r) (hf : Leaf s w u l r f)
  | curl (hf : Curl s w u l f)

theorem parts [LegTheory] (e : Env s w c) (h : Like s c l u 1)
    (hf : Safety s w l (.one u) f)
    {goal : Scalar → Prop}
    (part : ∀ f, Part s w u l f → goal f)
    (add : ∀ f g, goal f → goal g → goal (f + g)) :
    goal f := by
  obtain ⟨p, wnd⟩ := hf.hard (q_nonzero h.charge.ne_zero)
  have q : Price 0 (l.q - tone u * u.2.q) := by simpa only [one_mul, tone, Stamp.q] using h.close
  obtain ⟨_, _, _, a, b, d, rfl⟩ := LegTheory.solo e.plane (e.large h.family) e.pos (stride e).room
    (finger u) q h.pitch p wnd
  exact add _ _ (add _ _ (part _ (.leaf .pos a)) (part _ (.leaf .neg_unit b))) (part _ (.curl d))

theorem parts_mul [LegTheory] (e : Env s w c) (a₁ : Like s c k u 1) (a₂ : Like s c l v 1)
    (hf : Safety s w k (.one u) f) (hg : Safety s w l (.one v) g)
    {A B : Scalar → Prop}
    (one : ∀ f g, Part s w u k f → Part s w v l g → A (f * g) ∨ B (f * g)) :
    blend A B (f * g) := by
  refine parts e a₁ hf (goal := fun f => blend A B (f * g)) (fun f h => ?_) ?_
  · exact parts e a₂ hg (goal := fun g => blend A B (f * g))
      (fun _ h' => Submodule.subset_span (one _ _ h h'))
      (fun _ _ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
  · exact fun _ _ h₁ h₂ => by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂

abbrev StringPart (s : Stage) (w : ℝ) (u : Stamp) (r : K) :=
  Sheet s w u.2 (saw s.toPlane w u u.2.y r)

theorem Leaf.back_width (hf : Leaf s w u l r f) :
    Width2 w w (back (saw s.toPlane w u u.2.y r) (s.strip l u.2.y f)) :=
  hf.width _ (by rw [sub_self]; exact .zero)

theorem Leaf.as_patch (e : Env s w c) (hf : Leaf s w u l r f) :
    StringPart s w u r l f where
  profile := hf.profile
  fabric := ⟨Allowed.supp e.plane hf.allowed, hf.back_width.mono (stride e).fine le_rfl⟩

theorem Curl.allowed (hf : Curl s w u l f) : Allowed s.toPlane w u.2 f :=
  fun _ hx => .inr (hf.turn _ hx)

theorem Curl.as_patch (e : Env s w c) (hf : Curl s w u l f) (hr : Finger r) :
    StringPart s w u r l f where
  profile := hf.profile
  fabric := ⟨hf.allowed.supp e.plane, hf.width _ hr.price⟩

theorem Part.allowed (hf : Part s w u l f) : Allowed s.toPlane w u.2 f := by
  cases hf with
  | leaf _ h => exact h.allowed
  | curl h => exact h.allowed

theorem Part.as_patch (e : Env s w c) (hf : Part s w u l f) :
    ∃ r, Finger r ∧ StringPart s w u r l f := by
  cases hf with
  | leaf hr h => exact ⟨_, hr, h.as_patch e⟩
  | curl h => exact ⟨_, .pos, h.as_patch e .pos⟩

theorem part_mix [LegTheory]
    (e : Env s w c) (h : Mix s c (k + l) u v)
    (hf : Part s w u k f) (hg : Part s w v l g) :
    Extra s w c (k + l) (.mix u v) (f * g) := by
  have d := duo e h
  cases hg with
  | leaf ht hg =>
    obtain ⟨_, hr, p⟩ := hf.as_patch e
    exact (Motif.mixed hr ht).extra (.inr h.pitch₁)
      (p.prod hg.profile ((hg.width _ d.pitch).mono d.fine le_rfl))
  | curl hg =>
    -- No outer turn on the inner support.
    refine .inl (funext fun X => ?_)
    by_contra hn
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hn
    have no := (d.landing (v := (s.xiCoord u.2.y X, X 3)) (hf.allowed X a)).2
    rw [coord_change] at no
    exact no (hg.turn X b)

theorem Part.alternative (e : Env s w c) (hf : Part s w u k f) (hg : Part s w v l g) :
    (∃ r, Leaf s w u k r f ∧ Leaf s w v l r g) ∨
    (∃ r, Finger r ∧ StringPart s w u r k f ∧ StringPart s w v (-r) l g) := by
  cases hf with
  | curl hf =>
    obtain ⟨r, hr, hg⟩ := hg.as_patch e
    exact .inr ⟨-r, hr.neg, hf.as_patch e hr.neg, by rwa [neg_neg]⟩
  | leaf hr hf =>
    cases hg with
    | curl hg => exact .inr ⟨_, hr, hf.as_patch e, hg.as_patch e hr.neg⟩
    | leaf ht hg =>
      rcases hr.either ht with rfl|rfl
      · exact .inl ⟨_, hf, hg⟩
      · exact .inr ⟨_, hr, hf.as_patch e, hg.as_patch e⟩

theorem cancelled_width (hf : Leaf s w u k r f) (hg : Leaf s w u.opp l r g) :
    Width2 w w (s.strip (k + l) u.2.y (f * g)) := by
  have e0 (g : Strip) : back 0 g = g := funext fun v => by simp [back]
  rw [← e0 (s.strip _ _ _), Plane.strip_mul, ← beat_zero w u.2, ← interval_zero u r,
    ← response_here s.toPlane, back_mul]
  exact hf.back_width.mul hg.back_width

theorem part_two [LegTheory] [PlaneTheory] [ArcTheory] [IntegrationTheory]
    (e : Env s w c) (family : c.family u.2) (h : Tiny c (k + l)) (n : Near (k + l) u.2.y)
    (hf : Part s w u k f) (hg : Part s w u.opp l g) :
    Safety s w (k + l) .two (f * g) ∨ Extra s w c (k + l) .two (f * g) := by
  rcases hf.alternative e hg with ⟨r, hf, hg⟩ | ⟨r, hr, hf, hg⟩
  · have prod := (hf.as_patch e).prod hg.profile (hg.as_patch e).fabric.width
    exact .inl (safe_pair e h (e.chamber family) n prod.profile
      (prod.span (family_momentum e family)) (cancelled_width hf hg))
  · refine .inr ((Motif.radial family (opposite u hr rfl)).extra n ?_)
    rw [← response_here s.toPlane]
    exact hf.prod hg.profile hg.fabric.width

/-! ## Assembly -/

variable [StripTheory] [LegTheory] [PlaneTheory] [ArcTheory] [ElemTheory]
  [OscTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory]

theorem extra_laws (e : Env s w c) :
    ExtraLaws s w c (Extra s w c) where
  sheets addr _ := sheets e addr
  mix a₁ a₂ h _ hf hg := parts_mul e a₁ a₂ hf hg fun _ _ pf pg =>
    .inr (part_mix e h pf pg)
  two {k l u} _ _ a₁ a₂ h m hf hg := by
    have near : Near (k + l) u.2.y := meet_add m (q_nonzero (Like.charge a₁).ne_zero)
      ((Like.pitch a₁).mono (margins s).n.le)
    exact parts_mul e a₁ a₂ hf hg fun _ _ => part_two e (Like.family a₁) h near

omit [Zoom] [Request] [Design] [Forecast] in
public theorem makeExtraTheory : ExtraTheory where
  laws e := ⟨_, extra_laws e⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.Fiddle.makeExtraTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Fiddle

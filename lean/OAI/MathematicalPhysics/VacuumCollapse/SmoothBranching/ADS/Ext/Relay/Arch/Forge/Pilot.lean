module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.CoreMeridian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Meridian calculus and renders

Pilot file for the meridian analysis (`Arch.Core.Meridian`).
See ADS rgeo, *Shooting with clearance*.

Here we reduce to numerical tests for steering.

* Chord and mean-value tools for bounding variations.
* The joint contraction for placing an arch (with tests
  `Helm` at center and through a box). We use turn data
  rather than launching from an endpoint, fix **one** of
  the turn parameters, and solve also for travel times.
  Hitting is exact in K. Here: fixed point and calculus
  part. E.g., this file's `Helm.shoots` works as soon as
  we have those numerical tests.
* The hook, by a second fixed-point problem in affine time
  on descent (with tests `Reel`). Implicit analytic dependence
  allows a uniform width. Here: fixed point and calculus.
  See `Reel.point`, `Reel.hol` and `Reel.curve`.
* Both solves render: `Estimate.etch`.
  In both cases we have strict contraction (in fact with
  very comfortable margin). We also have strict domain
  inclusion, so we can use the fixed point renderer based
  on a guard (buffer), not needing price contraction or even price
  convergence of iterates. Only the actual models on our
  window are needed for that.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Attributes

section

open Ultra ZoomCalc Geod Set
open ZoomCalc.Cart (size)

/-! ## Meridian calculus

For the estimates in thin beams we'll compare along segments
in initial parameters, or in affine time. We'd like to use ordinary
mean values. The way around order incompleteness is to have
liftability not only of main quantities (e.g. positions) but
of their derivatives as well. Here we arrange that and
some conveniences for taking means.
-/

namespace Meridian

variable [Zoom]

/-- A track allowing mean values, with velocity. -/
structure Trail {A R : Type} [Sub A] [SMul K A] [Prices A] [Reps A R]
    (I : Set K) (f v : K → A) : Prop where
  lifts : LiftsOn f I
  speed {t} : t ∈ I → HasDifZ f t 1 (v t)

namespace Trail

variable {I : Set K}

section
variable {A B R S : Type} [Sub A] [SMul K A] [Prices A] [Reps A R]
  [Sub B] [SMul K B] [Prices B] [Reps B S]

theorem velocity {f u v : K → A} (p : Trail I f u) (h : ∀ t ∈ I, u t = v t) :
    Trail I f v :=
  ⟨p.lifts, fun ht => (h _ ht) ▸ p.speed ht⟩

theorem pair {f u : K → A} {g v : K → B} (p : Trail I f u) (q : Trail I g v) :
    Trail I (fun t => (f t, g t)) (fun t => (u t, v t)) :=
  ⟨p.lifts.pair q.lifts, fun ht => (p.speed ht).pair (q.speed ht)⟩

theorem fst {f v : K → A × B} (p : Trail I f v) :
    Trail I (fun t => (f t).1) (fun t => (v t).1) :=
  ⟨p.lifts.fst, fun ht => (p.speed ht).fst⟩

theorem snd {f v : K → A × B} (p : Trail I f v) :
    Trail I (fun t => (f t).2) (fun t => (v t).2) :=
  ⟨p.lifts.snd, fun ht => (p.speed ht).snd⟩

end

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem id : Trail I (fun t => t) (fun _ => 1) := ⟨.id, fun _ => .id⟩

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem const (c : A) : Trail I (fun _ => c) (fun _ => 0) := ⟨.const _, fun _ => .const _⟩

theorem affine (a b : A) : Trail I (fun t => a + t • b) (fun _ => b) :=
  ⟨.add (.const _) (.smul .id (.const _)), fun _ =>
    ((HasDifZ.const _).add (HasDifZ.id.smul (.const _))).congr_value (by simp)⟩

theorem sub {f u g v : K → A} (p : Trail I f u) (q : Trail I g v) :
    Trail I (fun t => f t - g t) (fun t => u t - v t) :=
  ⟨p.lifts.sub q.lifts, fun ht => (p.speed ht).sub (q.speed ht)⟩

/-- Fixed projection, e.g. for separating the ascending and
descending sides of the arch. -/
theorem project {f v : K → Spot K} (p : Trail I f v) (c : K) :
    Trail I (fun t => (f t).2 - c * (f t).1) (fun t => (v t).2 - c * (v t).1) :=
  p.snd.sub ⟨.mul (.const _) p.fst.lifts,
    fun ht => ((HasDifZ.const c).mul (p.fst.speed ht)).congr_value (by simp)⟩

/-- Oriented area. -/
theorem area {f u g v : K → Spot K} (p : Trail I f u) (q : Trail I g v) :
    Trail I (fun t => cross (f t) (g t))
      (fun t => cross (u t) (g t) + cross (f t) (v t)) :=
  ⟨.sub (.mul p.snd.lifts q.fst.lifts) (.mul p.fst.lifts q.snd.lifts), fun ht =>
   (((p.snd.speed ht).mul (q.fst.speed ht)).sub
     ((p.fst.speed ht).mul (q.snd.speed ht))).congr_value (by unfold cross; ring)⟩

variable [IntegrationTheory]

theorem mvt {f v : K → K} (p : Trail I f v) {a b} (h : uIcc a b ⊆ I) :
    ∃ t ∈ uIcc a b, f b - f a = v t * (b-a) := by
  rcases lt_trichotomy a b with l|e|l
  · rw [uIcc_of_le l.le] at h ⊢
    obtain ⟨_,m,e⟩ := mean_valueZ l (p.lifts.mono h)
      (fun _ ht => p.speed (h (Ioo_subset_Icc_self ht)))
    exact ⟨_, Ioo_subset_Icc_self m, e⟩
  · exact ⟨a,left_mem_uIcc,by rw [e, sub_self, sub_self, mul_zero]⟩
  · rw [uIcc_of_ge l.le] at h ⊢
    obtain ⟨_,m,e⟩ := mean_valueZ l (p.lifts.mono h)
      (fun _ ht => p.speed (h (Ioo_subset_Icc_self ht)))
    exact ⟨_, Ioo_subset_Icc_self m, by rw [← neg_sub a b, mul_neg, ← e, neg_sub]⟩

theorem between {f v : K → K} {l r a b}
    (p : Trail (Icc l r) f v) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    ∃ t ∈ Icc l r, t ∈ uIcc a b ∧ f b - f a = v t * (b-a) :=
  have h := uIcc_subset_Icc ha hb
  let ⟨_,m,e⟩ := p.mvt h
  ⟨_,h m,m,e⟩

theorem unit {f v : K → K} (p : Trail (Icc 0 1) f v) :
    ∃ t ∈ Icc (0 : K) 1, f 1 - f 0 = v t := by
  simpa only [uIcc_of_le zero_le_one, sub_zero, mul_one] using
    p.mvt (a := 0) (b := 1) (by rw [uIcc_of_le zero_le_one])

theorem size_unit [GenericTheory] {f v : K → A} (p : Trail (Icc 0 1) f v) {C}
    (h : ∀ t ∈ Icc 0 1, size (v t) ≤ C) :
    size (f 1 - f 0) ≤ C := by
  refine Cart.size_le_iff.mpr ⟨(Cart.size_nonneg _).trans (h 0 ⟨le_rfl,zero_le_one⟩), fun i => ?_⟩
  have g : Trail (Icc 0 1) (fun t => Cart.coord (f t) i) (fun t => Cart.coord (v t) i) :=
    ⟨p.lifts.coord.apply i, fun ht => ((p.speed ht).linear Cart.coord.toLinearMap).apply i⟩
  obtain ⟨_,m,e⟩ := g.unit
  rw [map_sub, Pi.sub_apply, e]
  exact (Cart.size_le_iff.mp (h _ m)).2 i

end Trail

/-- Regularity used on the window itself. -/
structure Ready (f : Forge K) (F : ShotPt K → Spot K) : Prop where
  lifts : LiftsOn F f.window
  hol {x} : x ∈ f.window → HolAt F x

abbrev interval := Icc (-1.6 : K) 1.6

theorem inside {f : Forge K} {p t} (hp : p ∈ f.turns) (ht : t ∈ interval) :
    (p,t) ∈ f.window :=
  ⟨hp,abs_le.mpr ht⟩

end Meridian

open Meridian

variable [Zoom] [Request] [Design] [Block]
variable {f : Forge K} {dw : ℝ} {F : ShotPt K → Spot K}

theorem subset_room : f.window ⊆ f.room dw := fun z hz => ⟨z,hz,mem_disc_self⟩

theorem Smooth.ready (s : f.Smooth dw F) : Ready f F where
  lifts := s.lifts.mono subset_room
  hol hx := (s.coin hx).hol

/-- Turn derivatives and time derivatives also allow mean values.
In particular we can integrate bounds on their velocities. -/
theorem Smooth.grad [ArcTheory] [TransferTheory] [FilterTheory]
    (s : f.Smooth dw F) (u) : Ready f (fun y => difZ F y u) where
  lifts := .difZ_family (a := id) (v := fun _ => u)
    (s.lifts.comp LiftsOn.id.snd fun z hz => ⟨z.1,hz⟩) (fun _ hx => s.hol hx) .id (.const _)
  hol hx := (s.ready.hol hx).holAt_difZ_const u

section
omit [Request] [Design] [Block]

theorem Meridian.Ready.track [ArcTheory] (h : Ready f F)
    {I} {x v : K → ShotPt K} (p : Trail I x v) (m : MapsTo x I f.window) :
    Trail I (fun t => F (x t)) (fun t => difZ F (x t) (v t)) :=
  ⟨h.lifts.comp p.lifts m, fun ht => (p.speed ht).comp (h.hol (m ht))⟩

theorem Meridian.Ready.time [ArcTheory] (h : Ready f F) {p} (hp : p ∈ f.turns) :
    Trail interval (fun t => F (p,t)) (fun t => along F (p,t)) :=
  h.track (.pair (.const p) .id) (fun _ ht => inside hp ht)

end

section

variable [ArcTheory]

theorem Estimate.time (s : f.Estimate dw) {p} (hp : p ∈ f.turns) :
    Trail interval (f.spot p) (f.vector p) :=
  (s.point.ready.time hp).velocity fun _ ht => (s.shape (inside hp ht)).speed

/-- The mixed entry. -/
theorem Estimate.phase [TransferTheory] [FilterTheory] (s : f.Estimate dw)
    {p v} (hp : p ∈ f.turns) (hv : v ∈ f.steps) :
    Trail interval (fun t => pulse f.pointAt v (p,t)) (fun t => pulse f.vectorAt v (p,t)) :=
  ((s.point.grad (v,0)).time hp).velocity fun _ ht =>
    ((s.shape (inside hp ht)).shift hv).mixed

end

theorem Estimate.time_hol (s : f.Estimate dw) {p t} (m : (p,t) ∈ f.window) {r}
    (hr : fee dw 604 ≤ r) :
    Hol (f.spot p) (disc r t) := by
  have a : Hol (fun u => (p,u)) (disc r t) := (Hol.const p).pair Hol.id
  have b : MapsTo (fun u => (p,u)) (disc r t) (disc (fee dw 604) (p,t)) :=
    fun _ hu => disc_anti hr (by rw [disc_prod]; exact ⟨mem_disc_self,hu⟩)
  have c := (s.point.hol m).comp a b
  exact c

/-! ### Chords -/

namespace Meridian

section
omit [Request] [Design] [Block]

theorem abs_seg {x y t c r : K} (hx : |x-c| ≤ r) (hy : |y-c| ≤ r) (ht : t ∈ Icc 0 1) :
    |x + t*(y-x)-c| ≤ r := by
  rw [show x + t*(y-x)-c = (1-t)*(x-c)+t*(y-c) by ring]
  exact abs_le.mpr (convex_Icc (-r) r (abs_le.mp hx) (abs_le.mp hy)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))

theorem abs_seg₀ {x y t r : K} (hx : |x| ≤ r) (hy : |y| ≤ r) (ht : t ∈ Icc 0 1) :
    |x + t*(y-x)| ≤ r := by
  rw [← sub_zero (x + _)]
  exact abs_seg (by simpa only [sub_zero]) (by simpa only [sub_zero]) ht

theorem segment {x y} (hx : x ∈ f.window) (hy : y ∈ f.window) :
    MapsTo (fun t => x + t • (y-x)) (Icc (0:K) 1) f.window :=
  fun _ ht =>
    ⟨⟨abs_seg hx.1.1 hy.1.1 ht,
      abs_seg hx.1.2.1 hy.1.2.1 ht,
      abs_seg₀ hx.1.2.2 hy.1.2.2 ht⟩,
      abs_seg₀ hx.2 hy.2 ht⟩

end
end Meridian

namespace Smooth

variable [IntegrationTheory] [GenericTheory] [ArcTheory]
variable {x y z : ShotPt K}

theorem lip (s : f.Smooth dw F) (hx : x ∈ f.window) (hy : y ∈ f.window) :
    size (F y - F x) ≤ f.cap * size (y-x) := by
  have seg := Meridian.segment hx hy
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero] using
    (s.ready.track (.affine ..) seg).size_unit (fun _ ht => (s.coin (seg ht)).dif _)

variable [TransferTheory] [FilterTheory]

theorem grad_lip (s : f.Smooth dw F) (hx : x ∈ f.window) (hy : y ∈ f.window) (u) :
    size (difZ F y u - difZ F x u) ≤ f.cap * size (y-x) * size u := by
  have seg := Meridian.segment hx hy
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero] using
    ((s.grad u).track (.affine ..) seg).size_unit (fun _ ht => (s.coin (seg ht)).sec _ _)

/-- Compare even short chords using a common basepoint. -/
theorem chord (s : f.Smooth dw F) (hx : x ∈ f.window) (hy : y ∈ f.window) (hz : z ∈ f.window) :
    size (F y - F x - difZ F z (y-x)) ≤
      f.cap * (size (x-z) + size (y-x)) * size (y-x) := by
  have seg := Meridian.segment hx hy
  have m := (s.ready.track (.affine ..) seg).sub
    (Trail.affine (F x) (difZ F z (y-x)))
  have h := m.size_unit (C := f.cap * (size (x-z) + size (y-x)) * size (y-x))
    (fun t ht => (s.grad_lip hz (seg ht) _).trans (by
      apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (s.coin hx).nc
      rw [add_sub_right_comm]
      refine (Cart.size_add_le ..).trans (add_le_add le_rfl ?_)
      rw [Cart.size_smul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (Cart.size_nonneg _) ht.2))
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero, sub_self, sub_zero, sub_add_eq_sub_sub]
    using h

/-- Relative chord error after normalization. -/
theorem chord_rel (s : f.Smooth dw F)
    (hx : x ∈ f.window) (hy : y ∈ f.window) (hz : z ∈ f.window)
    {r : K} {b : Turn K} {a : K} (pos : 0 < r) (h : y-x = r • (b,a)) :
    size (r⁻¹ • (F y - F x) - (pulse F b z + a • along F z)) ≤
      f.cap * (size (x-z) + size (y-x)) * size (b,a) := by
  have u := s.ready.hol hz
  have d : difZ F z (y-x) = r • (pulse F b z + a • along F z) := by
    rw [h, u.difZ_dir_smul,
      show (b,a) = (b,0) + a • ((0,1) : ShotPt K) by exact Prod.ext (by simp) (by simp),
      u.difZ_dir_add, u.difZ_dir_smul]
    rfl
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos, ← Cart.size_smul, abs_of_pos pos]
  rw [smul_sub, smul_inv_smul₀ pos.ne', ← d, mul_left_comm r]
  rw [show r * size (b,a) = size (y-x) by rw [h, Cart.size_smul, abs_of_pos pos]]
  exact s.chord hx hy hz

end Smooth

/-! ## The dial as fixed point -/
namespace Meridian

section
omit [Request] [Design] [Block]

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [GenericTheory]

/-- Balls here are convex. -/
private theorem size_seg {x y c : A} {t r : K}
    (hx : size (x-c) ≤ r) (hy : size (y-c) ≤ r) (ht : t ∈ Icc 0 1) :
    size (x + t • (y-x) - c) ≤ r := by
  rw [show x + t • (y-x) - c = (1-t) • (x-c) + t • (y-c) by
    rw [sub_smul, one_smul, sub_add_eq_add_sub, smul_sub, smul_sub, smul_sub]
    abel]
  have u := sub_nonneg.mpr ht.2
  refine (Cart.size_add_le ..).trans ?_
  rw [Cart.size_smul, Cart.size_smul, abs_of_nonneg u, abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx u)
    (mul_le_mul_of_nonneg_left hy ht.1)).trans_eq (by rw [← add_mul, sub_add_cancel, one_mul])

variable [IntegrationTheory]
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

private theorem ball_lip {f : A → A} {c : A} {r k : K} {v : A → A → A}
    (l : LiftsOn f {x | size (x-c) ≤ r})
    (h : ∀ x, size (x-c) ≤ r → ∀ w, size w ≤ 1 →
      HasDifZ f x w (v x w) ∧ size (v x w) ≤ k) :
    SizeLip k f {x | size (x-c) ≤ r} := by
  intro y hy x hx
  obtain ⟨w,u,e⟩ := Coin.unit_vector (y-x)
  have m : Trail (Icc 0 1) (fun t => f (x+t • (y-x)))
      (fun t => size (y-x) • v (x+t • (y-x)) w) := by
    refine ⟨l.comp (.add (.const _) (.smul .id (.const _))) fun _ ht => size_seg hx hy ht, ?_⟩
    intro t ht
    have d := (h _ (size_seg hx hy ht) w u).1.dir_smul (size (y-x))
    rw [e] at d
    exact d.congr_line (.of_forall fun _ => by rw [smul_eq_mul, mul_one, add_smul, add_assoc])
  have hs := Cart.size_nonneg (y-x)
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero] using
    m.size_unit (C := k * size (y-x)) (fun _ ht => by
      rw [Cart.size_smul, abs_of_nonneg hs, mul_comm k]
      exact mul_le_mul_of_nonneg_left (h _ (size_seg hx hy ht) w u).2 hs)

end

section
omit [Request] [Design] [Block]

/-- Velocity of a sample on one side, in the given direction
(turn data and affine time). -/
def change (f : Forge K) (p : Turn K) (t : K) (u : Turn K) (a : K) : Spot K :=
  pulse f.pointAt u (p,t) + a • f.vector p t

def response (f : Forge K) (q w : Dial K) : Dial K :=
  w.fix
    (change f q.turn q.1.1 (0,w.2) w.1.1)
    (change f q.turn q.1.2 (0,w.2) w.1.2)

/-- Numerical tests for the joint solve. -/
structure Helm (f : Forge K) : Prop where
  sampleL {q} : q ∈ Dial.box → (q.turn,q.1.1) ∈ f.window
  sampleR {q} : q ∈ Dial.box → (q.turn,q.1.2) ∈ f.window
  residual : size (f.adjust .center - .center) ≤ 1e-11
  change {q} : q ∈ Dial.box → ∀ w, size w ≤ 1 → size (response f q w) ≤ 0.5

end

section
variable [ArcTheory]

theorem change_eq (s : f.Estimate dw) {p t} (h : (p,t) ∈ f.window) (u a) :
    difZ f.pointAt (p,t) (u,a) = change f p t u a := by
  have e : difZ f.pointAt (p,t) (0,1) = f.vector p t := (s.shape h).speed
  have hol := s.point.ready.hol h
  rw [show (u,a) = (u,0) + a • ((0,1) : ShotPt K) by exact Prod.ext (by simp) (by simp),
    hol.difZ_dir_add, hol.difZ_dir_smul, e]
  rfl

omit [ArcTheory] [Request] [Design] [Block] in
private theorem scale_dif {q w : Dial K} {a : Dial K → K} {u}
    (p : HasDifZ a q w u) (c : K) : HasDifZ (fun x => c * a x) q w (c * u) :=
  ((HasDifZ.const c).mul p).congr_value (by simp)

omit [ArcTheory] [Request] [Design] [Block] in
private theorem fix_dif {q w : Dial K} {a b : Dial K → Spot K} {u v}
    (l : HasDifZ a q w u) (r : HasDifZ b q w v) :
    HasDifZ (fun x => x.fix (a x) (b x)) q w (w.fix u v) :=
  HasDifZ.id.sub (.pair (.pair l.fst r.fst.neg)
    (.pair (scale_dif (l.snd.add r.snd) _) (scale_dif (r.snd.sub l.snd) _)))

theorem response_eq (s : f.Estimate dw) (h : Helm f) {q} (hq : q ∈ Dial.box) (w) :
    HasDifZ f.adjust q w (response f q w) := by
  have j : HasDifZ (fun z : Dial K => z) q w w := .id
  have d : HasDifZ Dial.turn q w (0,w.2) := .pair (.const _) j.snd
  have l₂ := (d.pair j.fst.fst).comp (s.point.ready.hol (h.sampleL hq))
  have r₂ := (d.pair j.fst.snd).comp (s.point.ready.hol (h.sampleR hq))
  have l := l₂.sub (HasDifZ.const f.up)
  have r := r₂.sub (HasDifZ.const f.down)
  have l' := l.congr_value ((sub_zero _).trans (change_eq s (h.sampleL hq) _ _))
  have r' := r.congr_value ((sub_zero _).trans (change_eq s (h.sampleR hq) _ _))
  exact fix_dif l' r'

end

/-! ### Raw recipe -/

section
omit [Request] [Design] [Block]

def turn (q : Dial ℝ) := q.turnWith (pitchWith Real.sqrt 0.08)

def adjustRaw (x y : Spot ℝ) (G : ShotPt ℝ → Spot ℝ) (q : Dial ℝ) : Dial ℝ :=
  q.fix (G (turn q, q.1.1) - x) (G (turn q, q.1.2) - y)

def dialRaw (x y : Spot ℝ) (G : ShotPt ℝ → Spot ℝ) : Dial ℝ :=
  Render.fixed (adjustRaw x y G) Dial.center

theorem map_decimal (n : ℕ) (b : Bool) (m : ℕ) :
    K.real (OfScientific.ofScientific n b m) = OfScientific.ofScientific n b m :=
  map_nnratCast K.real (OfScientific.ofScientific n b m)

theorem decimal {n : ℕ} {b : Bool} {m : ℕ} :
    Reads (OfScientific.ofScientific n b m : K)
      (fun [UIdx] => OfScientific.ofScientific n b m) := by
  rw [← map_decimal]; exact Reads.real _

theorem center_reads : Reads (Dial.center : Dial K) (fun [UIdx] => Dial.center) :=
  .pair (.pair decimal.neg decimal) (.pair decimal .zero)

theorem turn_reads {q : Dial K} {p : Hy (Dial ℝ)} (h : Reads q p) :
    Reads q.turn (turn p) :=
  .pair (.sqrt (Reads.one.sub (decimal.pow 2))) h.snd

theorem adjust_model (h : Helm f)
    {x y : Hy (Spot ℝ)} (hx : Reads f.up x) (hy : Reads f.down y)
    {G : Hy (ShotPt ℝ → Spot ℝ)} (g : ModelsOn f.pointAt G f.window) :
    ModelsOn f.adjust (adjustRaw x y G) Dial.box := by
  intro q hq p hp
  have l := (g (h.sampleL hq) ((turn_reads hp).pair hp.fst.fst)).sub hx
  have r := (g (h.sampleR hq) ((turn_reads hp).pair hp.fst.snd)).sub hy
  exact hp.sub (.pair (.pair l.fst r.fst.neg)
    (.pair (decimal.mul (l.snd.add r.snd)) (decimal.mul (r.snd.sub l.snd))))

end

namespace Helm

variable (h : Helm f) (s : f.Estimate dw)
include h s

theorem lifts : LiftsOn f.adjust Dial.box :=
  (adjust_model h (.rep _) (.rep _) s.point.ready.lifts.models).lifts

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem lip : SizeLip 0.5 f.adjust Dial.box :=
  ball_lip (h.lifts s) fun _ hq w hw => ⟨response_eq s h hq w, h.change hq w hw⟩

theorem shrinks : ShrinksZ f.adjust Dial.box :=
  (h.lip s).shrinks (by norm_num)

omit h s [Request] [Design] [Block] [IntegrationTheory] [ArcTheory] in
theorem center : (Dial.center : Dial K) ∈ Dial.box := by
  show size _ ≤ _
  rw [sub_self, Cart.size_zero]; norm_num

theorem guard : GuardZ (f.adjust '' Dial.box) Dial.box := by
  refine (GuardZ.ball (Dial.center : Dial K) 1e-9).mono_left ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_ofPred]
  rw [← sub_add_sub_cancel (f.adjust x) (f.adjust .center) .center]
  refine (Cart.size_add_le ..).trans_lt ((add_le_add ((h.lip s).bound hx center)
    h.residual).trans_lt ?_)
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) le_rfl)
    (by norm_num)

theorem solved : f.dial ∈ Dial.box ∧ f.adjust f.dial = f.dial := by
  rw [dial_def]
  exact (h.shrinks s).spec_guard ⟨_,center⟩ (h.guard s) (h.lifts s)

omit h s [Request] [Design] [Block] [IntegrationTheory] [ArcTheory] [GenericTheory] in
private theorem fix_eq {x y a b : Spot K} {q : Dial K} (e : q.fix (x-a) (y-b) = q) :
    x = a ∧ y = b := by
  have m := sub_eq_self.mp e
  have u : x.1 - a.1 = 0 := congrArg (·.1.1) m
  have v : -(y.1 - b.1) = 0 := congrArg (·.1.2) m
  have z : 0.2*((x.2-a.2)+(y.2-b.2)) = 0 := congrArg (·.2.1) m
  have w : 0.2*((y.2-b.2)-(x.2-a.2)) = 0 := congrArg (·.2.2) m
  exact ⟨Prod.ext (sub_eq_zero.mp u) (by linarith only [z,w]),
    Prod.ext (sub_eq_zero.mp (neg_eq_zero.mp v)) (by linarith only [z,w])⟩

theorem shoots : f.dial ∈ Dial.box ∧
    f.spot f.core f.dial.1.1 = f.up ∧ f.spot f.core f.dial.1.2 = f.down :=
  ⟨(h.solved s).1, fix_eq (q := f.dial) (h.solved s).2⟩

theorem core : f.core ∈ f.turns := (h.sampleL (h.solved s).1).1

theorem dial_reads {x y : Hy (Spot ℝ)} (hx : Reads f.up x) (hy : Reads f.down y)
    {G : Hy (ShotPt ℝ → Spot ℝ)} (g : ModelsOn f.pointAt G f.window) :
    Reads f.dial (dialRaw x y G) := by
  rw [dial_def]
  exact (h.shrinks s).render (h.guard s) (adjust_model h hx hy g) center center_reads

end Helm

/-! ## Reading the hook

Second (simpler) fixed point. We need analytic dependence on
the input latitude, including an estimate on the whole width
of analyticity. Use the same weak contraction on discs.
-/

section
omit [Request] [Design] [Block]

abbrev mouth := Icc (0.5 : K) 1.4

abbrev latitudes := Icc (0.30 : K) 0.98

abbrev buffer := Icc (0.29 : K) 0.99

def reel (f : Forge K) (y t : K) : K := t + (f.Y f.core t - K.sin y)

def readout (f : Forge K) (y : K) : K := fixedZ (reel f y) mouth

def reelRaw (G : ShotPt ℝ → Spot ℝ) (p : Turn ℝ) (y t : ℝ) :=
  t + ((G (p,t)).1 - Real.sin y)

def hookRaw (G : ShotPt ℝ → Spot ℝ) (p : Turn ℝ) (y : ℝ) :=
  (G (p, Render.fixed (reelRaw G p y) 1)).2

/-- End and velocity tests for solving on the mouth. -/
structure Reel (f : Forge K) : Prop where
  core : f.core ∈ f.turns
  end_lo {y} : y ∈ buffer → 0.51 ≤ reel f y 0.5
  end_hi {y} : y ∈ buffer → reel f y 1.4 ≤ 1.39
  slope {t} : t ∈ mouth → 1 + f.Y' f.core t ∈ Icc 0 0.6

end

namespace Reel

section
omit [Request] [Design] [Block]

theorem time_range : mouth ⊆ interval := Icc_subset_Icc (by norm_num) (by norm_num)

theorem angle_range : latitudes ⊆ buffer := Icc_subset_Icc (by norm_num) (by norm_num)

theorem one : (1 : K) ∈ mouth := ⟨by norm_num,by norm_num⟩

private theorem disc_range {r : ℝ} (hr : 0 ≤ r)
    {a b x : K} (hx : x ∈ Icc (a + 0.01) (b - 0.01)) :
    disc r x ⊆ Icc a b := by
  have low := (ExactPrice.real (show (0.01 : ℝ) ≠ 0 by norm_num)).low
  rw [map_decimal] at low
  intro y hy
  have t := (mem_disc.mp hy).abs_lt (low.mono hr)
  rw [abs_of_pos (show (0:K) < 0.01 by norm_num)] at t
  exact ⟨by linarith only [hx.1,(abs_lt.mp t).1],by linarith only [hx.2,(abs_lt.mp t).2]⟩

theorem sample (h : Reel f) {t} (ht : t ∈ mouth) : (f.core,t) ∈ f.window :=
  inside h.core (time_range ht)

end

variable (h : Reel f) [ArcTheory] (s : f.Estimate dw)
include h s

theorem trail (y) :
    Trail interval (reel f y) (fun t => 1 + f.Y' f.core t) := by
  have m := (s.time h.core).fst.sub (Trail.const (K.sin y))
  exact ⟨LiftsOn.id.add m.lifts, fun ht =>
    (HasDifZ.id.add (m.speed ht)).congr_value (by rw [sub_zero]; rfl)⟩

variable [IntegrationTheory]

theorem mvt (y) {a b} (ha : a ∈ mouth) (hb : b ∈ mouth) :
    ∃ k ∈ Icc (0:K) 0.6, reel f y b - reel f y a = k * (b-a) :=
  have m := uIcc_subset_Icc ha hb
  let ⟨_,ht,e⟩ := (h.trail s y).mvt (m.trans time_range)
  ⟨_,h.slope (m ht),e⟩

theorem mono (y) : MonotoneOn (reel f y) mouth :=
  fun _ ha _ hb hab =>
    let ⟨_,m,e⟩ := h.mvt s y ha hb
    sub_nonneg.mp (e.symm ▸ mul_nonneg m.1 (sub_nonneg.mpr hab))

theorem image {y} (hy : y ∈ buffer) {t} (ht : t ∈ mouth) :
    reel f y t ∈ Icc 0.51 1.39 :=
  ⟨(h.end_lo hy).trans (h.mono s y ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1),
    (h.mono s y ht ⟨ht.1.trans ht.2,le_rfl⟩ ht.2).trans (h.end_hi hy)⟩

variable [GenericTheory]

theorem lip (y) : SizeLip 0.6 (reel f y) mouth := by
  intro _ hb _ ha
  obtain ⟨_,m,e⟩ := h.mvt s y ha hb
  rw [Cart.size_k, e, abs_mul, abs_of_nonneg m.1, Cart.size_k]
  exact mul_le_mul_of_nonneg_right m.2 (abs_nonneg _)

theorem shrinks (y) : ShrinksZ (reel f y) mouth := (h.lip s y).shrinks (by norm_num)

omit h s [Request] [Design] [Block] [ArcTheory] [IntegrationTheory] in
private theorem guard_box : GuardZ (Icc (0.51 : K) 1.39) mouth := by
  refine ((GuardZ.ball (0.95 : K) 0.45).mono_left ?_).mono_right ?_
  · intro _ hx
    rw [mem_ofPred, Cart.size_k, abs_lt]
    constructor <;> linarith only [hx.1,hx.2]
  · intro _ hx
    rw [mem_ofPred, Cart.size_k, abs_le] at hx
    constructor <;> linarith only [hx.1,hx.2]

variable {y : K}

theorem guard (hy : y ∈ buffer) : GuardZ (reel f y '' mouth) mouth :=
  guard_box.mono_left (image_subset_iff.mpr fun _ ht => h.image s hy ht)

theorem solves (hy : y ∈ buffer) :
    readout f y ∈ mouth ∧ reel f y (readout f y) = readout f y :=
  (h.shrinks s y).spec_guard ⟨_,one⟩ (h.guard s hy) ((h.trail s y).lifts.mono time_range)

theorem point (hy : y ∈ buffer) : f.spot f.core (readout f y) = (K.sin y, f.hook y) :=
  Prod.ext (sub_eq_zero.mp (add_eq_left.mp (h.solves s hy).2)) rfl

/-- The hook graph with no location adjustment: represented
numerically by computing a core dial first. -/
theorem model {G : Hy (ShotPt ℝ → Spot ℝ)} (g : ModelsOn f.pointAt G f.window)
    {p : Hy (Turn ℝ)} (c : Reads f.core p) :
    ModelsOn f.hook (hookRaw G p) latitudes := by
  intro y hy z hz
  have j := angle_range hy
  have m : ModelsOn (reel f y) (reelRaw G p z) mouth :=
    fun _ ht _ hw => hw.add ((g (h.sample ht) (c.pair hw)).fst.sub hz.sin)
  have d := (h.shrinks s y).render (h.guard s j) m one Reads.one
  exact (g (h.sample (h.solves s j).1) (c.pair d)).snd

theorem lifts : LiftsOn f.hook latitudes :=
  (h.model s s.point.ready.lifts.models (.rep _)).lifts

/-! ### Latitude dependence -/

section
omit h s [Request] [Design] [Block] [ArcTheory] [GenericTheory]

private theorem sine_lip [ElemTheory] (x z : K) : |K.sin x - K.sin z| ≤ |x-z| := by
  have m : Trail univ K.sin K.cos := ⟨LiftsOn.id.sin,
    fun _ => HasDifZ.id.sin.congr_value (mul_one _)⟩
  obtain ⟨_,_,e⟩ := m.mvt (subset_univ (uIcc z x))
  rw [e, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (K.abs_cos_le_one _)

omit [IntegrationTheory] in
theorem disc_lat {r} (hr : 0 ≤ r) (hy : y ∈ latitudes) : disc r y ⊆ buffer :=
  disc_range hr (Icc_subset_Icc (by norm_num) (by norm_num) hy)

end

variable {r : ℝ}

theorem disc_time (hr : 0 ≤ r) (hy : y ∈ buffer) :
    disc r (readout f y) ⊆ mouth := by
  obtain ⟨m,e⟩ := h.solves s hy
  rw [← e]
  exact disc_range hr (Icc_subset_Icc (by norm_num) (by norm_num) (h.image s hy m))

variable [ElemTheory]

theorem weak (hr : 0 ≤ r) (hy : y ∈ buffer) {z} (hz : z ∈ disc r y) :
    WeakDisc r (reel f z) (readout f y) := by
  have m := h.disc_time s hr hy
  refine WeakDisc.of_real ((h.trail s z).lifts.mono (m.trans time_range))
    (d := 0.6) ?_ (by norm_num) (by norm_num) ?_
  · rw [map_decimal]
    exact (h.lip s z).mono m
  · have e : f.Y f.core (readout f y) = K.sin y :=
      congrArg Prod.fst (h.point s hy)
    rw [mem_disc, reel, add_sub_cancel_left, e, ← neg_sub (K.sin z)]
    exact ((mem_disc.mp hz).of_abs_le (sine_lip z y)).neg

theorem fixed_local (hr : 0 ≤ r) (hy : y ∈ buffer) {z} (hz : z ∈ disc r y) :
    fixedZ (reel f z) (disc r (readout f y)) = readout f z := by
  have q := (h.weak s hr hy hz).spec
  exact ((h.shrinks s z).eq (h.disc_time s hr hy q.1) q.2).symm

theorem readout_disc (hr : 0 ≤ r) (hy : y ∈ buffer) {z} (hz : z ∈ disc r y) :
    readout f z ∈ disc r (readout f y) := by
  rw [← h.fixed_local s hr hy hz]
  exact (h.weak s hr hy hz).mem

theorem readout_hol (hr : 0 ≤ r) (ge : fee dw 604 ≤ r) (hy : y ∈ buffer) :
    Hol (readout f) (disc r y) := by
  have v := s.time_hol (h.sample (h.solves s hy).1) ge
  refine (WeakDisc.hol_fixedZ (fun z hz => h.weak s hr hy hz)
    (Hol.const (readout f y)) ?_).congr fun _ hz => h.fixed_local s hr hy hz
  exact Hol.id.snd.add ((v.fst.comp Hol.id.snd (fun _ hx => hx.2)).sub
    ((hol_sin y).comp Hol.id.fst fun _ hx => disc_anti hr hx.1))

theorem hol (hr : 0 ≤ r) (ge : fee dw 604 ≤ r) (hy : y ∈ buffer) :
    Hol f.hook (disc r y) :=
  ((s.time_hol (h.sample (h.solves s hy).1) ge).comp (h.readout_hol s hr ge hy)
    (fun _ hz => h.readout_disc s hr hy hz)).snd

theorem curve (hy : y ∈ latitudes) :
    ∃ t ∈ mouth, f.spot f.core t = (K.sin y, f.hook y) ∧
      difZ f.hook y 1 = f.R' f.core t / f.Y' f.core t * K.cos y := by
  let t := readout f y
  have m : t ∈ mouth := (h.solves s (angle_range hy)).1
  refine ⟨t,m,h.point s (angle_range hy),?_⟩
  have e : HolAt (readout f) y :=
    ⟨_, h.readout_hol s (le_max_left _ _) (le_max_right _ _) (angle_range hy)⟩
  have v : HolAt (f.spot f.core) t := ⟨_,s.time_hol (h.sample m) le_rfl⟩
  have d := (e.hasDifZ 1).comp v
  rw [v.difZ_eq_smul, ((s.time h.core).speed (time_range m)).difZ] at d
  let a := difZ (readout f) y 1
  have c : HasDifZ K.sin y 1 (a * f.Y' f.core t) := by
    refine d.fst.congr ?_
    filter_upwards [disc_mem_nhdsZ 0] with z hz
    exact congrArg Prod.fst (h.point s (disc_lat (le_refl 0) hy hz))
  have b : HasDifZ K.sin y 1 (K.cos y) := HasDifZ.id.sin.congr_value (mul_one _)
  have ne : f.Y' f.core t ≠ 0 := (show f.Y' f.core t < 0 by
    linarith only [(h.slope m).2]).ne
  calc
    _ = a * f.R' f.core t := d.snd.difZ
    _ = _ := by
      rw [← b.difZ, c.difZ, mul_left_comm, div_mul_cancel₀ _ ne]

end Reel

end Meridian

/-! ## Renderer together -/

def Meridian.etch (x y : Spot ℝ) (G : ShotPt ℝ → Spot ℝ) :
    Dial ℝ × (ℝ → ℝ) :=
  (dialRaw x y G, hookRaw G (turn (dialRaw x y G)))

theorem Estimate.etch [GenericTheory] [IntegrationTheory] [ArcTheory]
    (s : f.Estimate dw) (helm : Helm f) (reel : Reel f)
    {x y : Hy (Spot ℝ)} (hx : Reads f.up x) (hy : Reads f.down y)
    {G : Hy (ShotPt ℝ → Spot ℝ)} (g : ModelsOn f.pointAt G f.window) :
    Reads f.dial (Meridian.etch x y G).1 ∧
      ModelsOn f.hook (Meridian.etch x y G).2 latitudes :=
  let d := helm.dial_reads s hx hy g
  ⟨d, reel.model s g (turn_reads d)⟩

end

namespace Meridian

/-- Extra simplifier for normalization before arithmetic
in the meridian estimates. -/
scoped register_simp_attr sb_meridian_expand

end Meridian

namespace Meridian

/-- As `sb_meridian_expand`, for more basic scalar work. -/
scoped register_simp_attr sb_meridian_basic

end Meridian

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge

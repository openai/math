module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre.Roll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRGeometryGlideTheatreFade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Projecting the glider film

This file constructs the viewing map and sensors given elementary
circuit rules. The map, from stationary-view positions to actual
positions, just interpolates the displacements of the
individual arcs. It moves only near the marked level, and gives a
global diffeomorphism close to the identity.

In more detail:

* The *sensor* detects a leg: read a chart lift of a position, use
  angular margin, and cut off by depth.
* With slightly different cutoffs we can move the position to the
  perturbed shot through it (or move part-way, in a thin transition
  collar). Sum these corrections over all the legs, though at most one
  can be active.

We'll control these constructions locally using suitable chart
branches. They're also renderable: we can pick an angle near the hinge,
and any such choice works. Indeed in a positive margin the angle must be
unambiguous, and the shot must be the same (there could still be an
axial deck transformation).

Finally, for the move, invert a near-identity map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KSolve Ultra.Auction

open ZoomCalc Geod DSL T.Glide Ultra
open ZoomCalc.Cart (size)
open Filter Set
open scoped Matrix ZoomCalc.Fast

variable [Zoom]

attribute [local price_def] toll tax tip gap radius

/-! ## Cutoffs -/

open ZoomCalc.K (smoothTransition)

def fade (u v : K) := smoothTransition u * smoothTransition v

lemma fade_zero {u v} (hu : min u v ≤ 0) : fade u v = 0 := by
  rcases min_le_iff.mp hu with h|h <;>
    simp [fade, K.smoothTransition.zero_of_nonpos h]

lemma fade_one {u v} (hu : 1 ≤ min u v) : fade u v = 1 := by
  rw [fade, K.smoothTransition.one_of_one_le (le_min_iff.mp hu).1,
      K.smoothTransition.one_of_one_le (le_min_iff.mp hu).2, mul_one]

lemma cut_abs (x) : |smoothTransition x| ≤ 1 := by
  rw [abs_of_nonneg (K.smoothTransition.nonneg _)]
  exact K.smoothTransition.le_one _

lemma fade_abs (x y) : |fade x y| ≤ 1 := by
  rw [fade, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_abs _)).trans (cut_abs _)

lemma scale_diff {u v u' v' U V c : K}
    (hu : |u-u'| ≤ U) (hv : |v-v'| ≤ V) (bu : |u'| ≤ 1) (bv : |v| ≤ c) :
    |u*v-u'*v'| ≤ U*c + V := by
  calc
    _ ≤ |u*v-u'*v| + |u'*v-u'*v'| := abs_sub_le ..
    _ = |u-u'| * |v| + |u'| * |v-v'| := by rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    _ ≤ _ := add_le_add (mul_le_mul hu bv (abs_nonneg _) ((abs_nonneg _).trans hu))
      ((mul_le_of_le_one_left (abs_nonneg _) bu).trans hv)

lemma fade_diff {u v u' v' d} (hu : |u-u'| ≤ d) (hv : |v-v'| ≤ d) :
    |fade u v - fade u' v'| ≤ 200 * d := by
  rw [show 200*d = 100*d*1 + 100*d by ring]
  exact scale_diff ((K.smoothTransition.lip ..).trans (by gcongr))
    ((K.smoothTransition.lip ..).trans (by gcongr)) (cut_abs _) (cut_abs _)

lemma fade_hol [ArcTheory] [ElemTheory] {f g : K4 → K} {x}
    (hf : HolAt f x) (hg : HolAt g x) : HolAt (fun q => fade (f q) (g q)) x := by
  have h (u) : HolAt smoothTransition u := ⟨_, hol_smoothTransition _⟩
  exact ((h _).comp hf).mul ((h _).comp hg)

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable {h : Hall K} {dw w : ℝ} {g : Background K} {m : Model} {e f : Bool}

local notation "tabs" => Table.of h
local notation "A" => h.ann

def iris (h : Hall K) (x : K4) :=
  let d := (tip h)⁻¹ * h.level x
  fade (3-d) (3+d)

def blade (h : Hall K) (k : Leg) (θ : K) :=
  fade ((2 / gap h) * left h k θ) ((2 / gap h) * right h k θ)

def mask (h : Hall K) (k : Leg) (x q : K4) :=
  iris h x * blade h k (q 3)

namespace Rig

variable (z : Rig h dw) {x y : K4} {θ : K} {k : Leg}
include z

lemma iris_zero (hx : 3 * tip h ≤ |h.level x|) : iris h x = 0 := by
  have t : 3 ≤ |(tip h)⁻¹ * h.level x| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr z.tip_pos)]
    rwa [inv_mul_eq_div, le_div_iff₀ z.tip_pos]
  apply fade_zero
  rcases le_abs.mp t with hp|hn
  · exact min_le_of_left_le (by linarith only [hp])
  · exact min_le_of_right_le (by linarith only [hn])

lemma iris_one (hx : |h.level x| ≤ 2 * tip h) : iris h x = 1 := by
  have t : |(tip h)⁻¹ * h.level x| ≤ 2 := by
    rwa [abs_mul, abs_of_pos (inv_pos.mpr z.tip_pos), inv_mul_eq_div, div_le_iff₀ z.tip_pos]
  apply fade_one
  rw [abs_le] at t
  exact le_min (by linarith only [t.2]) (by linarith only [t.1])

lemma blade_rate : 0 ≤ 2 / gap h := div_nonneg (by norm_num) z.gap_pos.le

lemma blade_zero (hm : margin h k θ ≤ 0) : blade h k θ = 0 := by
  apply fade_zero
  rw [← mul_min_of_nonneg _ _ z.blade_rate]
  exact mul_nonpos_of_nonneg_of_nonpos z.blade_rate hm

lemma blade_one (hm : 0.8 * gap h ≤ margin h k θ) : blade h k θ = 1 := by
  apply fade_one
  rw [← mul_min_of_nonneg _ _ z.blade_rate]
  suffices 1 ≤ (2 / gap h) * (0.8 * gap h) from
    this.trans (mul_le_mul_of_nonneg_left hm z.blade_rate)
  rw [mul_comm 0.8, ← mul_assoc, div_mul_cancel₀ _ z.gap_pos.ne']
  norm_num

lemma lit {q} (hw : mask h k x q ≠ 0) :
    |h.level x| ≤ 7/2 * tip h ∧ 0 < margin h k (q 3) := by
  obtain ⟨i,b⟩ := mul_ne_zero_iff.mp hw
  refine ⟨?_, lt_of_not_ge (fun hn => b (z.blade_zero hn))⟩
  exact (lt_of_not_ge (fun hn => i (z.iris_zero hn))).le.trans
    (by linarith only [z.tip_pos])

lemma mask_same {q q'} (hq : Window h k x q) (hq' : Window h k x q') :
    mask h k x q = mask h k x q' := by
  by_cases he : q 3 = q' 3
  · rw [mask, mask, he]
  · have h₁ : mask h k x q = 0 :=
      by_contra (fun hn => he (z.locked hq (z.lit hn).2 hq'))
    have h₂ : mask h k x q' = 0 :=
      by_contra (fun hn => he (z.locked hq' (z.lit hn).2 hq).symm)
    exact h₁.trans h₂.symm

lemma mask_hol [ElemTheory] [ArcTheory] {q : K4 → K4} (hq : HolAt q x)
    (hx : Scene h x) (k) : HolAt (fun y => mask h k y (q y)) x := by
  have p : HolAt (A).pitch x := ⟨_, z.reg.pitch_reg.hol _ (z.tube hx)⟩
  have l : HolAt (fun y => (tip h)⁻¹ * h.level y) x :=
    HolAt.mul (.const _) (.mul (.const _) (p.sub (.const _)))
  refine HolAt.mul (fade_hol ((HolAt.const 3).sub l) ((HolAt.const 3).add l)) ?_
  exact fade_hol (.mul (.const _) (.mul (.const _) ((hq.apply 3).sub (.const _))))
    (.mul (.const _) (.mul (.const _) (.sub (.const _) (hq.apply 3))))

lemma angle_diff (k u v) :
    |left h k u - left h k v| ≤ |u-v| ∧ |right h k u - right h k v| ≤ |u-v| := by
  unfold left right
  rw [← mul_sub, ← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
  rw [abs_mul, abs_mul, abs_of_pos z.a_pos, abs_sub_comm v]
  rw [and_self]
  exact mul_le_of_le_one_left (abs_nonneg _) z.reg.a_le

lemma margin_diff (k u v) : |margin h k u - margin h k v| ≤ |u-v| :=
  (abs_min_sub_min_le_max ..).trans (max_le_iff.mpr (z.angle_diff ..))

lemma blade_diff (k u v) {t} (he : |u-v| ≤ t) :
    |blade h k u - blade h k v| ≤ 200 * (2 / gap h * t) := by
  apply fade_diff
  all_goals rw [← mul_sub, abs_mul, abs_of_nonneg z.blade_rate]
  · exact mul_le_mul_of_nonneg_left ((z.angle_diff ..).1.trans he) z.blade_rate
  · exact mul_le_mul_of_nonneg_left ((z.angle_diff ..).2.trans he) z.blade_rate

variable [GenericTheory]

lemma iris_diff (x y) :
    |iris h x - iris h y| ≤ 200 * ((tip h)⁻¹ * (toll h * size (x-y))) := by
  have H :
      |(tip h)⁻¹ * h.level x - (tip h)⁻¹ * h.level y| ≤
        (tip h)⁻¹ * (toll h * size (x-y)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr z.tip_pos)]
    exact mul_le_mul_of_nonneg_left (z.level_lip x y) (inv_pos.mpr z.tip_pos).le
  apply fade_diff
  · rwa [sub_sub_sub_cancel_left, abs_sub_comm]
  · rwa [add_sub_add_left_eq_sub]

lemma mask_diff {q q' : K4} (k) (he : size (q-q') ≤ toll h * size (x-y)) :
    |mask h k x q - mask h k y q'| ≤ tax h * size (x-y) := by
  refine (scale_diff (z.iris_diff x y)
    (z.blade_diff k _ _ ((apply_size _ 3).trans he)) (fade_abs ..) (fade_abs ..)).trans ?_
  rw [mul_one]
  simp only [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
  ksolve (dial := z.dial) []

end Rig

omit [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory] in
lemma mask_abs (k x q) : |mask h k x q| ≤ 1 := by
  rw [mask,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (fade_abs ..)).trans (fade_abs ..)

/-! ## A global Lipschitz test -/

namespace Rig

variable [GenericTheory] [ArcTheory] (z : Rig h dw)
include z

lemma global {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (F : K4 → B) (k : Leg) {M c : K} (hc : 0 ≤ c)
    (small : ∀ x, size (F x) ≤ M)
    (room : M + M ≤ c * radius h)
    (far : ∀ x, 3 * tip h ≤ |h.level x| → F x = 0)
    (localLip : ∀ x y q q', Window h k x q → Window h k y q' →
      size (q-q') ≤ toll h * size (x-y) → size (F x - F y) ≤ c * size (x-y)) (x y) :
    size (F x - F y) ≤ c * size (x-y) := by
  rcases le_total (radius h) (size (x-y)) with he|he
  · have h₁ := Cart.size_add_le (F x) (-F y)
    rw [Cart.size_neg, ← sub_eq_add_neg] at h₁
    exact h₁.trans ((add_le_add (small _) (small _)).trans
      (room.trans (mul_le_mul_of_nonneg_left he hc)))
  rcases le_total (|h.level y|) (7/2 * tip h) with hy|hy
  · obtain ⟨f,_,fy,fx⟩ := z.patch hy k
    exact localLip _ _ _ _ (fx _ he).1 fy (fx _ he).2
  · have hx : 3 * tip h ≤ |h.level x| := by
      linarith only [hy, (abs_le.mp (z.level_step he)).1]
    rw [far _ hx, far y (by linarith only [hy,z.tip_pos]), sub_self, Cart.size_zero]
    exact mul_nonneg hc (Cart.size_nonneg _)

end Rig

/-! ## Sensor -/

def rim (h : Hall K) (k : Leg) (θ : K) := max 0 (margin h k θ)

def sensor (h : Hall K) : Sensor K :=
  ⟨fun k x => iris h x * rim h k (center h k x 3)⟩

namespace Rig

variable (z : Rig h dw) {k : Leg} {x q : K4}
include z

lemma rim_abs (k θ) : |rim h k θ| ≤ 2 := by
  rw [rim, abs_of_nonneg (le_max_left ..)]
  exact max_le (by norm_num) z.margin_upper

lemma rim_diff (k u v) : |rim h k u - rim h k v| ≤ |u-v| :=
  (abs_max_sub_max_le_max ..).trans (max_le (by simp) (z.margin_diff k u v))

lemma rim_same {q'} (hq : Window h k x q) (hq' : Window h k x q') :
    rim h k (q 3) = rim h k (q' 3) := by
  rcases le_or_gt (margin h k (q 3)) 0 with e|e
  · rcases le_or_gt (margin h k (q' 3)) 0 with e'|e'
    · rw [rim, rim, max_eq_left e, max_eq_left e']
    · rw [z.locked hq' e' hq]
  · rw [z.locked hq e hq']

lemma edge_eq (hq : Window h k x q) :
    (sensor h).edge k x = iris h x * rim h k (q 3) := by
  rw [← z.rim_same (z.center_window hq.scene k) hq]
  rfl

lemma edge_far (hx : 3 * tip h ≤ |h.level x|) (k) : (sensor h).edge k x = 0 := by
  simp [sensor, z.iris_zero hx]

lemma sensor_good [GenericTheory] [ArcTheory] : (sensor h).Good h where
  reads {v} hs := by
    have hx : |h.level (v.cart A)| ≤ 2 * tip h := by rw [z.span_level hs]; exact hs.1
    rw [z.edge_eq (z.span_window hs), z.iris_one hx, one_mul, rim,
        z.ofView_margin, max_eq_right hs.2.le]
  finds {k x} hx hm := by
    have hq := z.center_window (show Scene h x from
      hx.trans (by linarith only [z.tip_pos])) k
    rw [z.edge_eq hq, z.iris_one hx, one_mul, rim] at hm
    refine ⟨view h k _, ⟨?_,?_⟩, rfl, (z.view_cart ..).trans hq.eq⟩
    · rwa [z.view_level hq]
    · rw [view_margin]
      exact (lt_max_iff.mp hm).resolve_left (lt_irrefl _)
  lip k x y := by
    rw [← Cart.size_k]
    apply z.global _ k (M := 2) z.tax_pos.le
    · intro u
      change size (iris h u * rim h k _) ≤ 2
      rw [Cart.size_k, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (fade_abs ..)).trans (z.rim_abs ..)
    · ksolve (dial := z.dial) []
    · exact fun _ hx => z.edge_far hx k
    intro u v q q' hq hq' he
    rw [Cart.size_k, z.edge_eq hq, z.edge_eq hq']
    refine (scale_diff (z.iris_diff u v) ((z.rim_diff ..).trans ((apply_size _ 3).trans he))
      (fade_abs ..) (z.rim_abs ..)).trans ?_
    rw [mul_comm _ 2]
    simp only [← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
    ksolve (dial := z.dial) []

end Rig

/-! ## Encoding

The circuit will also be used in the slightly bigger working
region, reading an emission from a usable chart lift. Here is
exactly the encoding information needed.
-/

def cue (h : Hall K) (m : Model) (e : Bool) (q : K4) : Coord K :=
  Table.entry h m (Table.of h m) e (view h (m.leg e) q)

abbrev Decoder := Hall ℝ → Table ℝ → Model → Bool → Vec4 ℝ → Coord ℝ

structure Script (h : Hall K) (dw : ℝ) (d : Decoder) : Prop extends Rig h dw, Routes h where
  circuit (m : Model) (e : Bool) : Circuit h m (Table.of h m) e dw
  circleCue {m : Model} {e : Bool} {x q : K4} : Window h (m.leg e) x q → cue h m e q ∈ circle h
  eqCue {m : Model} {e : Bool} {x q : K4} : Window h (m.leg e) x q → route h m e (cue h m e q) = q
  deckCue {m : Model} {e f : Bool} {x q q' : K4} : m.leg f = m.leg e →
    Window h (m.leg e) x q → Window h (m.leg f) x q' → q 3 = q' 3 →
      Across (ratio e f) (cue h m e q).1 (cue h m f q').1 ∧
        (cue h m f q').2 = ratio e f * (cue h m e q).2
  holCue {m : Model} {e : Bool} {x q : K4} : Window h (m.leg e) x q → HolAt (cue h m e) q
  lipCue {m : Model} {e : Bool} {x y q q' : K4} : Window h (m.leg e) x q → Window h (m.leg e) y q' →
    size (cue h m e q - cue h m e q') ≤ tax h * size (q-q')
  readCue {m : Model} {e : Bool} {x q : K4} : Window h (m.leg e) x q →
    ∀ {r : Hy (Hall ℝ)}, h.ann.Link r.ann →
      ∀ {p : Hy (Table ℝ)}, Table.Link h (Table.of h m) p →
        ∀ {q' : Hy (Vec4 ℝ)}, Reads q q' → Reads (cue h m e q) (d r p m e q')

variable {d : Decoder}

namespace Script

variable (z : Script h dw d) {x q q' : K4}
include z

lemma cue_level (hq : Window h (m.leg e) x q) :
    level A (cue h m e q).1 = h.level x := by
  change (A).x (route h m e (cue h m e q) 2) = _
  rw [z.eqCue hq, z.toRig.level_eq hq]

lemma cue_drift (hq : Window h (m.leg e) x q) (g) :
    drift h g m e (cue h m e q) = ((tabs m).unit h e g).Z (cue h m e q) - x := by
  change _ - (A).chart (route h m e (cue h m e q)) = _
  rw [z.eqCue hq, hq.eq]
  rfl

lemma agreed [ArcTheory] [MatchAPI] (hg : Reel h dw w g)
    {m' : Model} (hef : m'.leg f = m.leg e) (hq : Window h (m.leg e) x q)
    (hq' : Window h (m'.leg f) x q') :
    mask h (m'.leg f) x q' • drift h g m' f (cue h m' f q') =
      mask h (m.leg e) x q • drift h g m e (cue h m e q) := by
  have leg : m' = m := by
    cases m' <;> cases m <;> cases f <;> cases e <;> first | rfl | cases hef
  subst m'
  have hq'' : Window h (m.leg e) x q' := hef ▸ hq'
  rw [hef, z.mask_same hq'' hq]
  by_cases hw : mask h (m.leg e) x q = 0
  · simp only [hw, zero_smul]
  obtain ⟨ha,ht⟩ := z.deckCue hef hq hq' (z.locked hq (z.lit hw).2 hq'')
  obtain ⟨lb,tb⟩ := z.circleCue hq
  rw [z.cue_drift hq', z.cue_drift hq, z.Z_across hg hef ha ht lb tb]

end Script

/-! ## Per-leg motions -/

def pick : Leg → Model × Bool
  | .right => (.right,false)
  | .north => (.long,false)
  | .left => (.left,false)
  | .south => (.long,true)

section
omit [Zoom] [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
lemma picked (k) : (pick k).1.leg (pick k).2 = k := by cases k <;> rfl

lemma leg_cases (k) : ∃ (m : Model) (e : Bool), m.leg e = k := ⟨_,_,picked k⟩

end

def active (h : Hall K) (k : Leg) (x : K4) :=
  mask h k x (center h k x) ≠ 0

def flash (h : Hall K) (g : Background K) (k : Leg) (x : K4) : K4 :=
  let m := (pick k).1
  let e := (pick k).2
  let q := center h k x
  mask h k x q • drift h g m e (cue h m e q)

lemma inactive {k x} (ha : ¬active h k x) (g) : flash h g k x = 0 := by
  simp [flash, not_not.mp ha]

namespace Rig

variable (z : Rig h dw) {x q : K4} {k : Leg}
include z

lemma active_window (ha : active h k x) : Window h k x (center h k x) :=
  z.center_window (z.scene (z.lit ha).1) k

lemma exclusive {k'} (ha : active h k x) (ha' : active h k' x) : k = k' :=
  (z.unique (z.lit ha).2 (z.lit ha').2
    (z.deck (z.active_window ha) (z.active_window ha')).2.2.2).1

lemma active_of (hq : Window h k x q) (hw : mask h k x q ≠ 0) : active h k x := by
  rwa [active, z.mask_same (z.center_window hq.scene k) hq]

lemma flash_far (hx : 3 * tip h ≤ |h.level x|) (g k) : flash h g k x = 0 := by
  simp [flash, mask, z.iris_zero hx]

end Rig

def tiny (h : Hall K) := h.d ^ s 641

attribute [local price_def] tiny

lemma Rig.tiny_pos (z : Rig h dw) : 0 < tiny h := pow_pos z.dial.1 _

omit [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory] in
lemma masked [GenericTheory] (k x q) (v : K4) :
    size (mask h k x q • v) ≤ size v := by
  rw [Cart.size_smul]
  exact mul_le_of_le_one_left (Cart.size_nonneg _) (mask_abs ..)

namespace Script

variable (z : Script h dw d) {x q : K4}
include z

lemma tiny_cue [GenericTheory] (hg : Reel h dw w g) (hq : Window h (m.leg e) x q) :
    size (drift h g m e (cue h m e q)) ≤ tiny h :=
  (first_size _).trans (z.cruise hg m e (z.circleCue hq)).small

variable [ArcTheory] [MatchAPI]

lemma flash_eq (hg : Reel h dw w g) (hq : Window h (m.leg e) x q) :
    flash h g (m.leg e) x = mask h (m.leg e) x q • drift h g m e (cue h m e q) := by
  let k := m.leg e
  have hc : Window h ((pick k).1.leg (pick k).2) x (center h k x) := by
    rw [picked]; exact z.center_window hq.scene _
  have eq := z.agreed hg (picked _) hq hc
  rw [picked] at eq
  exact eq

variable [GenericTheory]

lemma flash_size (hg : Reel h dw w g) (k x) : size (flash h g k x) ≤ tiny h := by
  obtain ⟨m,e,rfl⟩ := leg_cases k
  by_cases ha : active h (m.leg e) x
  · rw [z.flash_eq hg (z.active_window ha)]
    exact (masked ..).trans (z.tiny_cue hg (z.active_window ha))
  · rw [inactive ha, Cart.size_zero]
    exact z.tiny_pos.le

variable [ShootAPI]

lemma flash_lip [IntegrationTheory] (hg : Reel h dw w g) (k x y) :
    size (flash h g k x - flash h g k y) ≤ h.d ^ s 631 * size (x-y) := by
  obtain ⟨m,e,rfl⟩ := leg_cases k
  refine z.toRig.global _ (m.leg e) (pow_nonneg z.dial.1.le _) (z.flash_size hg _) ?_
    (fun _ hx => z.flash_far hx _ _) ?_ x y
  · ksolve (dial := z.dial) []
  intro u v q q' hq hq' he
  rw [z.flash_eq hg hq, z.flash_eq hg hq']
  let a := mask h (m.leg e) u q
  let b := mask h (m.leg e) v q'
  let p := drift h g m e (cue h m e q)
  let p' := drift h g m e (cue h m e q')
  have hd : size (p-p') ≤ tiny h * (tax h * (toll h * size (u-v))) := by
    apply (z.lip hg z.toRoutes m e (z.circleCue hq) (z.circleCue hq')).trans
    exact mul_le_mul_of_nonneg_left
      ((z.lipCue hq hq').trans (mul_le_mul_of_nonneg_left he z.tax_pos.le)) z.tiny_pos.le
  have hh : size ((a-b) • p') ≤ tiny h * (tax h * size (u-v)) := by
    rw [Cart.size_smul, mul_comm]
    exact mul_le_mul (z.tiny_cue hg hq') (z.mask_diff _ he) (abs_nonneg _) z.tiny_pos.le
  rw [show a • p - b • p' = a • (p-p') + (a-b) • p' by rw [smul_sub, sub_smul]; abel]
  apply (Cart.size_add_le ..).trans
  apply (add_le_add ((masked ..).trans hd) hh).trans
  simp only [← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
  ksolve (dial := z.dial) []

variable [ElemTheory]

omit [ShootAPI] in
lemma smooth {G : K → Background K} (hg : ∀ v, Reel h dw w (G v))
    (smooth : ∀ m e v, ∀ a ∈ circle h,
      HolAt (fun u => drift h (G u.1) m e u.2) (v,a))
    (k x) : HolAt (fun y : K × K4 => flash h (G y.1) k y.2) x := by
  have pr : HolAt Prod.snd x := HolAt.id.snd
  have near := pr.contAtZ.tendsto.eventually (z.small_hops x.2)
  rcases le_total (|h.level x.2|) (7/2 * tip h) with hx|hx
  · obtain ⟨m,e,rfl⟩ := leg_cases k
    obtain ⟨f,hf,hq,hp⟩ := z.patch hx (m.leg e)
    let call (y : K × K4) := (y.1, cue h m e (f y.2))
    have hc : HolAt call x :=
      HolAt.id.fst.pair ((z.holCue hq).comp (f := fun y : K × K4 => f y.2) (hf.comp pr))
    refine (((z.mask_hol hf hq.scene (m.leg e)).comp pr).smul
      ((smooth m e x.1 _ (z.circleCue hq)).comp (f := call) (x := x) hc)).congr ?_
    filter_upwards [near] with y hy
    exact (z.flash_eq (hg _) (hp _ hy).1).symm
  · refine (HolAt.const 0).congr ?_
    filter_upwards [near] with y hy
    exact (z.flash_far (show 3 * tip h ≤ |h.level y.2| by
      linarith only [hx,(abs_le.mp (z.level_step hy)).1]) _ _).symm

lemma flash_hol (hg : Reel h dw w g) (k x) : HolAt (flash h g k) x := by
  apply (z.smooth (fun _ => hg) _ k ((0:K),x)).comp
    (f := fun y => ((0:K),y)) (HolAt.pair (.const _) .id)
  intro m e v a ha
  have hs : HolAt (drift h g m e) a := (z.toBooth.hol hg z.toRoutes m e ha).fst
  exact hs.comp (f := Prod.snd) (x := (v,a)) HolAt.id.snd

end Script

/-! ## Superposition -/

def four {B : Type} [Add B] (F : Leg → B) :=
  (F .right + F .left) + (F .north + F .south)

section
omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
omit [Zoom] in

lemma four_single {B : Type} [AddMonoid B] (F : Leg → B) (k)
    (h : ∀ k', k' ≠ k → F k' = 0) : four F = F k := by
  cases k <;> simp [four,h]

variable [GenericTheory]

lemma four_diff {c} (F G : Leg → K4) (h : ∀ k, size (F k - G k) ≤ c) :
    size (four F - four G) ≤ 4 * c := by
  have p i j : size ((F i - G i) + (F j - G j)) ≤ c+c :=
    (Cart.size_add_le ..).trans (add_le_add (h _) (h _))
  rw [four, four, add_sub_add_comm, add_sub_add_comm (F _), add_sub_add_comm (F _)]
  exact (Cart.size_add_le ..).trans ((add_le_add (p ..) (p ..)).trans_eq (by ring))

end

def motion (h : Hall K) (g : Background K) (x : K4) := four (fun k => flash h g k x)

namespace Rig

variable (z : Rig h dw) {k : Leg} {x : K4}
include z

lemma motion_eq (ha : active h k x) (g) : motion h g x = flash h g k x :=
  four_single _ _ (fun _ ne => inactive (fun ha' => ne (z.exclusive ha' ha)) g)

omit z in
lemma motion_cases (h : Hall K) (x) :
    (∀ g, motion h g x = 0) ∨ ∃ (m : Model) (e : Bool), active h (m.leg e) x := by
  by_cases h : ∃ k, active h k x
  · obtain ⟨k,ha⟩ := h
    obtain ⟨m,e,rfl⟩ := leg_cases k
    exact .inr ⟨m,e,ha⟩
  · push Not at h
    left; intro g
    simp [motion,four,inactive (h _)]

lemma motion_far (hx : 3 * tip h ≤ |h.level x|) (g) : motion h g x = 0 := by
  simp [motion,four,z.flash_far hx]

end Rig

namespace Script

variable [ArcTheory] [MatchAPI] (z : Script h dw d)
include z

lemma acts (x) : (∀ g, motion h g x = 0) ∨
    ∃ m e a b, a ∈ circle h ∧ level A a.1 = h.level x ∧ |b| ≤ (1 : K) ∧
      ∀ {w g}, Reel h dw w g → motion h g x = b • drift h g m e a := by
  rcases Rig.motion_cases h x with hz|⟨m,e,ha⟩
  · exact .inl hz
  right
  have hw := z.active_window ha
  exact ⟨m,e,_,_,z.circleCue hw,z.cue_level hw,mask_abs ..,fun hg =>
    (z.motion_eq ha _).trans (z.flash_eq hg hw)⟩

lemma motion_near (hg : Reel h dw w g) {x r} (hx : |h.level x| < r)
    (hc : ∀ y, |h.level y| ≤ r → g y = (A).gCart y) :
    motion h g x = 0 := by
  rcases z.acts x with hz|⟨m,e,a,b,ha,l,_,eq⟩
  · exact hz _
  rw [eq hg, drift, (z.cruise hg m e ha).still ⟨r,by rwa [l],hc⟩]
  exact smul_zero _

lemma shadow (hg : Reel h dw w g) (m e a) :
    let v := (tabs m).view h m e a
    v.Good h → v.cart A + motion h g (v.cart A) = ((tabs m).unit h e g).Z a := by
  intro v hv
  have hs : v.Span h := ⟨hv.1,(mul_pos (by norm_num) z.gap_pos).trans_le hv.2⟩
  let q := ofView h v
  have hq : Window h (m.leg e) (v.cart A) q := z.span_window hs
  have enter : cue h m e q = a := by
    have back : view h (m.leg e) q = v := z.view_back v
    rw [cue,back]
    exact (z.circuit m e).entry_cast hs
  have full : mask h (m.leg e) (v.cart A) q = 1 := by
    have margin : 0.8 * gap h ≤ margin h v.leg (ofView h v 3) := by
      rw [z.ofView_margin]; exact hv.2
    change _ ≤ Theatre.margin h (m.leg e) (q 3) at margin
    rw [mask, z.iris_one (by rw [z.span_level hs]; exact hv.1), z.blade_one margin, one_mul]
  rw [z.motion_eq (z.active_of hq (full ▸ one_ne_zero)), z.flash_eq hg hq,
      full, one_smul, z.cue_drift hq, enter, add_sub_cancel]

variable [GenericTheory]

lemma compare {g'} (hg : Reel h dw w g) (hg' : Reel h dw w g')
    {ε} (n : Neighbor h g g' ε) (hε : ε ≤ h.d ^ s 645) (x) :
    size (motion h g x - motion h g' x) ≤ toll h * ε := by
  rcases z.acts x with hz|⟨m,e,a,b,ha,_,hb,eq⟩
  · rw [hz,hz,sub_self,Cart.size_zero]
    exact mul_nonneg z.toll_pos.le n.1
  rw [eq hg, eq hg', ← smul_sub, Cart.size_smul]
  apply (mul_le_of_le_one_left (Cart.size_nonneg _) hb).trans
  let d (G : Background K) := (tabs m).displacement h m e G a
  change size (d g - d g').1 ≤ _
  apply (first_size (d g - d g')).trans
  unfold d
  rw [Table.displacement, Table.displacement, sub_sub_sub_cancel_right]
  exact (z.op m).compare e hg.toAir hg'.toAir (z.pays hg) n hε (z.base ha.1)
    (ha.2.trans (by norm_num))

lemma small (hg : Reel h dw w g) (x) : size (motion h g x) ≤ 1 := by
  rcases Rig.motion_cases h x with hz|⟨m,e,ha⟩
  · rw [hz,Cart.size_zero]
    exact zero_le_one
  rw [z.motion_eq ha]
  exact (z.flash_size hg _ x).trans (by ksolve (dial := z.dial) [])

variable [ShootAPI]

lemma motion_hol [ElemTheory] (hg : Reel h dw w g) (x) : HolAt (motion h g) x :=
  ((z.flash_hol hg _ _).add (z.flash_hol hg _ _)).add
    ((z.flash_hol hg _ _).add (z.flash_hol hg _ _))

lemma motion_joint [ElemTheory] {G : K → Background K} (hg : ∀ v, Reel h dw w (G v))
    (fair : ∀ x, FairZ w x (Function.uncurry G)) (x) :
    HolAt (fun y : K × K4 => motion h (G y.1) y.2) x := by
  have s (k) := z.smooth hg (fun _ _ _ _ ha => z.joint hg fair z.toRoutes _ _ _ ha) k x
  exact ((s _).add (s _)).add ((s _).add (s _))

variable [IntegrationTheory]

lemma motion_lip (hg : Reel h dw w g) (x y) :
    size (motion h g x - motion h g y) ≤ h.d ^ s 630 * size (x-y) := by
  unfold motion
  apply (four_diff _ _ (fun k => z.flash_lip hg k x y)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
  ksolve (dial := z.dial) []

lemma shift (hg : Reel h dw w g) (x) :
    size (motion h g x) ≤ h.d ^ s 630 * |h.level x| := by
  rcases z.acts x with hz|⟨m,e,a,b,ha,l,hb,eq⟩
  · rw [hz,Cart.size_zero]
    exact mul_nonneg (pow_nonneg z.dial.1.le _) (abs_nonneg _)
  rw [eq hg,Cart.size_smul]
  apply (mul_le_of_le_one_left (Cart.size_nonneg _) hb).trans
  apply (z.rel hg z.toRoutes m e ha).trans
  rw [l, div_eq_inv_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (mul_le_mul_of_nonneg_left z.dep (pow_nonneg z.dial.1.le _)).trans
  ksolve (dial := z.dial) []

end Script

/-! ## Rendering

The raw formulas are global; off the scene the raw iris is
actually zero eventually, protecting us from unreadable
intermediate results.
-/

section

def hingeRaw : Leg → ℝ
  | .right => 0
  | .north => Real.pi/2
  | .left => Real.pi
  | .south => 3*Real.pi/2

variable (r : Hall ℝ)

def loRaw : Leg → ℝ
  | .right => -r.ann.offR
  | .north => r.ann.offR
  | .left => Real.pi - r.ann.offL
  | .south => Real.pi + r.ann.offL

def hiRaw : Leg → ℝ
  | .right => r.ann.offR
  | .north => Real.pi - r.ann.offL
  | .left => Real.pi + r.ann.offL
  | .south => 2*Real.pi - r.ann.offR

def leftRaw (k : Leg) (θ : ℝ) := r.ann.a * (θ - loRaw r k)
def rightRaw (k : Leg) (θ : ℝ) := r.ann.a * (hiRaw r k - θ)

def centerRaw (k : Leg) := frameRaw r.ann.toSpine (hingeRaw k)

def irisRaw (x : Vec4 ℝ) :=
  let t := (r.d ^ s 612)⁻¹ * r.level x
  Real.smoothTransition (3-t) * Real.smoothTransition (3+t)

def bladeRaw (k : Leg) (θ : ℝ) :=
  let c := 2 / (r.d ^ s 611)
  Real.smoothTransition (c * leftRaw r k θ) *
    Real.smoothTransition (c * rightRaw r k θ)

def sensorRaw : Sensor ℝ := ⟨fun k x =>
  let q := centerRaw r k x
  irisRaw r x * max 0 (min (leftRaw r k (q 3)) (rightRaw r k (q 3)))⟩

end

def flashRaw (d : Decoder) (τ : ℝ) (r : Hall ℝ) (g : Background ℝ)
    (k : Leg) (x : Vec4 ℝ) :=
  let q := centerRaw r k x
  let m := (pick k).1
  let e := (pick k).2
  let a := d r (FlightTheory.printer.raw τ r m) m e q
  (irisRaw r x * bladeRaw r k (q 3)) • (rawZ τ r g m e a - x)

def motionRaw (d : Decoder) (τ : ℝ) (r : Hall ℝ) (g : Background ℝ) (x) :=
  four (fun k => flashRaw d τ r g k x)

section
omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]

lemma hinge_reads (k : Leg) : Reads k.hinge (hingeRaw k) := by
  cases k
  · exact .zero
  · exact pi_reads.div (.ofNat 2) (by norm_num)
  · exact pi_reads
  · exact ((Reads.ofNat 3).mul pi_reads).div (.ofNat 2) (by norm_num)

variable {r : Hy (Hall ℝ)} (link : h.ann.Link r.ann)
include link

lemma lo_reads (k : Leg) : Reads (k.lo A) (loRaw r k) := by
  cases k
  · exact link.offR.neg
  · exact link.offR
  · exact pi_reads.sub link.offL
  · exact pi_reads.add link.offL

lemma hi_reads (k : Leg) : Reads (k.hi A) (hiRaw r k) := by
  cases k
  · exact link.offR
  · exact pi_reads.sub link.offL
  · exact pi_reads.add link.offL
  · exact ((Reads.ofNat 2).mul pi_reads).sub link.offR

lemma left_reads (k : Leg) {θ} {θ' : Hy ℝ} (rθ : Reads θ θ') :
    Reads (left h k θ) (leftRaw r k θ') :=
  link.a.mul (rθ.sub (lo_reads link k))

lemma right_reads (k : Leg) {θ} {θ' : Hy ℝ} (rθ : Reads θ θ') :
    Reads (right h k θ) (rightRaw r k θ') :=
  link.a.mul ((hi_reads link k).sub rθ)

end

variable {r : Hy (Hall ℝ)} {x : K4} {x' : Hy (Vec4 ℝ)}

namespace Rig

variable (z : Rig h dw) (rd : Reads h.d r.d) (link : h.ann.Link r.ann)
include z rd link

lemma depth_reads (rx : Reads x x') :
    Reads ((tip h)⁻¹ * h.level x) ((r.d ^ s 612)⁻¹ * r.level x') :=
  ((rd.pow _).inv z.tip_pos.ne').mul (link.a.mul ((link.pitch trivial rx).sub link.pdag))

lemma iris_reads (rx : Reads x x') : Reads (iris h x) (irisRaw r x') := by
  have t := z.depth_reads rd link rx
  exact (((Reads.ofNat 3).sub t).smoothTransition).mul
    (((Reads.ofNat 3).add t).smoothTransition)

lemma blade_reads (k : Leg) {θ} {θ' : Hy ℝ} (rθ : Reads θ θ') :
    Reads (blade h k θ) (bladeRaw r k θ') := by
  have c := (Reads.ofNat 2).div (rd.pow (s 611)) z.gap_pos.ne'
  exact ((c.mul (left_reads link k rθ)).smoothTransition).mul
    ((c.mul (right_reads link k rθ)).smoothTransition)

lemma iris_off (hx : ¬Scene h x) (rx : Reads x x') :
    3 * tip h ≤ |h.level x| ∧ Ev (irisRaw r x' = 0) := by
  have t : 3 * tip h < |h.level x| :=
    lt_trans (by linarith only [z.tip_pos]) (lt_of_not_ge hx)
  have u : 3 < |(tip h)⁻¹ * h.level x| := by
    rwa [abs_mul, abs_of_pos (inv_pos.mpr z.tip_pos), inv_mul_eq_div, lt_div_iff₀ z.tip_pos]
  refine ⟨t.le, ((Reads.ofNat 3).ev_lt (z.depth_reads rd link rx).abs u).mono ?_⟩
  intro i v
  unfold irisRaw
  rcases le_abs.mp v.le with vp|vn
  · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr vp)) _
  · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith only [vn]))

variable [GenericTheory]

omit rd in
lemma center_reads (hx : Scene h x) (rx : Reads x x') (k) :
    ∃ q, Window h k x q ∧ Reads q (centerRaw r k x') := by
  obtain ⟨q,hq,rq⟩ := frame_reads link.toLink z.reg.toRegular (hinge_reads k) (z.tube hx) rx
  exact ⟨q,window hx hq,rq⟩

lemma sensor_link (k) : Models ((sensor h).edge k) ((sensorRaw r).edge k) := by
  intro x _ x' rx
  by_cases hx : Scene h x
  · obtain ⟨q,hq,rq⟩ := z.center_reads link hx rx k
    rw [z.edge_eq hq]
    exact (z.iris_reads rd link rx).mul (Reads.zero.max
      ((left_reads link k (rq.apply 3)).min (right_reads link k (rq.apply 3))))
  · obtain ⟨t,u⟩ := z.iris_off rd link hx rx
    rw [z.edge_far t k]
    exact Reads.zero.congr (u.mono (fun e => by simp [sensorRaw,e]))

end Rig

namespace Script
variable [GenericTheory] [ArcTheory] [MatchAPI] [ShootAPI] (z : Script h dw d)

section
variable (hg : Reel h dw w g) (rd : Reads h.d r.d) (link : h.ann.Link r.ann)
variable {g' : Hy (Background ℝ)} (model : Models g g') {τ : Hy ℝ} (hf : Fine w τ)
include z hg rd link model hf

lemma flash_reads (rx : Reads x x') (k) :
    Reads (flash h g k x) (flashRaw d τ r g' k x') := by
  by_cases hx : Scene h x
  · obtain ⟨q,hq,rq⟩ := z.center_reads link hx rx k
    let m := (pick k).1
    let e := (pick k).2
    have leg : m.leg e = k := picked k
    have hq' : Window h (m.leg e) x q := by rwa [leg]
    have eq := z.flash_eq hg hq'
    rw [z.cue_drift hq', leg] at eq
    rw [eq]
    have rc := z.readCue hq' link (z.table_link rd link (z.pays hg) hf m) rq
    have rZ := z.Z_reads hg rd link model hf m e (z.circleCue hq') rc
    exact ((z.iris_reads rd link rx).mul (z.blade_reads rd link k (rq.apply 3))).smul (rZ.sub rx)
  · obtain ⟨t,u⟩ := z.iris_off rd link hx rx
    rw [z.flash_far t]
    exact Reads.zero.congr (u.mono (fun eq => by simp [flashRaw,eq]))

lemma motion_link : Models (motion h g) (motionRaw d τ r g') := by
  intro x _ x' rx
  have rf := z.flash_reads hg rd link model hf rx
  exact ((rf _).add (rf _)).add ((rf _).add (rf _))

end

include z
lemma motion_lifts (hg : Reel h dw w g) : Lifts (motion h g) := by
  obtain ⟨_,rd,link⟩ := z.raw_exists
  obtain ⟨_,model⟩ := hg.width.lifts
  obtain ⟨_,hf⟩ := exists_fine w
  exact ⟨_,z.motion_link hg rd link model hf⟩

lemma light [IntegrationTheory] (hg : Reel h dw w g) : Light (motion h g) where
  small := z.small hg
  lifts := z.motion_lifts hg
  lip := by
    intro x _ y _
    apply (z.motion_lip hg x y).trans
    apply mul_le_mul_of_nonneg_right _ (Cart.size_nonneg _)
    simp only [map_div₀,map_one,map_ofNat]
    ksolve (dial := z.dial) []

end Script

/-! ## Studio -/

omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] in
lemma dif_bound [GenericTheory] {F : K4 → K4} {c : K}
    (lip : ∀ x y, size (F x - F y) ≤ c * size (x-y))
    {x v b} (hb : HasDifZ F x v b) :
    size b ≤ c * size v := by
  by_contra! he
  obtain ⟨p,hp⟩ := exists_low (sub_pos.mpr he).ne'
  obtain ⟨r,hr⟩ := hb (p+1)
  let t := mon r
  have ht : 0 < t := mon_pos r
  let a := t⁻¹ • (F (x + t • v) - F x)
  have h : size (b-a) < size b - c * size v := by
    rw [← neg_sub, Cart.size_neg, ← abs_of_pos (sub_pos.mpr he)]
    exact (le_abs_self _).trans_lt ((Cart.high_size.mpr
      ((hr t (.mon _) ht.ne').high (lt_add_one p))).abs_lt hp)
  have ha : size a ≤ c * size v := by
    rw [Cart.size_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
    apply (lip _ _).trans
    rw [add_sub_cancel_left, Cart.size_smul, abs_of_pos ht, mul_left_comm]
  exact (lt_irrefl (size b)) (calc
    size b ≤ size (b-a) + size a := by simpa using Cart.size_add_le (b-a) a
    _ < _ := by linarith only [h,ha])

def camera (d : Decoder) : Camera where
  sensor := sensor
  sensorRaw := sensorRaw
  move h g := lens (motion h g)
  moveRaw τ r g := lensRaw (motionRaw d τ r g)

namespace Script
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [MatchAPI] [ShootAPI]
variable (z : Script h dw d)
include z

lemma projects (hg : Reel h dw w g) : Projects h g (lens (motion h g)) where
  left := (z.light hg).left
  right := (z.light hg).right
  hol x := HolAt.id.add (z.motion_hol hg x)
  rev_hol := (z.light hg).hol_rev (z.motion_hol hg)
  lip x y := by simpa [lens] using z.motion_lip hg x y
  dif x v hv := by
    change size (difZ (fun y => y + motion h g y) x v - v) ≤ _
    rw [HolAt.id.difZ_add (z.motion_hol hg x), difZ_id, add_sub_cancel_left]
    exact (dif_bound (z.motion_lip hg) ((z.motion_hol hg x).hasDifZ v)).trans
      (mul_le_of_le_one_right (pow_nonneg z.dial.1.le _) hv)
  near hx hc := by simp [lens,z.motion_near hg hx hc]
  far hx := by simp [lens,z.motion_far hx]
  shift x := by
    simp only [lens,add_sub_cancel_left]
    apply (z.shift hg x).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    ksolve (dial := z.dial) []
  level x := by
    apply (z.toRig.level_lip _ _).trans
    simp only [lens,add_sub_cancel_left]
    apply (mul_le_mul_of_nonneg_left (z.shift hg x) z.toll_pos.le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    ksolve (dial := z.dial) []

theorem studio : Studio h dw (camera d) where
  sensor := z.sensor_good
  sensor_link rd link := z.sensor_link rd link
  rules := z.rules
  circuit _ := z.circuit
  projects := z.projects
  shadow := z.shadow
  compare hg hg' n hε x := by
    simpa only [camera, lens, add_sub_add_left_eq_sub] using z.compare hg hg' n hε x
  link := by
    intro w g hg r rd link g' model τ hf
    exact (z.light hg).link (z.motion_link hg rd link model hf)
  joint hg fair := Light.joint_rev (fun v => z.light (hg v)) (z.motion_joint hg fair)

end Script

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre

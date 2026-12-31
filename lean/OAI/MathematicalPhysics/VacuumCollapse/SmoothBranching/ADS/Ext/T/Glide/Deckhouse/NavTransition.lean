module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse.NavWarp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Gaussian chart transitions

The two inputs are a loop chart (plain), and a normal chart about
a fixed pitch. At a common glider the two lenses straighten the
meridian loop onto the same ray family. Since each warp differs
from identity by a Lipschitz-small term, we control transition
errors by distance from the glider. We also set up the clipped
radial coordinate on the meridian plane.

* With `outR`, `backR` as the raw Gauss fields, `Pilot.Loaded.normal`
  verifies the `NormalMap` conclusions of Board. The common meridian
  and fiber data (`Cross`) give a symmetric test: whenever that
  test passes, both transitions are exact and have Pass bounds.
  In each direction separately, we show there always exists such
  a correspondence, and one with small errors (`outward`,
  `inward`).
* For clipped pitch (`dialR`) we prove the meridian part of
  the `Position` conclusions. For instance: the gradient, from
  the warp's Lipschitz constants via directional differentiation;
  `vertical`, the private vertical monotonicity.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix KArith

section

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Swift

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

variable [Zoom]

local notation "Z" => KV 2
local notation "X" => KV 4

lemma det_left [ArcTheory] {f g : X → X} {x : X} (hf : HolAt f x)
    (hg : HolAt g (f x)) (h : ∀ᶠ y in nhdsZ x, g (f y) = y) :
    (jac f x).det ≠ 0 := by
  have e : jac f x = LinearMap.toMatrix' hf.difZLinear := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact hf.difZ_apply i _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine LeftInverse.injective (g:=difZ g (f x)) fun v => ?_
  rw [e, LinearMap.toMatrix'_mulVec, hf.difZLinear_apply, ← hg.difZ_comp hf]
  exact (difZ_congr h v).trans (difZ_id x v)

/-- Find aligned polar coordinates on switching lenses. -/
lemma align {σ w} (l k : Warp σ w)
    {a b} (ha : |a| < K.real σ) (hb : |b| < K.real σ)
    {z m : Z} {r d s}
    (lm : l.map a m = ray d s) (km : k.map b m = ray d s)
    (hit : l.map a z = ray r s) (hr : 0.99 ≤ 1+r) (rd : |r-d| ≤ 1) :
    ∃ u t, k.map b z = ray u t ∧ |u-r| ≤ |r-d|/10 ∧ |t-s| ≤ |r-d|/10 := by
  have gap := l.inverse ha z m
  rw [hit, lm] at gap
  have e : size (k.map b z - ray r s) ≤ 1/1000 * |r-d| := by
    rw [← hit, show k.map b z - l.map a z =
      ((k.map b z-z)-(k.map b m-m)) - ((l.map a z-z)-(l.map a m-m)) by rw [km, lm]; abel]
    apply (size_sub ..).trans
    karith [l.error ha z m, k.error hb z m, gap, ray_gap r d s, abs_nonneg (r-d)]
  let u := length2 (k.map b z) - 1
  have bnd : |u-r| ≤ |r-d|/10 := by
    have len := length_lip (k.map b z) (ray r s)
    rw [length_ray (by karith [hr])] at len
    rw [show u-r = length2 (k.map b z) - (1+r) from sub_sub ..]
    karith [len, e, abs_nonneg (r-d)]
  have up : 0 < 1+u := by karith [hr, (abs_le.mp bnd).1, rd]
  obtain ⟨v, hv⟩ := ray_exists (k.map b z)
  obtain ⟨t, ht, h⟩ := ray_close (a:=s) (s:=v) hr up
  change ray u v = _ at hv
  rw [hv] at h
  refine ⟨u, t, by rw [ray, ht]; exact hv.symm, bnd, ?_⟩
  karith [h, e, abs_nonneg (r-d)]

def drift {R : Type} [Field R] (d : Roll R) (b : Boost R) (p n s) :=
  let v := d.pos p n s
  vec2 (b.ut * v 0) (b.uz * v 0 + b.vz * v 1)

def join {R : Type} (x : Fin 2 → R) := vec4 (x 0) (x 1)

section
variable (u : Pin) (o : ℝ) (d : Roll ℝ)

def baseR (z : V 2) :=
  Lens.straighten (rim u) (line u.P o d .plain) (0, z)
def bounceR (p) (z : V 2) :=
  Lens.straighten (rim u) (line u.P o d .normal) (p-u.P, z)

def outR (b : Boost ℝ) : ℝ × V 4 → V 4 := fun (p, z) =>
  let h := baseR u o d (d.z p (z 2) (z 3))
  join (top2 z + drift d b p (z 2) (z 3)) (u.P-o*(radius h-1)) (yawR (z 3) h)

def backR (b : Boost ℝ) : ℝ × V 4 → V 4 := fun (p, q) =>
  let h := bounceR u o d p (d.z (q 2) 0 (q 3))
  let n := p-u.P+o*(radius h-1)
  let s := yawR (q 3) h
  join (top2 q - drift d b p n s) n s

end

lemma tear (x : X) : join (top2 x) (x 2) (x 3) = x := by ext i; fin_cases i <;> rfl
lemma top_join (x : Z) (y z) : top2 (join x y z) = x := by ext i; fin_cases i <;> rfl

namespace Pilot

variable [Request] [Design] [Block] [Loop] (c : Pilot)
local notation "P" => c.u.ref
local notation "W" => c.u.wide
local notation "O" => c.b.orient
local notation "S" => K.real (rim c.u)
local notation "B" => Board.cost c.w

lemma nn : 0 ≤ c.w := c.rig.sizes.width

def baseDepth (q : K) := O*(P-q)
def bounceDepth (p n : K) := O*(n-(p-P))

lemma base_len (q) : |c.baseDepth q| = |q-P| := by
  rw [baseDepth, abs_mul, c.abs_o, one_mul, abs_sub_comm]

lemma base_inv (q) : P-O*c.baseDepth q = q := by
  unfold baseDepth; rcases c.rig.sizes.orient with e|e <;> rw [e] <;> karith

lemma bounce_inv (p n) : p-P+O*c.bounceDepth p n = n := by
  unfold bounceDepth; rcases c.rig.sizes.orient with e|e <;> rw [e] <;> karith

lemma baseline (p) : c.bounceDepth p 0 = c.baseDepth p := by
  unfold bounceDepth baseDepth; karith

lemma base_gap (q p) : |c.baseDepth q - c.baseDepth p| = |p-q| := by
  rw [baseDepth, baseDepth, ← mul_sub, abs_mul, c.abs_o, one_mul, sub_sub_sub_cancel_left]

lemma bounce_gap (p n) : |c.bounceDepth p n - c.baseDepth p| = |n| := by
  rw [← c.baseline, bounceDepth, bounceDepth, ← mul_sub, abs_mul, c.abs_o, one_mul,
    sub_sub_sub_cancel_right, sub_zero]

/-- Radius in the inner half-annulus. -/
def Inner (r : K) := |r| ≤ S/2

variable {p n q r : K}

lemma inner {r} (h : |r| ≤ 5*W) : c.Inner r :=
  h.trans (by karith [c.span])

lemma zero : c.Inner 0 :=
  c.inner (by simpa using mul_nonneg (by karith : (0:K) ≤ 5) c.positive.le)

namespace Inner
variable {c} (h : c.Inner r)

include h

lemma le : |r| ≤ S/2 := h

lemma lt : |r| < S := h.le.trans_lt (by karith [c.span, c.positive])

lemma small : |r| ≤ 0.001 := h.le.trans (by karith [c.span, c.tiny])

lemma lo : 0.99 ≤ 1+r := by karith [(abs_le.mp h.small).1]

lemma pos : 0 < 1+r := (by karith : (0:K) < 0.99).trans_le h.lo

lemma half : 1/2 ≤ 1+r := (by karith : (1:K)/2 ≤ 0.99).trans h.lo

lemma hi : 1+r ≤ 5 := by karith [(abs_le.mp h.small).2]

end Inner

lemma plainRoom (hq : c.Inner (c.baseDepth q)) : c.Room q 0 :=
  ⟨(c.base_len q).symm.le.trans (hq.le.trans (by karith [c.span, c.positive])),
    c.zero.le.trans (by karith [c.span, c.positive])⟩

lemma bounceRoom (hp : c.Inner (p-P)) (hn : c.Inner (c.bounceDepth p n)) : c.Room p n := by
  have a := c.point .normal hp.lt.le hn.lt.le
  simpa only [station, height, add_sub_cancel, c.bounce_inv] using a

/-- Coordinates match geometrically: `z` in the normal chart about
pitch `p`, and `y` in the plain chart, with compatible angle
branches. -/
structure Cross (p : K) (z y : X) : Prop where
  at_glider : c.Inner (p-P)
  normal : c.Inner (c.bounceDepth p (z 2))
  plain : c.Inner (c.baseDepth (y 2))
  gap : |y 3 - z 3| ≤ 2
  pos : c.r.z (y 2) 0 (y 3) = c.r.z p (z 2) (z 3)
  fiber : top2 y = top2 z + drift c.r c.b.boost p (z 2) (z 3)

lemma reverse (h : c.Room p n) (s) : c.r.z p n (-s) = revZ (c.r.z p n s) := by
  unfold Roll.z
  rw [(c.follows.rev (c.full h)).pos]; rfl

lemma turn (h : c.Room p n) (s) {d} (hd : Turn d) : c.r.pos p n (s+d) = c.r.pos p n s :=
  funext fun i => c.follows.loops (c.full h) _ hd (.pos i) s

lemma turn_z (h : c.Room p n) (s) {d} (hd : Turn d) : c.r.z p n (s+d) = c.r.z p n s := by
  unfold Roll.z
  rw [c.turn h s hd]

variable {z y : X}

namespace Cross
variable {c} (h : c.Cross p z y)
include h

lemma bare : c.Room (y 2) 0 := c.plainRoom h.plain
lemma wall : c.Room p (z 2) := c.bounceRoom h.at_glider h.normal

lemma reverse : c.Cross p (Glide.flip z) (Glide.flip y) := by
  have top (x) : top2 (Glide.flip x) = -top2 x := by ext i; fin_cases i <;> rfl
  refine ⟨h.at_glider, h.normal, h.plain, ?_, ?_, ?_⟩
  · show |-y 3 - -z 3| ≤ 2
    simpa only [neg_sub_neg, abs_sub_comm (z 3)] using h.gap
  · show c.r.z (y 2) 0 (-y 3) = c.r.z p (z 2) (-z 3)
    rw [c.reverse h.bare, c.reverse h.wall, h.pos]
  rw [top, top, h.fiber]
  change _ = -top2 z + drift _ _ p (z 2) (-z 3)
  unfold drift
  rw [(c.follows.rev (c.full h.wall)).pos]
  ext i; fin_cases i <;> simp [Roll.reflect, add_comm]

lemma translate (v : X) (hv : v 2 = 0) (d : Turn (v 3)) : c.Cross p (z+v) (y+v) := by
  have top (x) : top2 (x+v) = top2 x + top2 v := by ext i; fin_cases i <;> rfl
  refine ⟨h.at_glider, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, hv, add_zero]
  · exact h.normal
  · exact h.plain
  · rw [add_sub_add_right_eq_sub]; exact h.gap
  · rw [c.turn_z h.bare _ d, c.turn_z h.wall _ d, h.pos]
  rw [top, top, h.fiber]
  unfold drift; rw [c.turn h.wall _ d]
  exact add_right_comm ..

end Cross

def Cabin (p : K) (z : X) := |p-P| ≤ W ∧ |z 2| ≤ W
def Inlet (p : K) (y : X) := |p-P| ≤ W ∧ |p-y 2| ≤ W

lemma baseline_inner (hp : |p-P| ≤ W) :
    c.Inner (p-P) ∧ c.Inner (c.baseDepth p) ∧ c.Inner (c.bounceDepth p 0) := by
  have a := c.inner (hp.trans (by karith [c.positive]))
  have b : c.Inner (c.baseDepth p) := (c.base_len p).le.trans a.le
  exact ⟨a, b, by rwa [c.baseline]⟩

lemma inner_near {r} (hp : |p-P| ≤ W) (hr : |r - c.baseDepth p| ≤ W) :
    c.Inner r ∧ |r - c.baseDepth p| ≤ 1 ∧
    ∀ u, |u-r| ≤ |r - c.baseDepth p|/10 → c.Inner u := by
  have k : |r| ≤ 2*W := by
    karith [hp, hr, c.base_len p, abs_sub_abs_le_abs_sub r (c.baseDepth p)]
  refine ⟨c.inner (by karith [k, c.positive]),
    by karith [hr, c.tiny], fun u hu => c.inner ?_⟩
  karith [hu, hr, k, abs_sub_abs_le_abs_sub u r, c.positive]

lemma swap (p n q) :
    |c.baseDepth q - c.bounceDepth p n| = |q-(p-n)| := by
  rw [baseDepth, bounceDepth, ← mul_sub, abs_mul, c.abs_o, one_mul, abs_sub_comm q]
  congr 1
  karith

variable [ArcTheory] [TransferTheory]

def base := (c.warp .plain).map 0
def bounce (p) := (c.warp .normal).map (p-P)

lemma base_action (hq : c.Inner (c.baseDepth q)) (s) :
    c.base (c.r.z q 0 s) = ray (c.baseDepth q) s := by
  have a := (c.warp .plain).forwards c.zero.lt hq.lt s
  change c.base (c.r.z (P-O*c.baseDepth q) 0 s) = _ at a
  rwa [c.base_inv] at a

lemma bounce_action (hp : c.Inner (p-P)) (hn : c.Inner (c.bounceDepth p n)) (s) :
    c.bounce p (c.r.z p n s) = ray (c.bounceDepth p n) s := by
  have a := (c.warp .normal).forwards hp.lt hn.lt s
  change c.bounce p (c.r.z (P+(p-P)) (p-P+O*c.bounceDepth p n) s) = _ at a
  rwa [add_sub_cancel, c.bounce_inv] at a

lemma bounce_baseline (hp : c.Inner (p-P)) (h : c.Inner (c.bounceDepth p 0)) (s) :
    c.bounce p (c.r.z p 0 s) = ray (c.baseDepth p) s := by
  rw [c.bounce_action hp h, c.baseline]

lemma outward (h : c.Cabin p z) :
    ∃ y, c.Cross p z y ∧ |y 2 - (p-z 2)| ≤ |z 2|/10 ∧ |y 3 - z 3| ≤ |z 2| := by
  obtain ⟨hp, hb, hc⟩ := c.baseline_inner h.1
  obtain ⟨hn, h₁, H⟩ := c.inner_near h.1 ((c.bounce_gap ..).le.trans h.2)
  obtain ⟨u, t, e, hu, ht⟩ := align _ _ hp.lt c.zero.lt
    (c.bounce_baseline hp hc (z 3)) (c.base_action hb _) (c.bounce_action hp hn _) hn.lo h₁
  let q := P-O*u
  have eq : c.baseDepth q = u := by
    simpa [depth, station, height, q, baseDepth] using
      depth_station («P»:=P) c.rig.sizes.orient .plain 0 u
  have hq : c.Inner (c.baseDepth q) := by rw [eq]; exact H u hu
  have ht' := ht.trans (show _ ≤ 2 by karith [h₁])
  refine ⟨join (top2 z + drift c.r c.b.boost p (z 2) (z 3)) q t,
    ⟨hp, hn, hq, ht', ?_, top_join ..⟩, ?_, ?_⟩
  · apply (c.warp .plain).injective c.zero.lt
    exact (c.base_action hq t).trans (eq ▸ e.symm)
  · rw [← eq, c.swap, c.bounce_gap] at hu
    exact hu
  rw [c.bounce_gap] at ht; exact ht.trans (by karith [abs_nonneg (z 2)])

lemma inward (h : c.Inlet p y) :
    ∃ z, c.Cross p z y ∧ |z 2 - (p-y 2)| ≤ |p-y 2|/10 := by
  obtain ⟨hp, hb, hc⟩ := c.baseline_inner h.1
  obtain ⟨hn, h₁, H⟩ := c.inner_near h.1 ((c.base_gap ..).le.trans h.2)
  obtain ⟨u, t, e, hu, ht⟩ := align _ _ c.zero.lt hp.lt
    (c.base_action hb (y 3)) (c.bounce_baseline hp hc _) (c.base_action hn _) hn.lo h₁
  let n := p-P+O*u
  have eq : c.bounceDepth p n = u := by
    simpa [depth, station, height, n, bounceDepth] using
      depth_station («P»:=P) c.rig.sizes.orient .normal (p-P) u
  have hq : c.Inner (c.bounceDepth p n) := by rw [eq]; exact H u hu
  have ht' := ht.trans (show _ ≤ 2 by karith [h₁])
  rw [abs_sub_comm] at ht'
  refine ⟨join (top2 y - drift c.r c.b.boost p n t) n t, ⟨hp, hq, hn, ht', ?_, ?_⟩, ?_⟩
  · apply (c.warp .normal).injective hp.lt
    exact ((c.bounce_action hp hq t).trans (eq ▸ e.symm)).symm
  · rw [top_join]; exact (sub_add_cancel _ _).symm
  rw [← eq, abs_sub_comm, c.swap, c.base_gap,
      show y 2-(p-n) = n-(p-y 2) by karith] at hu
  exact hu

/-! ## Costs of switching charts -/

lemma passBase {v} (h : c.Inner (length2 (c.base v) - 1)) :
    Pass (2*(2*c.w)) c.base (baseR c.u c.o c.raw) v :=
  have I := Pass.id v le_rfl
  ((Pass.const le_rfl (.zero (A:=K))).pair I).pre ((c.warp .plain).pass c.zero h)

lemma passBounce {v} (hp : c.Inner (p-P)) (h : c.Inner (length2 (c.bounce p v) - 1)) :
    Pass (2*(2*c.w)) (uncurry c.bounce) (uncurry (bounceR c.u c.o c.raw)) (p, v) :=
  have I := Pass.id (p, v) le_rfl
  ((I.fst.sub (.const le_rfl (.real c.u.P))).pair I.snd).pre ((c.warp .normal).pass hp h)

omit [TransferTheory] in
lemma passDrift {b : Hy (Boost ℝ)} (hb : c.b.boost.Link b) (h : c.Room p n) (s) :
    Pass (2*c.w+c.w) (fun x => drift c.r c.b.boost x.1 x.2.1 x.2.2)
      (fun x => drift c.raw b x.1 x.2.1 x.2.2) (p, n, s) :=
  have a := (c.pos h s).apply 0
  have b := (c.pos h s).apply 1
  Pass.v2 (a.boost c.nn hb.ut c.rig.sizes.ut.val)
    ((a.boost c.nn hb.uz c.rig.sizes.uz.val).add (b.boost c.nn hb.vz c.rig.sizes.vz.val))

def out : K × X → X := fun (p, z) =>
  let h := c.base (c.r.z p (z 2) (z 3))
  join (top2 z + drift c.r c.b.boost p (z 2) (z 3)) (P-O*(length2 h-1)) (yaw (z 3) h)

def back : K × X → X := fun (p, q) =>
  let h := c.bounce p (c.r.z (q 2) 0 (q 3))
  let n := p-P+O*(length2 h-1)
  let s := yaw (q 3) h
  join (top2 q - drift c.r c.b.boost p n s) n s

lemma cross_out {b : Hy (Boost ℝ)} (hb : c.b.boost.Link b) (h : c.Cross p z y) :
    c.out (p, z) = y ∧ Pass B c.out (outR c.u c.o c.raw b) (p, z) := by
  have ray := (congrArg c.base h.pos.symm).trans (c.base_action h.plain _)
  have len := (congrArg length2 ray).trans (length_ray h.plain.pos _)
  constructor
  · unfold out; dsimp only
    rw [len, add_sub_cancel_left, c.base_inv, ray, yaw_eq h.plain.half h.plain.hi h.gap,
        ← h.fiber, tear]
  have base := c.passBase (v:=c.r.z p (z 2) (z 3)) (by rw [len, add_sub_cancel_left]; exact h.plain)
  have lenP := pass_length (h.plain.half.trans len.ge) (len.le.trans h.plain.hi)
  have yawP : Pass 0 (uncurry yaw) (uncurry yawR) (z 3, c.base (c.r.z p (z 2) (z 3))) := by
    rw [ray]; exact pass_yaw h.plain.half h.plain.hi h.gap
  have I := Pass.id (p, z) le_rfl
  have ask := I.fst.pair ((I.snd.apply 2).pair (I.snd.apply 3))
  have F := (((ask.pre (c.path h.wall (z 3))).via base).mono
    (v:=B) (by unfold Board.cost; karith [c.nn]))
  have j := (I.mono F.nonneg).snd
  have rad := ((F.post lenP).sub (.const F.nonneg .one)).cmul c.read_o c.price_o
  have depth := (Pass.const F.nonneg (.real c.u.P)).sub rad
  have rot := ((j.apply 3).pair F).post yawP
  have walk := ask.pre (c.passDrift hb h.wall (z 3))
  have top := (Pass.v2 (j.apply 0) (j.apply 1)).add
    (walk.mono (by unfold Board.cost; karith [c.nn]))
  have E := Pass.v4 (top.apply 0) (top.apply 1) depth rot
  exact E

lemma cross_back {b : Hy (Boost ℝ)} (hb : c.b.boost.Link b) (h : c.Cross p z y) :
    c.back (p, y) = z ∧ Pass B c.back (backR c.u c.o c.raw b) (p, y) := by
  let H := c.bounce p (c.r.z (y 2) 0 (y 3))
  have ray : H = _ := (congrArg (c.bounce p) h.pos).trans (c.bounce_action h.at_glider h.normal _)
  have gap : |z 3-y 3| ≤ 2 := (abs_sub_comm ..).le.trans h.gap
  have len := (congrArg length2 ray).trans (length_ray h.normal.pos _)
  have n : p-P+O*(length2 H-1) = z 2 := by rw [len, add_sub_cancel_left, c.bounce_inv]
  have s : yaw (y 3) H = z 3 := by rw [ray, yaw_eq h.normal.half h.normal.hi gap]
  constructor
  · unfold back; dsimp only
    unfold H at n s
    rw [n, s, h.fiber, add_sub_cancel_right, tear]
  have bounce := c.passBounce (v:=c.r.z (y 2) 0 (y 3)) h.at_glider
    (by change c.Inner (length2 H-1); rw [len, add_sub_cancel_left]; exact h.normal)
  have lenP := pass_length (h.normal.half.trans len.ge) (len.le.trans h.normal.hi)
  have yawP : Pass 0 (uncurry yaw) (uncurry yawR) (y 3, H) := by
    rw [ray]; exact pass_yaw h.normal.half h.normal.hi gap
  have I := Pass.id (p, y) le_rfl
  have ask := (I.snd.apply 2).pair ((Pass.const le_rfl (.zero (A:=K))).pair (I.snd.apply 3))
  have F := ((I.fst.mono c.cost2).pair (ask.pre (c.path h.bare (y 3)))).via bounce
  have j := I.mono F.nonneg
  have rad := ((F.post lenP).sub (.const F.nonneg .one)).cmul c.read_o c.price_o
  have depth := (j.fst.sub (.const F.nonneg (.real c.u.P))).add rad
  have rot := ((j.snd.apply 3).pair F).post yawP
  have wall : c.Room p (p-P+O*(length2 H-1)) := by rw [n]; exact h.wall
  have walk := (j.fst.pair (depth.pair rot)).via (c.passDrift hb wall (yaw (y 3) H))
  have k := le_add_of_nonneg_right (a:=2*c.w + 2*(2*c.w)) (add_nonneg c.cost2 c.nn)
  have top := ((Pass.v2 (j.snd.apply 0) (j.snd.apply 1)).mono k).sub walk
  have E := Pass.v4 (top.apply 0) (top.apply 1) (depth.mono k) (rot.mono k)
  exact E.mono (by unfold Board.cost; karith [c.nn])

variable {c}

omit [TransferTheory] [ArcTheory] in
lemma Cross.shift (h : Cross c p z y) : Price (-B) (y-z) := by
  have pp (i) : Price (-c.w) (c.r.pos p (z 2) (z 3) i) :=
    (c.follows.reg (.pos i)).val (vec3 p (z 2) (z 3)) (c.full h.wall) _ mem_disc_self
  have k : -B ≤ -c.w+ -c.w := by unfold Board.cost; karith [c.nn]
  have j : -B ≤ 0 := by karith [k, c.nn]
  have e (x) (hx : |x| ≤ 2) := (Shadows.ofNat 2).price.of_abs_le (hx.trans (le_abs_self _))
  have tiny : 2*S ≤ 2 := by karith [c.span, c.tiny]
  have y2 := (e _ (h.bare.1.trans tiny)).add (Price.real c.u.P)
  change Price 0 (y 2-P+P) at y2; rw [sub_add_cancel] at y2
  have top (i) : Price (-B) ((top2 y - top2 z) i) := by
    rw [h.fiber, add_sub_cancel_left]
    fin_cases i
    · exact (c.rig.sizes.ut.val.mul (pp 0)).mono k
    exact ((c.rig.sizes.uz.val.mul (pp 0)).add (c.rig.sizes.vz.val.mul (pp 1))).mono k
  intro i; fin_cases i
  · exact top 0
  · exact top 1
  · exact (y2.sub (e _ (h.wall.2.trans tiny))).mono j
  exact (e _ h.gap).mono j

/-- Gauss coordinates are read using these recipes. -/
structure Loaded (c : Pilot) (m : Hy Board.Maps) : Prop where
  read : Board.Read c.b m
  recipe : ∃ b : Hy (Boost ℝ), c.b.boost.Link b ∧ Ev (m.gauss = outR c.u c.o c.raw b ∧
    m.ungauss = backR c.u c.o c.raw b)

variable {m : Hy Board.Maps}

namespace Loaded

variable (l : c.Loaded m)
include l

lemma gauss (h : c.Cross p z y) : c.b.gauss p z = y ∧
    Pass B (uncurry c.b.gauss) m.gauss (p, z) := by
  obtain ⟨_, hb, e⟩ := l.recipe
  obtain ⟨r, k⟩ := c.cross_out hb h
  obtain ⟨f, g⟩ := k.replace e.left l.read.gauss
  exact ⟨g.trans r, f⟩

lemma ungauss (h : c.Cross p z y) : c.b.ungauss p y = z ∧
    Pass B (uncurry c.b.ungauss) m.ungauss (p, y) := by
  obtain ⟨_, hb, e⟩ := l.recipe
  obtain ⟨r, k⟩ := c.cross_back hb h
  obtain ⟨f, g⟩ := k.replace e.right l.read.ungauss
  exact ⟨g.trans r, f⟩

lemma outward (h : c.Cabin p z) :
    c.Cross p z (c.b.gauss p z) ∧ |c.b.gauss p z 2 - (p-z 2)| ≤ |z 2|/10 ∧
    |c.b.gauss p z 3 - z 3| ≤ |z 2| := by
  obtain ⟨_, k, a⟩ := c.outward h
  rw [(l.gauss k).1]; exact ⟨k, a⟩

lemma inward (h : c.Inlet p y) :
    c.Cross p (c.b.ungauss p y) y ∧ |c.b.ungauss p y 2 - (p-y 2)| ≤ |p-y 2|/10 := by
  obtain ⟨_, k, a⟩ := c.inward h
  rw [(l.ungauss k).1]; exact ⟨k, a⟩

end Loaded

section
omit [ArcTheory] [TransferTheory]
variable (c)

lemma cabin (h : (p, z) ∈ c.u.cabin) : c.Cabin p z :=
  let k : W/4 ≤ W := by karith [c.positive]
  ⟨h.1.le.trans k, h.2.le.trans k⟩

lemma near : c.b.near < W/4 := by
  karith [c.positive, c.rig.wide, c.rig.sizes.near_small]

lemma near_p (h : c.b.Near p) : |p-P| < W/4 := by
  unfold Spine.Near at h
  karith [abs_sub_le p c.b.p₀ P, c.rig.center, h, c.rig.wide, c.rig.sizes.near_small,
    c.positive]

lemma gdom (h : (p, z) ∈ c.b.gdom) : (p, z) ∈ c.u.cabin :=
  ⟨c.near_p h.1, h.2.trans c.near⟩

lemma inlet (h : (p, y) ∈ c.b.udom) : c.Inlet p y :=
  let k : W/4 ≤ W := by karith [c.positive]
  ⟨(c.near_p h.1).le.trans k, (abs_sub_comm ..).le.trans ((h.2.trans c.near).le.trans k)⟩

/-- Allow perturbations by High 0 without checking the size of `W`. -/
lemma quiet {x} (h : High 0 x) : |x| < W/10 :=
  have p : 0 < W/10 := div_pos c.positive (by karith)
  (h.abs_lt (((Shadows.real _).div (.ofNat 10) (by norm_num)).low
    (div_pos c.rig.tiny.1 (by norm_num : (0:ℝ)<10)).ne')).trans_eq (abs_of_pos p)

end

namespace Loaded
variable (l : c.Loaded m)
include l

/-! ## NormalMap -/

lemma into (h : (p, z) ∈ c.u.cabin) : c.b.gauss p z ∈ c.b.band := by
  have hy := (l.outward (c.cabin h)).2.1
  change |c.b.gauss p z 2 - c.b.p₀| < _
  rw [c.rig.wide]
  apply (abs_sub_le _ (p-z 2) _).trans_lt
  have hz : |z 2| < W/4 := h.2
  have k := abs_sub_le (p-z 2) p c.b.p₀
  rw [sub_sub_cancel_left, abs_neg] at k
  have u := abs_sub_le p P c.b.p₀
  rw [abs_sub_comm P] at u
  karith [hy, hz, k, u, c.rig.center, show |p-P| < W/4 from h.1, c.positive]

lemma fiber (h : (p, z) ∈ c.u.cabin) :
    top2 (c.b.gauss p z) =
      top2 z + c.b.boost.axes *ᵥ top2 (c.r.pos p (z 2) (z 3)) := by
  rw [(l.outward (c.cabin h)).1.fiber]
  congr 1
  ext i; fin_cases i <;>
    simp [Boost.axes, Matrix.mulVec, dotProduct, Fin.sum_univ_two, drift, top2]

lemma passOut {x} (h : x ∈ c.u.cabin) : Pass B (uncurry c.b.gauss) m.gauss x :=
  (l.gauss (l.outward (c.cabin h)).1).2

lemma passBack {x} (h : x ∈ c.b.udom) : Pass B (uncurry c.b.ungauss) m.ungauss x :=
  (l.ungauss (l.inward (c.inlet h)).1).2

lemma det (h : (p, z) ∈ c.u.cabin) : (jac (c.b.gauss p) z).det ≠ 0 := by
  have o : HolAt (uncurry c.b.gauss) (p, z) := ⟨_, (l.passOut h).hol⟩
  have k := c.cabin h
  have b : HolAt (uncurry c.b.ungauss) (p, c.b.gauss p z) :=
    ⟨_, (l.ungauss (l.outward k).1).2.hol⟩
  have i (x : X) : HolAt (fun y => (p, y)) x := (HolAt.const p).pair .id
  refine det_left (g:=c.b.ungauss p) (o.comp (i z)) (b.comp (i _)) ?_
  refine mem_nhdsZ.mpr ⟨0, fun x hx => ?_⟩
  have hx' : |x 2 - z 2| < W/10 := c.quiet ((mem_disc.mp hx).apply 2)
  have k' : c.Cabin p x :=
    ⟨k.1, by karith [hx', abs_sub_abs_le_abs_sub (x 2) (z 2),
      show |z 2| < W/4 from h.2, c.positive]⟩
  exact (l.ungauss (l.outward k').1).1

lemma cross (h : (p, z) ∈ c.b.gdom) : c.Cross p z (c.b.gauss p z) :=
  (l.outward (c.cabin (c.gdom h))).1

lemma normal : NormalMap c.b B where
  into h := l.into (c.gdom h)
  ungauss_gauss h := (l.ungauss (l.cross h)).1
  gauss_ungauss h := (l.gauss (l.inward (c.inlet h)).1).1
  gauss_slide h t r :=
    have t0 : Turn 0 := by simpa using (circle_equal 0 0).mp rfl
    (l.gauss ((l.cross h).translate ![t, r, 0, 0] rfl t0)).1
  gauss_flip h := (l.gauss (l.cross h).reverse).1
  gauss_deck h d := (l.gauss ((l.cross h).translate _ d.2.2.1 d.2.2.2)).1
  gauss_n h := (l.outward (c.cabin (c.gdom h))).2.1
  ungauss_n h := (l.inward (c.inlet h)).2
  gauss_s h := (l.outward (c.cabin (c.gdom h))).2.2
  gauss_reg := Pass.gather fun _ h => l.passOut (c.gdom h)
  ungauss_reg := Pass.gather fun _ h => l.passBack h
  gauss_shift h := (l.cross h).shift
  ungauss_shift h := by simpa using (l.inward (c.inlet h)).1.shift.neg
  gauss_det h := l.det (c.gdom h)

end Loaded
end Pilot

end

/-!
# A clipped pitch

Apply the ordinary radial deviation to meridian coordinates after
straightening; this gives the pitch extension by clipping in the
center and exterior.

-/

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Swift

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

local notation "Z" => KV 2
local notation "X" => KV 4

section
variable {R : Type} [Field R] [LinearOrder R]

def stop (h x : R) := min h (max (-h) x)

lemma stop_mono (h : R) : Monotone (stop h) :=
  fun _ _ e => min_le_min le_rfl (max_le_max le_rfl e)

variable [IsStrictOrderedRing R]

lemma stop_lip (h x y : R) : |stop h x - stop h y| ≤ |x-y| := by
  exact (abs_min_sub_min_le_max ..).trans (max_le (by simp) ((abs_max_sub_max_le_max ..).trans
    (max_le (by simp) le_rfl)))

variable {h x : R}

lemma stop_bound (hh : 0 ≤ h) (x) : |stop h x| ≤ h :=
  abs_le.mpr ⟨le_min (neg_le_self hh) (le_max_left ..), min_le_left ..⟩

lemma stop_eq (hx : |x| ≤ h) : stop h x = x := by
  obtain ⟨a, b⟩ := abs_le.mp hx
  rw [stop, max_eq_right a, min_eq_right b]

omit [IsStrictOrderedRing R] in
lemma stop_drop (hx : stop h x < h) : x ≤ stop h x := by
  unfold stop at *
  obtain e | e := min_lt_iff.mp hx
  · exact (lt_irrefl _ e).elim
  rw [min_eq_right e.le]; exact le_max_right ..

lemma stop_neg (hh : 0 ≤ h) (x) : stop h (-x) = -stop h x := by
  unfold stop
  rw [min_max_distrib_left, min_eq_right (neg_le_self hh),
    ← max_neg_neg, ← min_neg_neg, neg_neg]

lemma stop_lose (hx : |stop h x| < h) : stop h x = x := by
  have hh := (abs_nonneg _).trans hx.le
  obtain ⟨a, b⟩ := abs_lt.mp hx
  have k : stop h (-x) < h := by rwa [stop_neg hh, neg_lt]
  have l := stop_drop k
  rw [stop_neg hh, neg_le_neg_iff] at l
  exact le_antisymm l (stop_drop b)

end

variable [Zoom]

lemma read_stop {h x : K} {a b : Hy ℝ} (ha : Reads h a) (hb : Reads x b) :
    Reads (stop h x) (stop a b) :=
  ha.min (ha.neg.max hb)

lemma length_rev (x : Z) : length2 (revZ x) = length2 x := by
  simp [length2, revZ, dotProduct, Fin.sum_univ_two]

def dialR (u : Pin) (o : ℝ) (d : Roll ℝ) (v) :=
  u.P - o*stop (u.W+u.W/2) (radius (baseR u o d v) - 1)

lemma deriv_bound {n} {f : KV n → K} {x v} {a} (h : HasDifZ f x v a)
    {C} (k : ∀ᶠ t : K in nhdsZ 0, |f (x+t • v)-f x| ≤ C*|t|) : |a| ≤ C := by
  by_contra! bad
  have gap : 0 < |a|-C := sub_pos.mpr bad
  obtain ⟨p, hp⟩ := exists_low gap.ne'
  obtain ⟨t, h₁, h₂, h₃⟩ := ((h.limZ.high p).and
    ((k.filter_mono puncturedZ_le).and eventually_ne_puncturedZ)).exists
  let b := t⁻¹ • (f (x+t • v)-f x)
  have d : |b-a| < |a|-C := (h₁.abs_lt hp).trans_eq (abs_of_pos gap)
  have l : |b| ≤ C := by
    rw [show b = (f (x+t • v)-f x)/t by rw [div_eq_inv_mul]; rfl, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr h₃)).mpr h₂
  karith [d, l, abs_sub_comm a b, abs_sub_abs_le_abs_sub a b]

lemma size_one {n} (i : Fin n) : size (Pi.single i 1 : KV n) ≤ 1 := by
  have := NeZero.of_pos (Nat.zero_le i.val |>.trans_lt i.isLt)
  apply size_bound
  intro j
  rw [Pi.single_apply]; split <;> simp

lemma spoke_derivative {z : Z} {f : Z → Z} {r : Z → K} {v w t}
    (df : HasDifZ f z v w) (dr : HasDifZ r z v t)
    (h : ∀ᶠ y in nhdsZ z, length2 (f y) = r y) :
    length2 (f z) * t = f z ⬝ᵥ w := by
  have e : (fun y => r y * r y) =ᶠ[nhdsZ z]
      (fun y => f y 0*f y 0 + f y 1*f y 1) := by
    filter_upwards [h] with y hy
    rw [← hy, length2, dotProduct, Fin.sum_univ_two, ← sq, K.sq_sqrt]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have k (i) := (df.apply i).mul (df.apply i)
  have eq := ((dr.mul dr).congr e).uniq ((k 0).add (k 1))
  rw [of_eventually_nhdsZ h, dotProduct, Fin.sum_univ_two]
  karith [eq]

lemma radial_error {z b w : Z} {t i} (hz : size z ≤ 2)
    (hw : size (w - Pi.single i 1) ≤ 1/50000)
    (hb : |length2 b - 1| ≤ 0.00001) (he : size (b-z) ≤ 1/1000000)
    (e : length2 b * t = b ⬝ᵥ w) : |t - z i| ≤ 0.001 := by
  have sz := (entry z i).trans hz
  have sb : size b ≤ 2 := by karith [(abs_le.mp hb).2, size_length b]
  have g (j) : |b j * (w - Pi.single i 1 : Z) j| ≤ 2*(1/50000) := by
    rw [abs_mul]; exact mul_le_mul ((entry b j).trans sb) ((entry _ j).trans hw)
      (abs_nonneg _) (by karith)
  have d : |b ⬝ᵥ w - b i| ≤ 4*(1/50000) := by
    rw [show b ⬝ᵥ w - b i = b ⬝ᵥ (w - Pi.single i 1) by simp, dotProduct, Fin.sum_univ_two]
    exact (abs_add_le ..).trans ((add_le_add (g 0) (g 1)).trans (by karith))
  have k : |(length2 b - 1)*z i| ≤ 0.00001*2 := by
    rw [abs_mul]; exact mul_le_mul hb sz (abs_nonneg _) (by karith)
  have lo : 1/2 ≤ |length2 b| :=
    le_trans (by karith [(abs_le.mp hb).1]) (le_abs_self _)
  have a : |length2 b| * |t - z i| ≤ 0.0005 := by
    rw [← abs_mul, abs_le]
    have v : |b i - z i| ≤ 1/1000000 := (entry _ i).trans he
    rw [abs_le] at d k v
    constructor <;> karith [d, k, v, e]
  karith [a, mul_le_mul_of_nonneg_right lo (abs_nonneg (t-z i))]

namespace Pilot

variable [Request] [Design] [Block] [Loop] (c : Pilot)
local notation "P" => c.u.ref
local notation "W" => c.u.wide
local notation "O" => c.b.orient
local notation "S" => K.real (rim c.u)
local notation "B" => Board.cost c.w

lemma bandwidth (p : K) (h : c.b.Wide p) : c.u.Range p := by
  unfold Pin.Range
  unfold Spine.Wide at h
  apply (abs_sub_le p c.b.p₀ P).trans_lt
  karith [h, c.rig.wide, c.rig.center, c.positive]

lemma band_inner {p} (h : c.u.Range p) : c.Inner (c.baseDepth p) := by
  unfold Pin.Range at h
  apply c.inner
  rw [c.base_len]
  karith [h, c.positive]

variable [ArcTheory] [TransferTheory]

def err (z : Z) := length2 (c.base z) - 1

def clip (z : Z) := stop (W+W/2) (c.err z)

def dial (z : Z) := P-O*c.clip z

variable {z v : Z}

lemma read_dial {x : Hy (V 2)} (hx : Reads z x) :
    Reads (c.dial z) (dialR c.u c.o c.raw x) :=
  let w := Reads.real c.u.W
  (Reads.real c.u.P).sub (c.read_o.mul (read_stop (w.add (w.div (.ofNat 2) (by karith)))
    ((read_length ((c.warp .plain).reads c.zero.lt Reads.zero hx)).sub .one)))

lemma clip_pos (z) : |c.clip z| ≤ W+W/2 := stop_bound (by karith [c.positive]) _

lemma clip_depth (z) : c.clip z = c.baseDepth (c.dial z) := by
  unfold dial baseDepth
  rcases c.rig.sizes.orient with e|e <;> rw [e] <;> karith

lemma clip_abs (z) : |c.dial z-P| = |c.clip z| := by rw [c.clip_depth, c.base_len]

lemma dial_range (z) : |c.dial z - c.b.p₀| ≤ 2*c.b.wide := by
  apply (abs_sub_le _ P _).trans
  rw [c.clip_abs, abs_sub_comm P]
  karith [c.clip_pos z, c.rig.center, c.rig.wide, c.positive]

lemma dial_price (z) : Price 0 (c.dial z) := by
  have k := c.rig.sizes.wide.val
  rw [neg_zero] at k
  have p : Price 0 (c.dial z - c.b.p₀) := (k.add k).of_abs_le
    ((c.dial_range z).trans (by rw [two_mul]; exact le_abs_self _))
  simpa using p.add c.rig.sizes.p₀

lemma err_lip (z v) : |c.err z - c.err v| ≤ 3*size (z-v) := by
  rw [err, err, sub_sub_sub_cancel_right]
  apply (length_lip ..).trans
  unfold base
  karith [(c.warp .plain).lip c.zero.lt z v, size_pos (z-v)]

lemma dial_gap (z v) : |c.dial z - c.dial v| = |c.clip v - c.clip z| := by
  rw [c.clip_depth, c.clip_depth, c.base_gap]

lemma dial_lip (z v) : |c.dial z - c.dial v| ≤ 3*size (z-v) := by
  rw [c.dial_gap, abs_sub_comm]
  exact (stop_lip ..).trans (c.err_lip z v)

lemma dial_offset (z) : |O * (c.dial z - c.b.p₀) + c.clip z| < W/100 := by
  rw [c.clip_depth, baseDepth, ← mul_add, abs_mul, c.abs_o, one_mul,
    add_comm, sub_add_sub_cancel, abs_sub_comm]
  exact c.rig.center

lemma err_approx (z) : |c.err z - (length2 z - 1)| ≤ 0.000002 := by
  rw [err, sub_sub_sub_cancel_right]
  apply (length_lip ..).trans
  unfold base
  karith [(c.warp .plain).amplitude c.zero.lt z]

lemma center (hz : length2 z ≤ 0.9) : 1.25 * c.b.wide ≤ O * (c.dial z - c.b.p₀) := by
  have e : c.err z ≤ -(W+W/2) := by
    karith [hz, (abs_le.mp (c.err_approx z)).2, c.tiny]
  have low : c.clip z ≤ -(W+W/2) :=
    min_le_of_right_le (max_le le_rfl e)
  karith [low, (abs_lt.mp (c.dial_offset z)).1, c.rig.wide, c.positive]

def Inside (z : Z) := c.clip z < W+W/2

lemma inside (hz : -(1.25*c.b.wide) ≤ O * (c.dial z - c.b.p₀)) : c.Inside z := by
  unfold Inside
  karith [hz, (abs_lt.mp (c.dial_offset z)).2, c.rig.wide, c.positive]

lemma inside_err (hz : c.Inside z) : c.err z < W+W/2 := (stop_drop hz).trans_lt hz

lemma inside_length (hz : c.Inside z) : length2 z < 1.1 := by
  karith [(abs_le.mp (c.err_approx z)).1, c.inside_err hz, c.tiny]

lemma short (hz : c.Inside z) : size z ≤ 2 :=
  (size_length z).trans ((c.inside_length hz).le.trans (by karith))

lemma horizontal (hz : c.Inside z) (main : c.a.lane = .main) :
    K.real Loop.xmin < z 0 ∧ z 0 < K.real Loop.xmax := by
  have k : length2 (c.base z) < 1+S := by
    have e := c.inside_err hz
    unfold err at e; karith [e, c.span, c.positive]
  let l := c.warp .plain
  obtain ⟨s, t, hs, ht⟩ := l.horizontal c.zero.lt k
  have area := c.full (c.point .plain c.zero.lt.le (abs_of_pos l.pos).le)
  have box (s) : l.y (0, S, s) ∈ c.a.box := c.follows.box s area
  constructor
  · obtain ⟨_, hb, h⟩ := box s
    exact lt_of_lt_of_le ((Shadows.real _).lt (h.apply 0) (hb.2.2 main).1) hs
  obtain ⟨_, hb, h⟩ := box t
  exact ht.trans_lt ((h.apply 0).lt (.real _) (hb.2.2 main).2)

/-- A private lane. The clipped radial coordinate is monotone
in unsigned height at fixed first coordinate. -/
lemma vertical (l : c.a.lane ≠ .main) (e : z 0 = v 0) (h : |z 1| ≤ |v 1|) :
    c.dial v ≤ c.dial z := by
  have o : O = 1 := by rw [c.rig.orient, ite_eq_right l]
  rw [dial, dial, o, one_mul, one_mul]
  apply sub_le_sub_left
  by_contra! bad
  obtain ⟨b, hv, hz⟩ := exists_between bad
  have hb : |b| ≤ W+W/2 := abs_le.mpr ⟨(abs_le.mp (c.clip_pos v)).1.trans hv.le,
    hz.le.trans (abs_le.mp (c.clip_pos z)).2⟩
  have bb := (stop_eq hb)
  have h₁ : c.err v < b := lt_of_not_ge fun k => hv.not_ge (bb.ge.trans (stop_mono _ k))
  have h₂ : b < c.err z := lt_of_not_ge fun k => hz.not_ge ((stop_mono _ k).trans bb.le)
  have h₃ := (c.warp .plain).vertical (c.round l) e h (hb.trans_lt
    (by karith [c.span, c.positive])) (sub_lt_iff_lt_add'.mp h₁)
  exact h₂.not_ge (sub_le_iff_le_add'.mpr h₃)

lemma on_path {p} (hp : c.u.Range p) (s) : c.dial (c.r.z p 0 s) = p := by
  have h := c.band_inner hp
  have b : |c.baseDepth p| ≤ W+W/2 := by
    rw [c.base_len]
    unfold Pin.Range at hp
    karith [hp, c.positive]
  rw [dial, clip, err, c.base_action h, length_ray h.pos, add_sub_cancel_left,
    stop_eq b, c.base_inv]

lemma marked (hz : c.u.Range (c.dial z)) : c.Inside z ∧
    c.err z = c.baseDepth (c.dial z) ∧ |c.err z| < 1.2*W := by
  unfold Pin.Range at hz
  rw [c.clip_abs] at hz
  have h : |c.clip z| < W+W/2 := hz.trans (by karith [c.positive])
  have e : c.err z = c.clip z := (stop_lose h).symm
  exact ⟨(abs_lt.mp h).2, e.trans (c.clip_depth _), by rwa [e]⟩

lemma radius_est (hz : c.u.Range (c.dial z)) : |length2 z - 1| ≤ 0.001 := by
  karith [abs_sub_abs_le_abs_sub (length2 z - 1) (c.err z),
    abs_sub_comm (length2 z - 1) (c.err z), c.err_approx z, (c.marked hz).2.2, c.tiny]

lemma err_inner (hz : c.u.Range (c.dial z)) : c.Inner (c.err z) := by
  rw [(c.marked hz).2.1]
  exact c.band_inner hz

/-! ## Regularity and gradient of dial -/

lemma passDial (hz : c.u.Range (c.dial z)) :
    Pass (2*(2*c.w)) c.dial (dialR c.u c.o c.raw) z ∧
    (∀ᶠ v in nhdsZ z, length2 (c.base v) = 1+c.baseDepth (c.dial v)) := by
  have l := c.err_inner hz
  have e : length2 (c.base z) = 1+c.err z := (add_sub_cancel ..).symm
  have k := c.passBase l
  have y : Pass (2*(2*c.w)) c.err (fun v => radius (baseR c.u c.o c.raw v)-1) z :=
    (k.post (pass_length (e.symm ▸ l.half) (e.symm ▸ l.hi))).sub (.const k.nonneg .one)
  have margin {v} (hv : v ∈ disc (2*(2*c.w)) z) : |c.err v| < W+W/2 := by
    have d := c.quiet (y.shift.diff z rfl v hv)
    karith [d, (c.marked hz).2.2, abs_sub_abs_le_abs_sub (c.err v) (c.err z), c.positive]
  have clip : Pass (2*(2*c.w)) c.clip
      (fun v => stop (c.u.W+c.u.W/2) (radius (baseR c.u c.o c.raw v)-1)) z := by
    refine (y.congr (f':=c.clip) (fun _ hv => (stop_eq (margin hv).le).symm)).raw
      fun v hv _ hx => ?_
    let w := Reads.real c.u.W
    exact ((y.models hv hx).abs.ev_lt (w.add (w.div (.ofNat 2) (by norm_num))) (margin hv)).mono
      fun h => stop_eq h.le
  refine ⟨(Pass.const k.nonneg (.real c.u.P)).sub (clip.cmul c.read_o c.price_o),
    Filter.Eventually.mono (disc_mem_nhdsZ (2*(2*c.w))) fun v hv => ?_⟩
  rw [← c.clip_depth, Pilot.clip, stop_eq (margin hv).le, err, add_sub_cancel]

lemma column {i} {w} (h : HasDifZ c.base z (Pi.single i 1) w) :
    size (w - Pi.single i 1) ≤ 1/50000 := by
  apply size_bound
  intro j
  refine deriv_bound ((h.sub .id).apply j) (.of_forall fun t => ?_)
  let y := z + t • (Pi.single i 1 : Z)
  refine (entry ((c.base y-y)-(c.base z-z)) j).trans
    (((c.warp .plain).error c.zero.lt y z).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by karith)
  unfold y; rw [add_sub_cancel_left, size_scale]
  exact mul_le_of_le_one_right (abs_nonneg _) (size_one i)

lemma gradient (hz : c.u.Range (c.dial z)) (i) :
    |difZ c.dial z (Pi.single i 1)+O*z i| ≤ 0.001 := by
  obtain ⟨k, e⟩ := c.passDial hz
  let v : Z := Pi.single i 1
  have h := HolAt.hasDifZ ⟨_, k.hol⟩ v
  have b := HolAt.hasDifZ ⟨_, (c.passBase (c.err_inner hz)).hol⟩ v
  have r : HasDifZ (fun y => 1+c.baseDepth (c.dial y)) z v (-(O*difZ c.dial z v)) := by
    simpa [baseDepth, smul_eq_mul] using
      (HasDifZ.const 1).add (((HasDifZ.const P).sub h).const_smul O)
  have d := radial_error (c.short (c.marked hz).1) (c.column b)
    ((c.marked hz).2.2.le.trans (by karith [c.tiny]))
    ((c.warp .plain).amplitude c.zero.lt z) (spoke_derivative b r e)
  rw [show difZ c.dial z (Pi.single i 1)+O*z i =
    (-O)*(-(O*difZ c.dial z v)-z i) by
      unfold v; rcases c.rig.sizes.orient with h|h <;> rw [h] <;> karith,
    abs_mul, abs_neg, c.abs_o, one_mul]
  exact d

omit [Request] [Design] [Block] [Loop] [ArcTheory] [TransferTheory] in
private lemma paired {σ τ w w'} (l : Warp σ w) (l' : Warp τ w') (e : σ = τ) {f}
    (h : ∀ b s, |b| ≤ K.real σ → Price f (l.y (0, b, s) - l'.y (0, b, s))) (z) :
    Price f (l.map 0 z - l'.map 0 z) := by
  subst τ
  exact l.compare l' (by simpa using l.pos) h z

lemma compare (d : Pilot) (u : c.u = d.u) (a : c.a = d.a) {f}
    (h : Board.Close c.u c.r d.r f) (z) : Price f (c.dial z - d.dial z) := by
  have o : O = d.b.orient := by rw [c.rig.orient, d.rig.orient, a]
  have y : Price f (c.base z - d.base z) := by
    refine paired _ _ (by rw [u]) ?_ z
    intro b s hb
    change Price f (c.r.z (P-O*b) 0 s - d.r.z (d.u.ref-d.b.orient*b) 0 s)
    rw [← u, ← o]
    exact h _ _ (c.full (c.point .plain c.zero.lt.le hb))
  have k := price_size.mp y
  apply (k.add k).of_abs_le
  rw [← two_mul]
  apply le_trans _ (le_abs_self _)
  rw [dial, dial, ← u, ← o, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, c.abs_o, one_mul]
  rw [abs_sub_comm, clip, clip, ← u]
  apply (stop_lip ..).trans
  rw [err, err, sub_sub_sub_cancel_right]
  exact length_lip ..

end Pilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse

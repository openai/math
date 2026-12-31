module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.ReleaseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Through
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm

/-!
# Punching a corridor solve

Common tools for EBad.4–5 (also used toward EXBand). Two local solve APIs:

* `Armed.punch` works with a source already supported in an admissible set,
  a `Rough` condition combining stability under future propagation in the
  corridor with initial/lateral margins. Use Rough's retarded solver,
  then truncate smoothly (including in the outflow buffers).
  Get an exact solution on the `crest` (corridor away from the edge).
* `Armed.sweep` only needs support in a closed future-stable set. It localizes
  the input too, gaining admissible support. It achieves equality in a narrower
  `seed`. The equality is also restricted in time by an adjustable gate.

Both work with `Bound`: an *unweighted* global Band bound, with smoothness
and a topological support constraint. The permitted support doesn't grow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Set Rough
open Ep (K)

/-! ### Helpers on unweighted bounds -/

namespace Bound

variable {k : Shape} {n : ℕ} {x x' b b' : ℝ}
    {Z Z' : ℋ (Set (X 4))} {u v : ℋ (Bad.Field k)}

lemma weaken (h : Bound k Z n x b u) (hx : x ≤ x') (hb : b ≤ b') :
    Bound k Z n x' b' u :=
  ⟨h.smooth, h.supp, h.band.mono le_rfl hx hb⟩

lemma enlarge (h : Bound k Z n x b u) (sub : Ev (Z ⊆ Z')) :
    Bound k Z' n x b u :=
  ⟨h.smooth, by evt [h.supp, sub] with s sub; exact s.trans sub, h.band⟩

lemma add (hu : Bound k Z n x b u) (hv : Bound k Z n x b v) :
    Bound k Z n x b (u + v) where
  smooth := by
    evt [hu.smooth, hv.smooth] with us vs
    exact fun y hy => (us y hy).add (vs y hy)
  supp := by
    evt [hu.supp, hv.supp] with us vs
    exact (tsupport_add ..).trans (union_subset us vs)
  band := hu.band.add hv.band

lemma of_local {U : ℋ (Set (X 4))} (hsub : Ev (Z ⊆ U))
    (sm : Ev (COn ⊤ u U)) (supp : Ev (tsupport u ⊆ Z))
    (band : (View.of K U).Band n x b u) : Bound k Z n x b u := by
  have inside : Ev (tsupport u ⊆ U) := by evt [supp, hsub]; exact supp.trans hsub
  refine ⟨?_, supp, band.of_supported inside⟩
  evt [sm, inside]
  exact fun p _ => contDiffAt_of_tsupport fun hp => sm p (inside hp)

end Bound

open Metric Topology Filter

/-! ### Metric estimates, particularly in box charts -/

lemma ibd {x y : X 4} {r : ℝ} (h : dist x y ≤ r) (i : Fin 4) :
    -r ≤ x i - y i ∧ x i - y i ≤ r :=
  abs_le.mp ((dist_le_pi_dist _ _ i).trans h)

lemma norm_mv (M : Mat 4) (v : X 4) : ‖M.mv v‖ ≤ 4 * ‖M‖ * ‖v‖ := by
  simpa only [mul_assoc, Nat.cast_ofNat] using M.norm_mv_le v

lemma dist_jac {f : X 4 → X 4} {x y : X 4} {S : Set (X 4)} {L : ℝ}
    (cv : Convex ℝ S)
    (bd : ∀ z ∈ S, CAt ⊤ f z ∧ ‖jac f z‖ ≤ L) (hx : x ∈ S) (hy : y ∈ S) :
    dist (f x) (f y) ≤ 4 * L * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (bd z hz).1.diff le_top) (fun z hz => ?_) hy hx
  rw [← jac_clm]
  exact ((jac f z).clm.opNorm_le_bound (by positivity) (norm_mv _)).trans
    (mul_le_mul_of_nonneg_left (bd z hz).2 (by norm_num))

/-- Lift to an optical closed ball with metric control. -/
lemma rise {B : Box} {x p : X 4} {r L : ℝ} (h : B.Valid)
    (bd : ∀ z ∈ closedBall x r, z ∈ B.dom ∧ ‖(B.J z).inv‖ ≤ L) (hL : 0 ≤ L)
    (hp : 4 * L * dist p (B.y x) < r) :
    B.y (B.inv p) = p ∧ dist (B.inv p) x ≤ 4 * L * dist p (B.y x) := by
  let q := B.y x
  have hr := lt_of_le_of_lt (by positivity) hp
  let S := B.y '' closedBall x r
  have ki : IsCompact S := (isCompact_closedBall ..).image_of_continuousOn fun z hz =>
    (h.smooth_y _ (bd z hz).1).continuousAt.continuousWithinAt
  have sub : S ⊆ B.patch := image_mono fun z hz => (bd z hz).1
  have hq : q ∈ S := ⟨x, mem_closedBall_self hr.le, rfl⟩
  obtain ⟨y, hy, eq⟩ := ki.exists_mem_frontier_infDist_compl_eq_dist hq
  rw [dist_comm] at eq
  have ha : closedBall q (dist y q) ⊆ S := by
    simpa only [ki.isClosed.closure_eq, eq] using closedBall_infDist_compl_subset_closure hq
  -- MVT on this maximal ball
  have step (z : X 4) (hz : z ∈ closedBall q (dist y q)) :
      dist (B.inv z) x ≤ 4 * L * dist z q := by
    have xi : B.inv q = x := h.inv_y (bd _ (mem_closedBall_self hr.le)).1
    rw [← xi]
    refine dist_jac (convex_closedBall ..) (fun w hw => ?_) hz (mem_closedBall_self dist_nonneg)
    have wh := sub (ha hw)
    refine ⟨h.smooth_inv w wh, ?_⟩
    rw [h.jac_inv wh]
    obtain ⟨w, ww, rfl⟩ := ha hw
    rw [h.inv_y (bd _ ww).1]
    exact (bd _ ww).2
  suffices b : dist p q ≤ dist y q from ⟨(h.land (sub (ha b))).2, step p b⟩
  -- Otherwise y has inverse strictly inside, hence y is interior.
  by_contra! lt
  have inner : B.inv y ∈ ball x r :=
    (step y (le_refl (dist y q))).trans_lt
      ((mul_le_mul_of_nonneg_left lt.le (by positivity)).trans_lt hp)
  have yp : y ∈ B.patch := sub (ha (le_refl (dist y q)))
  apply hy.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(h.smooth_inv _ yp).continuousAt (isOpen_ball.mem_nhds inner),
    h.open_patch.mem_nhds yp] with v vi vp
  exact ⟨B.inv v, ball_subset_closedBall vi, (h.land vp).2⟩

/-! ### Stable sets -/

open ER

/-- Global regular cylinder coordinates. -/
def Chron (g : TenF) : Prop := ∀ p, TemporalAt 1 (tensor g) p

section
variable {g : TenF} {D D' Z Z' S : Set (X 4)} {p q : X 4}

lemma chron_of (sm : COn ⊤ g univ) (tm : ∀ p, Temporal (tensor g p)) : Chron g := by
  intro p
  refine ⟨?_, Eventually.of_forall tm⟩
  exact contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
    ((sm p trivial).lower le_top).clm (Axes.coord _)

lemma Chron.reg (h : Chron g) (op : IsOpen S) :
    (ST.coord S (tensor g)).Regular 1 :=
  ST.regular_coord_temporal (thick_of_isOpen op) (fun x _ => h x)

lemma Chron.unclip (h : Chron g) (op : IsOpen S)
    (le : (ST.coord S (tensor g)).LeIn D p q) :
    (ST.coord univ (tensor g)).LeIn D p q := by
  obtain ⟨x, hx, xD, rfl, rfl⟩ := le
  refine ⟨x, ⟨fun _ _ => trivial, hx.cont, ?_⟩, xD, rfl, rfl⟩
  intro t ht f hf
  apply hx.test t ht f
  have cf : CAt 1 f (x t) :=
    ((Atlas.funcAt_euclid (mem_univ _)).mp hf.reg).cAt univ_mem
  exact (ST.tempoAt_coord (h.reg op) (hx.maps ht) cf).mpr
    ((ST.tempoAt_coord (h.reg isOpen_univ) (mem_univ _) cf).mp hf)

lemma Stable.restrict (h : Stable g D Z) (sub : D' ⊆ D) : Stable g D' Z :=
  fun p q hp le => h p q hp (le.mono sub)

lemma Stable.inter (h : Stable g D Z) (h' : Stable g D Z') : Stable g D (Z ∩ Z') :=
  fun p q hp le => ⟨h p q hp.1 le, h' p q hp.2 le⟩

/-- Allowed support at and after time a. -/
def after (a : ℝ) : Set (X 4) := {p | a ≤ p 0}

lemma closed_after (a : ℝ) : IsClosed (after a) :=
  isClosed_le continuous_const (continuous_apply _)

lemma Chron.after_stable (h : Chron g) (a : ℝ) : Stable g D (after a) := by
  intro p q hp le
  have ht : p 0 ≤ q 0 :=
    le.tempo (fun _ _ => ST.tempoAt_time (h.reg isOpen_univ) (mem_univ _))
  exact le_trans hp ht

end

/-! ### Future cones in optical coordinates -/

namespace Frame

variable {B : Box} {x : X 4}

def FutureAt (B : Box) (x v : X 4) : Prop :=
  Future (tensor B.g (B.y x)) dtCov ((B.J x).mv v)

lemma metric_bil (v w : X 4) :
    (B.metric x).bil v w =
      (B.depth x)⁻¹ * (tensor B.g (B.y x)).bil ((B.J x).mv v) ((B.J x).mv w) := by
  rw [Box.metric, Mat.smul_bil, Mat.pull_bil, smul_eq_mul]

/-- When the second coordinate is a clock, read its component by clock derivative. -/
lemma clock (h : B.Valid) (hx : x ∈ B.dom) {T : X 4 → ℝ}
    (d : DifferentiableAt ℝ T (B.y x)) (b : ℝ)
    (e : T ∘ B.y =ᶠ[𝓝 x] fun z => z 1 + b) (v : X 4) :
    fderiv ℝ T (B.y x) ((B.J x).mv v) = v 1 := by
  let L : X 4 →L[ℝ] ℝ := Axes.coord 1
  rw [Box.J, jac_mv, ← ContinuousLinearMap.comp_apply, ← fderiv_comp x d
    ((h.smooth_y _ hx).diff le_top), e.fderiv_eq, fderiv_add_const]
  exact congrArg (· v) L.fderiv

end Frame

/-! ### Cuts and causal belts

In optical coordinates 0 is the null level and 1 a time.
Both are nondecreasing on the future cone here (`Bridges`). We bound screen excursions
by increase in a nonnegative-weight linear combination, a "toll". The
`Gain` inequalities (on vectors) propagate along causal arcs (`stable`).

Thus a region allowing more screen room as toll increases can be used
to constrain support. This is our `belt`. It keeps margin on every face
except at outflow (upper level or final time).
-/

/-- Corridor with two slope tolls. -/
structure Cut extends Corridor where
  u : ℝ
  v : ℝ
  deriving Inhabited

@[elab_as_elim] lemma optical {P : Fin 4 → Prop} (u : P 0) (v : P 1)
    (s : ∀ i, P (screen i)) (i : Fin 4) : P i := by
  fin_cases i
  · exact u
  · exact v
  · exact s 0
  · exact s 1

namespace Cut

variable (c : Cut) (j : ℝ)

def mid (i : Fin 4) : ℝ := (c.lo i + c.hi i) / 2

def toll (x : X 4) : ℝ := c.u * x 0 + c.v * x 1

structure Gain (x : X 4) : Prop where
  u : 0 ≤ x 0
  v : 0 ≤ x 1
  cost (i : Fin 2) : |x (screen i)| ≤ c.toll x

/-- Optical identification, future cost bound, transverse room. -/
structure Bridges (g : TenF) (a : AuxF) : Prop where
  metric : c.B.g = g
  aux : c.B.a = a
  future : ∀ x ∈ c.rect, ∀ v, Frame.FutureAt c.B x v → c.Gain v
  u : 0 ≤ c.u
  v : 0 ≤ c.v
  room (i : Fin 2) : c.u * c.width 0 + c.v * c.width 1 + 2 * j⁻¹ ≤ c.width (screen i) / 4

/-- Deterministic geometry hypotheses. -/
structure Safe (g : TenF) (a : AuxF) : Prop extends
    Bridges c j g a, c.toCorridor.Valid probes budget j where
  chron : Chron g
  large : 10 ≤ j
  coarse : c.toCorridor.Coarse j []

/-- Optical support belt. -/
def strip : Set (X 4) :=
  c.rect ∩ {x |
    c.lo 0 + 2 * j⁻¹ ≤ x 0 ∧ c.lo 1 + 2 * j⁻¹ ≤ x 1 ∧
    ∀ i, |x (screen i) - c.mid (screen i)| ≤
      c.width (screen i) / 4 + (c.toll x - c.toll c.lo)}

/-- Regular support belt. Stable through `pts`. -/
def belt : Set (X 4) := c.B.y '' c.strip j

def Margin (x : X 4) (w : ℝ) : Prop :=
  ∀ i, x i ∈ Icc (c.lo i + w) (c.hi i - w)

/-- Crests have output margin. -/
def crest : Set (X 4) := c.B.y '' {x | c.Margin x (2 * j⁻¹)}

/-- Inner seed; a small regular ball is still in the belt and crest. -/
def seed : Set (X 4) :=
  c.B.y '' {x |
    x 0 ∈ Icc (c.lo 0 + 4 * j⁻¹) (c.hi 0 - 4 * j⁻¹) ∧
    x 1 ∈ Icc (c.lo 1 + 4 * j⁻¹) (c.hi 1 - 4 * j⁻¹) ∧
    ∀ i, |x (screen i) - c.mid (screen i)| ≤ c.width (screen i) / 8}

lemma belt_pts : c.belt j ⊆ c.pts := image_mono inter_subset_left

variable {c j} {x p q : X 4} {g : TenF} {a : AuxF}

lemma Margin.rect {w : ℝ} (h : c.Margin x w) (pos : 0 ≤ w) : x ∈ c.rect :=
  ⟨fun i => (le_add_of_nonneg_right pos).trans (h i).1,
    fun i => (h i).2.trans (sub_le_self _ pos)⟩

private lemma from_mid {w : ℝ} {i : Fin 4}
    (hx : |x i - c.mid i| ≤ c.width i / 2 - w) :
    x i ∈ Icc (c.lo i + w) (c.hi i - w) := by
  unfold mid Corridor.width at hx
  constructor <;> price only [abs_le.mp hx]

private lemma shift {w w' r : ℝ} {i : Fin 4} {z : X 4}
    (hx : x i ∈ Icc (c.lo i + w) (c.hi i - w)) (hz : dist z x ≤ r) (room : w' + r ≤ w) :
    z i ∈ Icc (c.lo i + w') (c.hi i - w') := by
  constructor <;> price only [hx.1, hx.2, ibd hz i, room]

private lemma rect_ball (hx : x ∈ c.rect) : closedBall x j⁻¹ ⊆ c.enlarge j := by
  intro z hz
  rw [mem_closedBall] at hz
  have claim (i) : z i ∈ Icc (c.lo i - j⁻¹) (c.hi i + j⁻¹) := by
    rw [sub_eq_add_neg, ← sub_neg_eq_add (c.hi i)]
    refine shift (w := 0) ?_ hz (neg_add_cancel _).le
    rw [add_zero, sub_zero]
    exact ⟨hx.1 i, hx.2 i⟩
  exact ⟨fun i => (claim i).1, fun i => (claim i).2⟩

lemma enlarge_rect (hx : x ∈ c.rect) (pos : 0 ≤ j⁻¹) : x ∈ c.enlarge j :=
  rect_ball hx (mem_closedBall_self pos)

namespace Safe

variable (h : Safe c j g a)
include h

lemma pos : 0 < j := lt_of_lt_of_le (by norm_num) h.large

lemma jp : 0 < j⁻¹ := inv_pos.mpr h.pos

lemma toll_mono {x y : X 4} (le : x ≤ y) : c.toll x ≤ c.toll y :=
  add_le_add (mul_le_mul_of_nonneg_left (le _) h.u) (mul_le_mul_of_nonneg_left (le _) h.v)

lemma rect_plus (hx : x ∈ c.rect) : x ∈ c.enlarge j :=
  enlarge_rect hx h.jp.le

lemma dom (hx : x ∈ c.rect) : x ∈ c.B.dom := h.sub (h.rect_plus hx)

lemma toll_mouth (i : Fin 2) :
    c.toll c.hi - c.toll c.lo + 2 * j⁻¹ ≤ c.width (screen i) / 4 := by
  rw [toll, toll, add_sub_add_comm, ← mul_sub, ← mul_sub]
  exact h.room i

lemma half_width (i : Fin 2) : j⁻¹ ≤ c.width (screen i) / 8 := by
  have le : c.lo ≤ c.hi := fun i =>
    sub_nonneg.mp ((div_nonneg (by norm_num) h.pos.le).trans (h.size i).1)
  price only [h.toll_mono le, h.toll_mouth i]

lemma lateral (hx : x ∈ c.strip j) (i : Fin 2) :
    x (screen i) ∈ Icc (c.lo (screen i) + 2 * j⁻¹) (c.hi (screen i) - 2 * j⁻¹) := by
  apply from_mid
  price only [hx.2.2.2 i, h.toll_mouth i, h.toll_mono hx.1.2]

lemma crest_of_upper (hx : x ∈ c.strip j)
    (u : x 0 ≤ c.hi 0 - 2 * j⁻¹) (v : x 1 ≤ c.hi 1 - 2 * j⁻¹) :
    c.B.y x ∈ c.crest j := by
  refine ⟨x, ?_, rfl⟩
  intro i
  induction i using optical with
  | u => exact ⟨hx.2.1, u⟩
  | v => exact ⟨hx.2.2.1, v⟩
  | s i => exact h.lateral hx i

lemma belt_closed : IsClosed (c.belt j) := by
  have cs : IsCompact (c.strip j) := by
    apply isCompact_Icc.inter_right
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_le continuous_const (continuous_apply _)).inter
      ((isClosed_le continuous_const (continuous_apply _)).inter (isClosed_iInter fun i => ?_))
    refine isClosed_le ((continuous_apply _).sub continuous_const).abs ?_
    unfold toll
    fun_prop
  exact (cs.image_of_continuousOn fun x hx =>
    (h.box.smooth_y x (h.dom hx.1)).continuousAt.continuousWithinAt).isClosed

lemma patch (hp : p ∈ c.pts) : p ∈ c.B.patch := image_mono (fun _ => h.dom) hp

lemma inv_y (hx : x ∈ c.rect) : c.B.inv (c.B.y x) = x := h.box.inv_y (h.dom hx)

/-- Integrate linear comparisons in optical coordinates. -/
private lemma cost_diff {z : X 4} (hx : x ∈ c.rect) (hz : z ∈ c.rect)
    (le : (ST.coord univ (tensor g)).LeIn c.pts (c.B.y x) (c.B.y z))
    (L M : X 4 →L[ℝ] ℝ) (hl : ∀ v, c.Gain v → |L v| ≤ M v) :
    |L z - L x| ≤ M z - M x := by
  have smooth (p) (hp : p ∈ c.pts) := (h.box.smooth_inv _ (h.patch hp)).lower
    (show 1 ≤ (⊤ : ℕ∞) from le_top)
  suffices d : dist ((L ∘ c.B.inv) (c.B.y x)) ((L ∘ c.B.inv) (c.B.y z)) ≤
      (M ∘ c.B.inv) (c.B.y z) - (M ∘ c.B.inv) (c.B.y x) by
    rw [dist_comm] at d
    simpa only [Function.comp_apply, h.inv_y hx, h.inv_y hz, Real.dist_eq] using d
  refine le.dist_le_coord (h.chron.reg isOpen_univ)
    (fun p hp => (smooth p hp).clm L) (fun p hp => (smooth p hp).clm M) ?_
  intro p hp v hv
  have diff := (smooth p hp).diff le_rfl
  rw [fderiv_comp p L.differentiableAt diff, fderiv_comp p M.differentiableAt diff,
      L.fderiv, M.fderiv]
  refine hl (fderiv ℝ c.B.inv p v) ?_
  rw [← jac_mv, h.box.jac_inv (h.patch hp)]
  obtain ⟨w, hw, rfl⟩ := hp
  rw [h.inv_y hw]
  apply h.future w hw
  rwa [Frame.FutureAt, h.metric, Mat.mv_inv_mv (h.box.det_J w (h.dom hw))]

lemma stable : Stable g c.pts (c.belt j) := by
  rintro p q ⟨x, hx, rfl⟩ le
  obtain ⟨z, hz, rfl⟩ := le.right_mem
  have cost := h.cost_diff hx.1 hz le
  have coord (i : Fin 4) (hi : ∀ v, c.Gain v → 0 ≤ v i) : x i ≤ z i := by
    have b := cost 0 (Axes.coord i) (fun v hv => abs_zero.le.trans (hi v hv))
    exact sub_nonneg.mp ((abs_nonneg _).trans b)
  refine ⟨z, ⟨hz, hx.2.1.trans (coord 0 fun _ => Gain.u),
    hx.2.2.1.trans (coord 1 fun _ => Gain.v), fun i => ?_⟩, rfl⟩
  have d : |z (screen i) - x (screen i)| ≤ c.toll z - c.toll x :=
    cost (Axes.coord (screen i)) (c.u • Axes.coord 0 + c.v • Axes.coord 1) (fun _ h => h.cost i)
  apply (abs_sub_le _ (x (screen i)) _).trans
  price only [d, hx.2.2.2 i]

/-- Intersect a stable allowed support with the belt to get admissible support. -/
lemma admissible {Z : Set (X 4)} (cl : IsClosed Z) (st : Stable g c.pts Z) :
    c.Admissible j (c.belt j ∩ Z) := by
  have strip : ∀ x ∈ c.rect, c.B.y x ∈ c.belt j ∩ Z → x ∈ c.strip j := by
    rintro x hx ⟨⟨z, hz, e⟩, _⟩
    rw [← h.inv_y hx, ← e, h.inv_y hz.1]
    exact hz
  have le : j⁻¹ ≤ 2 * j⁻¹ := by price only [h.jp]
  refine ⟨h.belt_closed.inter cl, fun x hx hm => ?_, fun x hx hm i => ?_,
    fun x hx hm => ?_, fun p q hp le => ?_⟩
  · exact (by gcongr : _ ≤ c.lo 0 + 2 * j⁻¹).trans (strip _ hx hm).2.1
  · apply Icc_subset_Icc _ _ (h.lateral (strip _ hx hm) i) <;> gcongr
  · exact (lt_add_of_pos_right _ (h.jp.trans_le le)).trans_le (strip _ hx hm).2.2.1
  · rw [h.metric] at le
    exact h.stable.inter st p q hp (h.chron.unclip h.box.open_patch le)

/-! ### Margins

Two uses: `seed_ball` for input cutoff, `crest_ball` for output cutoff.
Balls here are in cylinder coordinates; to put them in the right subregions
we pull back to optical coordinates with `lift_small`. -/

lemma lift_small (hx : x ∈ c.rect) (hp : dist p (c.B.y x) ≤ j⁻¹ ^ 3) :
    ∃ z, dist z x ≤ j⁻¹ ∧ c.B.y z = p := by
  have r : 4 * j * dist p (c.B.y x) < j⁻¹ := by
    price +logs only [show 4 < j from lt_of_lt_of_le (by norm_num) h.large, hp]
  have bd (w) (hw : w ∈ closedBall x j⁻¹) : ‖(c.B.J w).inv‖ ≤ j := by
    simpa only [pds_nil, List.length_nil, zero_add, pow_one] using
      (h.coarse w (rect_ball hx hw)).J_inv
  obtain ⟨a, b⟩ := rise h.box (fun w hw => ⟨h.sub (rect_ball hx hw), bd w hw⟩) h.pos.le r
  exact ⟨_, b.trans r.le, a⟩

lemma seed_ball (hp : p ∈ c.seed j) :
    closedBall p (j⁻¹ ^ 3) ⊆ c.belt j ∩ c.crest j := by
  obtain ⟨x, ⟨u, v, y⟩, rfl⟩ := hp
  have inner (z : X 4) (hz : dist z x ≤ j⁻¹) (i) :
      |z (screen i) - c.mid (screen i)| ≤ c.width (screen i) / 4 := by
    apply (abs_sub_le _ (x (screen i)) _).trans
    price only [abs_le.mpr (ibd hz (screen i)), y i, h.half_width i]
  have margin (z) (hz : dist z x ≤ j⁻¹) : c.Margin z (2 * j⁻¹) := by
    intro i
    induction i using optical with
    | u => exact shift u hz (by price only [h.jp])
    | v => exact shift v hz (by price only [h.jp])
    | s i => apply from_mid; price only [inner z hz i, h.half_width i]
  have pos : 0 ≤ 2 * j⁻¹ := by price only [h.jp]
  have hx := (margin x (by rw [dist_self]; exact h.jp.le)).rect pos
  intro q hq
  obtain ⟨z, hz, rfl⟩ := h.lift_small hx hq
  have m := margin z hz
  have r := m.rect pos
  refine ⟨⟨z, ⟨r, (m 0).1, (m 1).1, fun i => ?_⟩, rfl⟩, ⟨z, m, rfl⟩⟩
  exact (inner z hz i).trans <| le_add_of_nonneg_right (sub_nonneg.mpr (h.toll_mono r.1))

lemma seed_crest : c.seed j ⊆ c.crest j :=
  fun _ hp => (h.seed_ball hp (mem_closedBall_self (pow_nonneg h.jp.le 3))).2

lemma crest_ball (hp : p ∈ c.crest j) :
    closedBall p (j⁻¹ ^ 3) ⊆ c.output j := by
  obtain ⟨x, hx : c.Margin _ _, rfl⟩ := hp
  intro q hq
  obtain ⟨z, hz, rfl⟩ := h.lift_small (hx.rect (by price only [h.jp])) hq
  have hm : c.Margin z j⁻¹ := fun i => shift (hx i) hz (two_mul _).ge
  exact ⟨z, ⟨hm.rect h.jp.le, (hm 0).2⟩, rfl⟩

end Safe
end Cut

/-! ### Punching -/

variable [Epoch]

/-- All conditions on a cut for punching: geometric hypotheses together
with Rough (validity, scale bounds, vacuum accuracy), using region R's
actual metric and auxiliary field.

J is the scale at which we invoke Rough; σ is its K-exponent. It also
controls our cutoff resolution (`mist`). -/
structure Armed (R : Region) (J : Scale) (σ : ℝ) (c : ℋ Cut) : Prop where
  pos : 0 < σ
  price : K.Mag σ J.val
  chron : Ev (Chron R.actual)
  size : ∃ C : ℝ, Ev (∀ x, temporalSize (tensor R.actual x) ≤ C)
  bridges : Ev (c.Bridges J.val R.actual R.aux)
  valid : Ev (c.Valid probes budget J.val)
  coarse (w) : Ev (c.Coarse J.val w)
  accuracy : ∃ e < -(σ * budget), ∀ x : ℋ (X 4), Ev (x ∈ c.enlarge J.val) →
    K.Bd e (R.frozen.C R.actual (c.B.y x)) ∧ K.Bd e (R.frozen.F R.actual (c.B.y x))

namespace Armed

variable {R : Region} {J : Scale} {σ : ℝ} {c : ℋ Cut} {k : Shape}
    {D : ℋ (Set (X 4))} {n : ℕ} {x b : ℝ} {f : ℋ (Bad.Field k)}

theorem safe (h : Armed R J σ c) : Ev (c.Safe J.val R.actual R.aux) := by
  evt [h.chron, h.bridges, h.valid, J.large 10, h.coarse []] with tm br v l cs
  exact ⟨br, v, tm, l, cs⟩

private lemma good (h : Armed R J σ c) : Good probes budget J c.toCorridor := by
  obtain ⟨C, bd⟩ := h.size
  refine ⟨h.valid, h.coarse, C, ?_⟩
  evt [h.bridges, bd] with br bd
  rw [br.metric]
  exact fun x _ => bd _

private lemma accurate (h : Armed R J σ c) : Ev (c.Accurate J.val budget) := by
  obtain ⟨e, lt, point⟩ := h.accuracy
  refine Ev.forall_imp.mpr fun x hx => ?_
  have low := (h.price.pow budget).inv.2
  evt [h.bridges, (point x hx).1.ev_lt low lt, (point x hx).2.ev_lt low lt] with br hc hf
  have nn := inv_nonneg.mpr (pow_nonneg J.pos.le budget)
  rw [Real.norm_of_nonneg nn] at hc hf
  refine (pi_norm_le_iff_of_nonneg nn).mpr fun i => ?_
  have fr : c.B.frozen = R.frozen := by rw [Box.frozen, Region.frozen, br.aux]
  rw [Box.error, fr, br.metric]
  cases i with
  | inl i => exact (norm_le_pi_norm _ i).trans hc.le
  | inr i => exact (norm_le_pi_norm _ i).trans hf.le

omit [Epoch] in
private lemma upr {d : ℝ} (h : (View.all K (X 4)).Low n b f) (hd : b < d) :
    Ev (Upr f D n (K.val ^ d)) := by
  exact Ev.forall_imp.mpr fun p _ => Ev.forall_words fun w hw =>
    View.bd_all.mp (h.jet w hw) p d hd

/-- Run Rough and convert its estimates to K-exponents.

* Estimate order m costs through order m+budget on input, with additional
  loss (m+1) · budget · σ (we'll allow a little slack on top).
* Thus at order n we pay for a fixed number of derivatives. Above n, we
  propagate slope x to slope x + budget · σ, independent increment.

We also carry the *exact* equation and support constraint on Rough's
output region. -/
private lemma run (h : Armed R J σ c) (hx : 0 ≤ x)
    (hf : Bound k D n x b f) (ha : Ev (c.Admissible J.val D)) :
    ∃ v : ℋ (Bad.Field k), Ev (Nice v (c.output J.val) D) ∧
      Ev (EqOn (op R k v) f (c.output J.val)) ∧
      (View.of K (c.output J.val)).Band n (x + budget * σ)
        (b + (budget + 1) * (x + (n+1 : ℝ) * σ)) v := by
  let v : ℋ (Bad.Field k) := solve k J.val c.toCorridor f
  have est (m : ℕ) : Ev (
      Nice v (c.output J.val) D ∧ EqOn (op R k v) f (c.output J.val) ∧
      c.Estimate J.val budget f v m) := by
    evt [estimate k J c.toCorridor h.good h.accurate m, h.bridges, ha, hf.smooth, hf.supp]
      with est br ha sm sp
    have nice : Nice f c.pts D :=
      ⟨⟨univ, isOpen_univ, subset_univ _, sm⟩, fun _ _ n =>
        image_eq_zero_of_notMem_tsupport (fun t => n (sp t))⟩
    obtain ⟨a, b, c'⟩ := est D ha f nice
    refine ⟨a, ?_, c'⟩
    intro p hp
    have wave : c.B.wave k = k.wave R.frozen R.actual := by
      simp only [Box.wave, Box.frozen, Region.frozen, br.metric, br.aux]
    rw [op, ← wave]
    exact b p hp
  refine ⟨v, (est 0).mono fun a => a.1, (est 0).mono fun a => a.2.1,
    View.Band.intro ?_ ?_⟩
  · intro p hp
    change Ev (p ∈ c.output J.val) at hp
    apply UCAt.of_ev
    evt [hp, est 0] with hp e
    obtain ⟨_, _, sub, sm⟩ := e.1.smooth
    exact sm _ (sub hp)
  intro w
  apply View.bd_of.mpr
  intro p hp
  let m := n + (w.length - n)
  have hw : w.length ≤ m := le_add_tsub
  let d := b + ((m + budget - n : ℕ) : ℝ) * max x 0 + σ
  -- `d` suffices on input at Rough's order m+budget (`inp`), and
  -- the output bound follows by paying for `factor`.
  have inp := upr (D := c.pts) (d := d) (hf.band (m + budget))
    (lt_add_of_pos_right _ h.pos)
  have factor := (h.price.1.pow (budget * (m + 1))).mul (K.pow_mag d).1
  apply (factor.mono_left ?_).mono
  · unfold d m
    rw [Nat.add_assoc n _ budget, Nat.add_sub_cancel_left]
    price only [h.pos, hx]
  · evt [inp, est m, hp] with inp est hp
    exact (est.2.2 _ (Real.rpow_pos_of_pos K.pos d).le inp p hp w hw).trans (le_abs_self _)

/-- A cutoff at scale J⁻⁴, using fog on arbitrary sets. -/
private lemma mist (h : Armed R J σ c) (U : ℋ (Set (X 4))) (n : ℕ) :
    ∃ m : ℋ (X 4 → ℝ),
      Ev (COn ⊤ m univ) ∧
      Ev (∀ p ∈ tsupport m, ∃ q ∈ U, p ∈ closedBall q (J.val⁻¹ ^ 3)) ∧
      Ev (∀ p ∈ U, m =ᶠ[𝓝 p] fun _ => 1) ∧
      (View.all K (X 4)).Band n (4 * σ) (n * (4 * σ)) m := by
  let δ : ℋ ℝ := J.val⁻¹ ^ 4
  have pos [Cur] : 0 < δ := pow_pos (inv_pos.mpr J.pos) _
  refine ⟨fog U δ, Ev.all (fun _ _ => fog_cAt pos _ _), ?_, ?_, ?_⟩
  · evt [J.large 2] with large
    intro p hp
    obtain ⟨q, hq, near⟩ := near_of_mem_tsupport_fog pos hp
    have cmp : 2 * δ ≤ J.val⁻¹ ^ 3 := by price! +logs only [large]
    exact ⟨q, hq, near.le.trans cmp⟩
  · exact Ev.all fun p hp => fog_eventually_one pos hp (by rw [dist_self]; exact pos.le)
  · have lo : K.Lo (-(4 * σ)) δ := by
      rw [show -(4 * σ) = -σ * ↑(4 : ℕ) by price only]
      exact (h.price.inv.pow 4).2
    simpa only [Nat.sub_zero, zero_add, max_eq_left (show 0 ≤ 4 * σ by price only [h.pos])]
      using (fog_band (Ev.all pos) lo U).trade n

/-- Punch a single corridor. The support set needn't be in the corridor;
the solution keeps this support and only claims the equation on crests. -/
theorem punch (h : Armed R J σ c) (hx : 0 ≤ x)
    (hf : Bound k D n x b f) (ha : Ev (c.Admissible J.val D)) :
    ∃ v : ℋ (Bad.Field k),
      Bound k D n (x + (budget + 6) * σ)
        (b + (budget + 6) * (x + (n+1 : ℝ) * σ)) v ∧
      Ev (EqOn (op R k v) f (c.crest J.val)) := by
  obtain ⟨v, nice, eqn, band⟩ := h.run hx hf ha
  -- Truncate v to tsupport in Rough's output region, thus also within D:
  -- v already vanishes off D there, and D is closed.
  obtain ⟨m, sm, supp, eq, mb⟩ := h.mist (c.crest J.val) n
  let U : ℋ (Set (X 4)) := c.output J.val
  refine ⟨m • v, Bound.enlarge (Z := D ∩ U)
    (Bound.of_local (U := U) (Ev.all fun h => h.2) ?_ ?_ ?_) (Ev.all fun h => h.1), ?_⟩
  · evt [nice, sm]
    obtain ⟨_, _, sub, vsm⟩ := nice.smooth
    exact fun p hp => (sm p trivial).smul (vsm _ (sub hp))
  · evt [nice, supp, h.safe, ha] with nice supp safe ha
    have sub : tsupport m ⊆ U := by
      intro p hp
      obtain ⟨_, hq, near⟩ := supp p hp
      exact safe.crest_ball hq near
    have u := (tsupport_smul_subset_left m v).trans sub
    refine subset_inter (closure_minimal ?_ ha.closed) u
    intro p hp
    by_contra n
    have z := nice.support p (u (subset_tsupport _ hp)) n
    exact hp (by change m p • v p = 0; rw [z, smul_zero])
  · let y := x + (budget + 6) * σ
    have vu : x + budget * σ ≤ y := by price! only [h.pos]
    have mu : 4 * σ ≤ y := by price! only [hx, h.pos]
    exact ((band.widen vu).smul_left ((mb.widen mu).restrict
      (fun _ _ => ⟨trivial, .refl⟩))).grow (by price only [h.pos, hx])
  · evt [eqn, eq, h.safe] with eqn eq safe
    intro p hp
    have same : m • v =ᶠ[𝓝 p] v := by
      filter_upwards [eq p hp] with q hq
      change m q • v q = v q
      rw [hq, one_smul]
    apply (Twin.single_congr _ same).trans
    exact eqn (safe.crest_ball hp (mem_closedBall_self (pow_nonneg safe.jp.le _)))

/-- Sweep a cut for targets after cylinder time a. Use a softened time gate
for support. If earlier targets happen to be in the seed as well, vanishing
of the input there still implies vanishing of the correction's wave operator. -/
theorem sweep (h : Armed R J σ c) (hx : 0 ≤ x) (a : ℋ ℝ)
    (hf : Bound k D n x b f) (cl : Ev (IsClosed D)) (st : Ev (Stable R.actual c.pts D)) :
    ∃ v : ℋ (Bad.Field k),
      Bound k (c.pts ∩ (D ∩ after (a - J.val⁻¹))) n
        (x + (budget + 10) * σ)
        (b + (10 * budget + 60) * (x + (n+1 : ℝ) * σ)) v ∧
      Ev (∀ p ∈ c.seed J.val, a ≤ p 0 ∨ f p = 0 → op R k v p = f p) := by
  obtain ⟨m, sm, supp, eq, mb⟩ := h.mist (c.seed J.val ∩ after a) n
  have xu : x ≤ x + 4 * σ := by price only [h.pos]
  let U : ℋ (Set (X 4)) := c.belt J.val ∩ (D ∩ after (a - J.val⁻¹))
  -- Localize f to the belt and softened time range; this new allowed
  -- support U is itself admissible thanks to the margins.
  have bp : Bound k U n (x + 4 * σ) (n * (4 * σ) + b) (m • f) := by
    refine ⟨?_, ?_, (hf.band.widen xu).smul_left (mb.widen (by price only [hx]))⟩
    · evt [sm, hf.smooth] with sm sf
      exact fun p hp => (sm p hp).smul (sf p hp)
    evt [supp, hf.supp, h.safe] with supp sp safe
    intro p hp
    obtain ⟨q, ⟨seed, t⟩, near⟩ := supp p (tsupport_smul_subset_left m f hp)
    refine ⟨(safe.seed_ball seed near).1, sp (tsupport_smul_subset_right m f hp), ?_⟩
    rw [mem_closedBall] at near
    change a ≤ q 0 at t
    have r : J.val⁻¹ ^ 3 ≤ J.val⁻¹ := by price +logs only [safe.large]
    change a - J.val⁻¹ ≤ p 0
    price only [t, (ibd (near.trans r) 0).1]
  have ha : Ev (c.Admissible J.val U) := by
    evt [cl, st, h.safe] with cl st safe
    exact safe.admissible (cl.inter (closed_after _)) (st.inter (safe.chron.after_stable _))
  obtain ⟨v, bv, eqn⟩ := h.punch (hx.trans xu) bp ha
  refine ⟨v, (bv.enlarge ?_).weaken (by price only []) (by price only [hx, h.pos]), ?_⟩
  · evt []
    exact inter_subset_inter_left _ (c.belt_pts J.val)
  evt [eqn, eq, h.safe] with eqn eq safe
  intro p hp t
  apply (eqn (safe.seed_crest hp)).trans
  change m p • f p = f p
  rcases t with t | z
  · have e : m p = 1 := (eq p ⟨hp, t⟩).self_of_nhds
    rw [e, one_smul]
  · rw [z, smul_zero]

end Armed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

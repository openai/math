module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Wing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Slice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntParam -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Slice-respecting extension theorem

We extend smooth fields from work to smooth spatially periodic fields.
No differential equation is imposed on the extension. Importantly:
* even at a single time, the values depend only on values of the input
  on the corresponding work slice;
* we retain mixed spacetime norms on each slice (through arbitrary
  finite order, up to subpower factors), not just an estimate integrating
  in time.

See `Wing` in Outer.Wing (specification).

We change spatial coordinates by a smooth radial map from the disk (ball
in space, radius 0.2) to a work slice. Pull in the field, extend in space,
pull back out and periodize after cutoff (`lift`). Three estimates chained
together in `Warp.lift_cost`:

* `Cross.mixed`: the pull, at either end, preserves the budget for mixed
  norms; this is a change of variables, then product estimate for higher
  derivatives.
* `spread_cost`: fixed-domain extension preserves the budget. Use
  spatial Sobolev extension commuting with time derivatives.
* `smooth_cost`: budget also preserved through cutoff and periodization.

Assumes usual desk/rim facts, in particular boundaries of the work slices
are graphs of radius over angle, smoothly depending on time, with
derivatives (each standard order) subpower away from the origin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false

noncomputable section

-- begin internal

namespace FoldWing
open StableAttractors.Extensions
open scoped Accelerate Real
open Cyl ER Set _root_.Filter Topology Metric

section

/-! ### A smooth radial straightening -/

def grow (c r : ℝ) := (c-0.2)*Real.smoothTransition (10*r-1)
def radius (c r : ℝ) := r + grow c r
def shrink (c : ℝ) := Function.invFun (radius c)

theorem grow_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (Function.uncurry grow) := by
  unfold grow Function.uncurry; fun_prop

theorem radius_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (Function.uncurry radius) :=
  contDiff_snd.add grow_cd

variable {c r : ℝ}

theorem radius_small (c) (h : r ≤ 0.1) : radius c r = r := by
  rw [radius, grow, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem radius_rim (c) : radius c 0.2 = c := by
  rw [radius, grow, Real.smoothTransition.one_of_one_le (by norm_num)]
  rw [mul_one, add_sub_cancel]

theorem grow_mono (hc : 0.2 < c) : Monotone (grow c) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (sub_le_sub_right (by gcongr) _)) (sub_nonneg.mpr hc.le)

theorem radial_lb (hc : 0.2 < c) (r) : r ≤ radius c r :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hc.le) (Real.smoothTransition.nonneg _))

theorem radial_mono (hc : 0.2 < c) : StrictMono (radius c) :=
  fun _ _ h => add_lt_add_of_lt_of_le h (grow_mono hc h.le)

theorem shrink_radius (hc : 0.2 < c) (r) : shrink c (radius c r) = r :=
  Function.leftInverse_invFun (radial_mono hc).injective r

theorem radius_shrink (hc : 0.2 < c) (r) : radius c (shrink c r) = r := by
  apply Function.invFun_eq
  have lo := min_le_left r 0.1
  have cont : Continuous (radius c) := radius_cd.continuous.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨x, _, e⟩ := intermediate_value_Icc lo cont.continuousOn
    (show r ∈ Icc _ _ from ⟨by rw [radius_small c (min_le_right ..)]; exact lo, radial_lb hc _⟩)
  exact ⟨x, e⟩

theorem shrink_cd (hc : 0.2 < c) (r) :
    CAt ⊤ (Function.uncurry shrink) (c, r) := by
  let F := fun p : (ℝ × ℝ) × ℝ => radius p.1.1 p.2 - p.1.2
  let y := shrink c r
  have cd : CAt ⊤ F ((c, r), y) :=
    ((radius_cd.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd).contDiffAt
  have dy : Differentiable ℝ (grow c) := (grow_cd.differentiable (by decide)).comp
    ((differentiable_const c).prodMk differentiable_id)
  obtain ⟨_, sm, -, eq, -⟩ := cd.implicit_solution_real (by decide)
    (((hasDerivAt_id y).add (dy y).hasDerivAt).sub_const r)
    (add_pos_of_pos_of_nonneg zero_lt_one (grow_mono hc).deriv_nonneg).ne'
  have z : F ((c, r), y) = 0 := sub_eq_zero.mpr (radius_shrink hc r)
  refine sm.congr_of_eventuallyEq ?_
  filter_upwards [eq, continuous_fst.continuousAt.eventually (lt_mem_nhds hc)] with x e p
  exact (radial_mono p).injective ((radius_shrink p _).trans
    (sub_eq_zero.mp (e.trans z)).symm)

def bend : Bool → ℝ → ℝ → ℝ
  | true => radius
  | false => shrink

variable (i : Bool)

theorem bend_cd (hc : 0.2 < c) : CAt ⊤ (Function.uncurry (bend i)) (c, r) := by
  cases i
  · exact shrink_cd hc _
  · exact radius_cd.contDiffAt

theorem bend_small (hc : 0.2 < c) (l : r ≤ 0.1) :
    bend i c r = r := by
  cases i
  · apply (radial_mono hc).injective
    rw [bend, radius_shrink hc, radius_small c l]
  · exact radius_small _ l

theorem bend_inv (hc : 0.2 < c) (r) : bend (!i) c (bend i c r) = r := by
  cases i
  · exact radius_shrink hc _
  · exact shrink_radius hc _

theorem bend_pos (hc : 0.2 < c) (p : 0 < r) : 0 < bend i c r := by
  cases i
  · apply (radial_mono hc).lt_iff_lt.mp
    rw [bend, radius_shrink hc, radius_small c (by norm_num)]
    exact p
  · exact lt_of_lt_of_le p (radial_lb hc r)

def vec (p : ℝ × X 3) := bend i p.1 (len p.2) • ang p.2

theorem vec_small (hc : 0.2 < c) {y : X 3} (l : len y ≤ 0.1) :
    vec i (c, y) = y := by
  rw [vec, bend_small i hc l, len_smul_ang]

theorem vec_ang (hc : 0.2 < c) (y : X 3) :
    ang (vec i (c, y)) = ang y := by
  by_cases e : y = 0
  · simp [e, vec]
  · rw [vec, ang_smul (bend_pos i hc (len_pos.mpr e)), ang_ang]

theorem vec_len (hc : 0.2 < c) (y : X 3) :
    len (vec i (c, y)) = bend i c (len y) := by
  rw [vec]
  by_cases e : y = 0
  · rw [e, len_zero, bend_small i hc (by norm_num)]
    simp
  · rw [len_smul, abs_of_pos (bend_pos i hc (len_pos.mpr e)), len_ang e, mul_one]

theorem vec_inv (hc : 0.2 < c) (y : X 3) :
    vec (!i) (c, vec i (c, y)) = y := by
  rw [vec, vec_ang i hc, vec_len i hc, bend_inv i hc, len_smul_ang]

theorem vec_cd (hc : 0.2 < c) {y : X 3} (p : 0 < len y) :
    CAt ⊤ (vec i) (c, y) :=
  ((bend_cd i hc).comp (f := fun p => (p.1, len p.2)) (c, y) (contDiffAt_fst.prodMk
    ((contDiffAt_len (len_pos.mp p)).comp (f := Prod.snd) (c, y) contDiffAt_snd))).smul
      ((contDiffAt_ang (len_pos.mp p)).comp (f := Prod.snd) (c, y) contDiffAt_snd)

theorem norm_le_of_polar {y z : X 3} (e : ang y = ang z) (le : len y ≤ len z) :
    ‖y‖ ≤ ‖z‖ := by
  rw [←len_smul_ang y, ←len_smul_ang z, norm_smul, norm_smul,
    Real.norm_of_nonneg (len_nonneg _), Real.norm_of_nonneg (len_nonneg _), e]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

def space (h : Horizon) (x : X 4) := vec i (h x, x.tail)

/-- The space-time map, keeping time and angle. In both cases
the parameter used in the radial map is `h x` (wall radius).
`true` takes radius .2 to the wall; `false` returns. Both are
identity near radius zero. The return only shrinks, mapping
the periodic cell into itself. -/
def shiftMap (h : Horizon) (x : X 4) := X.cons (x 0) (space i h x)

def onRow (h : Horizon) (t : ℝ) := space i h ∘ X.cons t

theorem shift_cons (h : Horizon) (t : ℝ) (y) :
    shiftMap i h (X.cons t y) = X.cons t (onRow i h t y) := by
  rw [shiftMap, X.cons_zero]
  rfl

section
variable [Epoch] [Cur] {s : ℝ} {h : Horizon} (g : WorkGraph s h)
include g

theorem gap_hi (x) : 0.2 < h x := lt_trans (by norm_num) (g.range x).1

theorem same_dir (x) : h (shiftMap i h x) = h x := by
  rw [g.const, shiftMap, X.cons_zero, X.tail_cons, space, vec_ang i (gap_hi g x)]
  exact (g.const x).symm

theorem invert (x) : shiftMap (!i) h (shiftMap i h x) = x := by
  rw [shiftMap, space, same_dir i g, shiftMap, X.cons_zero, X.tail_cons, space,
    vec_inv i (gap_hi g x), X.cons_tail]

theorem shift_mem (x) : shiftMap true h x ∈ work s ↔ rad x ≤ 0.2 := by
  rw [g.mem, gap, same_dir _ g, shiftMap, rad_cons, space, vec_len true (gap_hi g x), bend,
    sub_nonpos]
  simpa only [radius_rim, rad] using
    ((radial_mono (gap_hi g x)).le_iff_le (a := rad x) (b := 0.2))

theorem center {x} (l : rad x < 0.1) :
    space i h =ᶠ[𝓝 x] X.tail :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds l)).mono
    (fun _ lt => vec_small i (gap_hi g _) lt.le)

theorem space_reg (x) : CAt ⊤ (space i h) x := by
  by_cases p : 0 < rad x
  · exact (vec_cd i (gap_hi g x) p).comp (f := fun y => (h y, y.tail)) x
      ((g.reg x p).prodMk X.contDiff_tail.contDiffAt)
  exact CAt.congr X.contDiff_tail.contDiffAt
    (center i g (lt_of_le_of_lt (not_lt.mp p) (by norm_num)))

theorem shift_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (shiftMap i h) :=
  (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).contDiff.xcons
    (contDiff_iff_contDiffAt.mpr (space_reg i g))

variable (t : ℝ)

theorem inverseRow : Function.LeftInverse (onRow (!i) h t) (onRow i h t) := by
  intro y
  have e := invert i g (X.cons t y)
  rw [shift_cons, shift_cons] at e
  simpa only [X.tail_cons] using congrArg X.tail e

theorem onRow_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (onRow i h t) :=
  (contDiff_iff_contDiffAt.mpr (space_reg i g)).comp
    (contDiff_const.xcons contDiff_id)

theorem det_max :
    ∃ z ∈ cell, ∀ y ∈ cell,
      |(fderiv ℝ (onRow i h t) y).det| ≤ |(fderiv ℝ (onRow i h t) z).det| :=
  (isCompact_closedBall ..).exists_isMaxOn ⟨_, mem_closedBall_self Real.pi_pos.le⟩
    ((ContinuousLinearMap.continuous_det.comp
      ((onRow_cd i g t).continuous_fderiv (by decide))).abs.continuousOn)

theorem pulled {a b : Set (X 3)} {j : ℝ} (nj : 0 ≤ j) (m : MapsTo (onRow i h t) a b)
    (bound : ∀ y ∈ b, |(fderiv ℝ (onRow (!i) h t) y).det| ≤ j) :
    HPull a (onRow i h t) b j := by
  have inv := inverseRow i g t
  refine hPull_of_det (fun _ m' => m (interior_subset m')) inv.injective.injOn
    (fun _ _ => (CAt.lower (onRow_cd i g t).contDiffAt le_top)) nj (fun x mx => ?_)
  have e := congrArg ContinuousLinearMap.det (fderiv_comp x
    ((onRow_cd (!i) g t).differentiable (by decide) _)
    ((onRow_cd i g t).differentiable (by decide) _))
  rw [inv.comp_eq_id, fderiv_id] at e
  change LinearMap.det (LinearMap.id (M := X 3)) = LinearMap.det (LinearMap.comp _ _) at e
  rw [LinearMap.det_id, LinearMap.det_comp] at e
  have h := congrArg abs e
  rw [abs_one, abs_mul] at h
  exact h.le.trans (mul_le_mul_of_nonneg_right (bound _ (m (interior_subset mx))) (abs_nonneg _))

end

/-! ### Bounds in powers -/

variable {x : ℋ (X 4)}

theorem in_box (hx : Ev (x.tail ∈ cell)) : K.g.Safe cell x.tail :=
  .of_compact (isCompact_closedBall ..) hx

theorem tail_sym (hx : Ev (x.tail ∈ cell)) :
    K.g.Sym ⊤ X.tail x (fun _ => 1) 1 :=
  (Gauge.Drift.id.clm (X.tailL _)).sym (in_box hx).dom

theorem det_cost {u : ℋ (X 3 → X 3)} {y : ℋ (X 3)}
    (a : K.g.Sym ⊤ u y (fun _ => 1) 1) :
    K.g.Dom (fderiv ℝ u y).det 1 := by
  have box (j : Fin 3) : K.g.Box (fun _ => 1) (pd j u y) 1 := fun k => by
    simpa using! (a.bound_one [j] le_top).clm (Axes.coord k)
  simpa using K.g.det_box (L := fderiv ℝ u y) (c := fun _ => 1) box

variable [Epoch]

structure Warp (s : ℋ ℝ) (h : ℋ Horizon) : Prop where
  rim : Rims
  level : Ev (s ∈ levels)
  graph : Ev (WorkGraph s h)

variable {s : ℋ ℝ} {h : ℋ Horizon}

theorem Warp.wall (w : Warp s h) (hx : Ev (0.01 ≤ rad x)) :
    K.g.Sym ⊤ h x (fun _ => 1) 1 := by
  refine .of_one_cost (fun _ l => ?_) (fun a _ _ => ?_)
  · evt [w.graph, hx] with gr m
    exact (gr.reg _ (lt_of_lt_of_le (by norm_num) m)).lower l
  · have b := w.rim.graph_bd w.level w.graph a.length hx
    have c := (Scale.Bd.zero_iff.mp b).clm (.proj ⟨a, le_rfl⟩)
    exact c

/-- Derivative bounds on the spatial component. Off center we have
a smooth function on a compact set swept by the parameters.
Near center, no need to control the wall itself. -/
theorem Warp.tail (w : Warp s h) (hx : Ev (x.tail ∈ cell)) :
    K.g.Sym ⊤ (space i h) x (fun _ => 1) 1 := by
  by_cases p : Ev (0.01 ≤ rad x)
  · refine ((w.wall p).prodMk (tail_sym hx)).smooth (g := vec i)
      (S := Icc 0.23 0.27 ×ˢ (cell ∩ {y | 0.01 ≤ len y})) ?_ ?_
    · exact fun _ m => vec_cd i (lt_of_lt_of_le (by norm_num) m.1.1)
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.01) m.2.2)
    · refine .of_compact (isCompact_Icc.prod ((isCompact_closedBall ..).inter_right
        (isClosed_le continuous_const continuous_len))) ?_
      evt [w.graph, p, hx] with gr m b
      exact ⟨Ioo_subset_Icc_self (gr.range _), b, m⟩
  · refine (tail_sym hx).congr ?_
    evt [w.graph, Ev.not_iff.mpr p] with gr m
    exact center i gr ((not_le.mp m).trans (by norm_num))

theorem Warp.shift (w : Warp s h) (hx : Ev (x.tail ∈ cell)) :
    K.g.Drift ⊤ (shiftMap i h) x (fun _ => 1) 1 :=
  ((Gauge.Drift.id.clm (.proj 0 : X 4 →L[ℝ] ℝ)).prodMk (w.tail i hx).drift).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem Warp.det (w : Warp s h) {y : ℋ (X 3)} (t : ℋ ℝ) (hy : Ev (y ∈ cell)) :
    K.g.Dom (fderiv ℝ (onRow i h t) y).det 1 := by
  refine det_cost ((w.tail i (by simpa)).comp (Gauge.Drift.fits_one ?_))
  exact ((Gauge.Drift.const t).prodMk .id).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

/-! ### Slice pulls -/

/-- Domains for a spatial pullback. Direction is that of the point map. -/
structure Cross (i : Bool) (h : ℋ Horizon) (a b : Leaf) : Prop where
  time : Ev (a.t = b.t)
  map : Ev (MapsTo (onRow i h a.t) a.D b.D)
  ina : Ev (a.D ⊆ cell)
  inb : Ev (b.D ⊆ cell)

variable {i} {a b : Leaf} {p : Purse} {n : ℕ}
variable (w : Warp s h) (rel : Cross i h a b)
include w rel

/-- Pay for the inverse Jacobian determinant uniformly: any internal
point is allowed in the bound in `Warp.det`, so use maximizers. -/
theorem Cross.pull :
    ∃ j : ℋ ℝ, (1 : Purse).covers (Real.sqrt j) ∧ Ev (HPull a.D (onRow i h a.t) b.D j) := by
  obtain ⟨z, mz⟩ := Ev.exists_iff.mp (w.graph.mono (fun g => det_max (!i) g a.t))
  have cost := w.det (!i) a.t (mz.mono And.left)
  refine ⟨|(fderiv ℝ (onRow (!i) h a.t) z).det|, ?_, ?_⟩
  · refine Gauge.Dom.trans (.of_le ?_) ((Gauge.Dom.const (1:ℝ)).add cost.norm)
    refine Ev.all ?_
    intro
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) two_ne_zero)⟩
  evt [w.graph, rel.map, mz, rel.inb] with g map zmax mb
  exact pulled i g _ (abs_nonneg _) map (fun y m => zmax.2 y (mb m))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ℋ (Field E)}

theorem Cross.reg (r : b.Reg n u) : a.Reg n (u ∘ shiftMap i h) := by
  unfold Leaf.Reg at *
  evt [rel.time, rel.map, w.graph, r] with e m g r
  intro y hy
  refine ContDiffAt.comp _ ?_ (CAt.lower (shift_cd i g).contDiffAt le_top)
  rw [shift_cons]
  rw [←e] at r
  exact r _ (m hy)

variable [FiniteDimensional ℝ E]

theorem Cross.surface (hu : b.Z p n u) :
    a.H p 0 ((u ∘ shiftMap i h) ∘ X.cons a.t) := by
  have reg := rel.reg w hu.reg
  obtain ⟨j, c, pull⟩ := rel.pull w
  have old := hu.surface.lower (Nat.zero_le n)
  refine ⟨((reg.trace 0 (Nat.zero_le n)).and a.compact).mono (fun d => d.1.hOn d.2), ?_⟩
  have cost := c.mul old.cost
  rw [one_mul] at cost
  apply cost.less
  evt [pull, rel.time, old.reg] with hp e r
  refine ⟨hNorm_nonneg .., ?_⟩
  have e' : (u ∘ shiftMap i h) ∘ X.cons a.t = (u ∘ X.cons b.t) ∘ onRow i h a.t := by
    funext y
    simp only [Function.comp_apply, shift_cons, e]
  rw [e', hNorm_order_zero, hNorm_order_zero]
  exact hp.lpNorm_le r.mem.lp

theorem Cross.shift (j) :
    a.Z 1 n (pd j (shiftMap i h)) := by
  refine Leaf.Mixed.of_pointwise ?_ ?_
  · unfold Leaf.Reg
    evt [w.graph] with g
    exact fun _ _ => CAt.pd (shift_cd i g).contDiffAt j le_top
  intro v _ y m
  have q := w.shift i (x := X.cons a.t y) (by
    evt [rel.ina, m] with sub m
    rw [X.tail_cons]
    exact sub m)
  refine Purse.Pays.bid_iff.mpr ?_
  simpa using (q.pd j (l := ⊤) le_top).bound_one v le_top

omit [Epoch] w rel in
theorem z_scale {f : ℋ (Field ℝ)} (hf : a.Z 1 (n+2) f) (hu : a.Z p n u) :
    a.Z p n (fun y => f y • u y) := by
  simpa using hf.bil hu (ContinuousLinearMap.lsmul ℝ ℝ) (by omega) (le_refl n) (by omega)

/-- Mixed derivative estimate for space-time pullback.
Order zero follows by spatial change-of-variables. In positive order,
control each first derivative at remaining order: products of lower-order
pullbacks with partials of the map (controlled two orders higher). -/
theorem Cross.mixed (hu : b.Z p n u) :
    a.Z p n (u ∘ shiftMap i h) := by
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    refine Leaf.Mixed.build (rel.reg w hu.reg) (rel.surface w hu) (fun j hn => ?_)
    have term (k : Fin 4) := z_scale ((rel.shift w j).clm (Axes.coord k))
      (ih (n-1) (by omega) (hu.pder k (by omega)))
    refine (Leaf.Mixed.sum Finset.univ (fun k _ => term k)).germ ?_
    evt [rel.time, rel.map, w.graph, hu.reg.ev] with e m g r
    intro y hy
    have cd : CAt 1 u (shiftMap i h (X.cons a.t y)) := by
      rw [shift_cons]
      rw [← e] at r
      exact (r _ (m hy)).lower (by exact_mod_cast hn)
    filter_upwards [(shift_cd i g).continuous.continuousAt.eventually (cd.eventually (by decide))]
      with z hz
    exact (pd_comp j (hz.differentiableAt (by decide))
      ((shift_cd i g).differentiable (by decide) _)).symm

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The fixed-domain spatial extension -/

def disk := {y : X 3 | len y ≤ 0.2}

theorem disk_lip : LipDomain disk := lipDomain_len_le (by norm_num)

theorem disk_compact : IsCompact disk :=
  (isCompact_closedBall (0 : X 3) 0.2).of_isClosed_subset
    (isClosed_le continuous_len continuous_const)
    (fun _ m => mem_closedBall_zero_iff.mpr ((norm_le_len _).trans m))

def shape := (disk_lip.hGeom disk_compact.isBounded).choose
theorem geom : HGeom disk shape := (disk_lip.hGeom disk_compact.isBounded).choose_spec

def spread (v : Field E) : Field E :=
  fun x => hExt disk shape (v ∘ X.cons (x 0)) x.tail

theorem spread_cons (v : Field E) (t : ℝ) (y) :
    spread v (X.cons t y) = hExt disk shape (v ∘ X.cons t) y := by
  rw [spread, X.cons_zero, X.tail_cons]

open MeasureTheory in
theorem disk_congr {f g : X 3 → E} (e : EqOn f g disk) :
    hExt disk shape f = hExt disk shape g :=
  hExt_congr geom ((ae_restrict_mem isOpen_interior.measurableSet).mono
    (fun _ m => e (interior_subset m)))

omit [FiniteDimensional ℝ E] in
theorem time_trace {v : Field E} {y} (r : ∀ t, CAt ⊤ v (X.cons t y)) (j : ℕ) :
    pds (List.replicate j ()) (fun t => v (X.cons t y)) = fun t => tPart t j v y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    rw [List.replicate_succ, pds_cons, ih, pd_real, tPart, dTime, List.replicate_succ]
    have d : CAt 1 (dTime j v) (X.cons t y) := (r t).pds _ le_top
    exact (d.differentiableAt (by decide)).along_time.deriv

def OverDisk (v : Field E) :=
  ∀ y ∈ disk, ∀ t, CAt ⊤ v (X.cons t y)

variable {v : Field E}

omit [FiniteDimensional ℝ E] in
theorem OverDisk.param (hv : OverDisk v) (t) :
    ∀ y ∈ closure disk, CAt ⊤ (Function.uncurry fun t => v ∘ X.cons t) (t, y) := by
  rw [disk_compact.isClosed.closure_eq]
  exact fun _ m => (hv _ m t).comp (f := X.consEquiv 3) _ (X.consEquiv 3).contDiff.contDiffAt

theorem OverDisk.cd (hv : OverDisk v) : ContDiff ℝ (↑(⊤ : ℕ∞)) (spread v) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (cAt_hExt geom (hv.param (x 0)) x.tail).comp (f := (X.consEquiv 3).symm) x
      (X.consEquiv 3).symm.contDiff.contDiffAt

theorem OverDisk.agree (hv : OverDisk v) (t) (y) (m : y ∈ disk) :
    spread v (X.cons t y) = v (X.cons t y) := by
  rw [spread_cons]
  have cd : COn (2:ℕ) (v ∘ X.cons t) disk := fun _ i =>
    ((hv _ i t).lower le_top).comp _ (contDiffAt_const.xcons contDiffAt_id)
  exact (cd.hOn disk_compact).eq_extend geom (by decide) m

theorem OverDisk.trace (hv : OverDisk v) (t) (j) :
    tPart t j (spread v) = hExt disk shape (tPart t j v) := by
  funext y
  rw [← congrFun (time_trace (y := y) (fun _ => hv.cd.contDiffAt) j) t]
  simp only [spread_cons]
  rw [pds_hExt geom (hv.param t)]
  exact congrFun (disk_congr (fun z m => congrFun (time_trace (hv z m) j) t)) y

theorem disk_zero : hExt disk shape (0 : X 3 → E) = 0 := by
  simpa using (hOn_zero (E := E) (n := 2)).mem.extend_smul geom (by decide) 0

def plate := Leaf.fixed disk disk_compact disk_lip

theorem spread_cost (a : Leaf) {p : Purse} {n : ℕ} {u : ℋ (Field E)}
    (hv : Ev (OverDisk u)) (hu : (plate a.t).Z p n u) :
    a.Z p n (spread u) := by
  have reg : a.Reg n (spread u) :=
    hv.mono (fun h _ _ => CAt.lower h.cd.contDiffAt le_top)
  refine Leaf.Mixed.of_trace reg (fun j le => ⟨((reg.trace j (by omega)).and a.compact).mono
    (fun d => d.1.hOn d.2), ?_⟩)
  have old := hu.traces j le le_top
  apply (old.cost.const_mul (hExtCost E 3 (n-j) shape)).less
  evt [hv, old.reg] with h r
  rw [h.trace]
  exact ⟨hNorm_nonneg .., ((r.mem.extend geom).norm_mono (subset_univ _)).trans
    (r.mem.norm_extend geom)⟩

/-! ### Cut off and periodize -/

open Slab

theorem cell_of_small {y : X 3} (h : len y ≤ 1) : y ∈ cell :=
  mem_closedBall_zero_iff.mpr ((norm_le_len _).trans
    (h.trans (one_le_two.trans Real.two_le_pi)))

def bump (y : X 3) := Real.smoothTransition (2-len y ^ 2)
def gate (x : X 4) := bump x.tail

theorem bump_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_len_sq)

theorem gate_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) gate :=
  bump_cd.comp X.contDiff_tail

theorem gate_zero (x : X 4) (p : 2 ≤ ‖x.tail‖) : gate x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith only [p.trans (norm_le_len _)])

theorem gate_one (x : X 4) (m : rad x ≤ 1) : gate x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    unfold rad at m
    nlinarith only [m, len_nonneg x.tail])

theorem gate_cost (t : ℋ ℝ) (n : ℕ) : (whole t).Z 1 n gate := by
  refine Leaf.Mixed.of_pointwise (Ev.all (fun _ _ => CAt.lower gate_cd.contDiffAt le_top))
    (fun w _ y m => Purse.Pays.bid_iff.mpr ?_)
  have b : Ev ((X.cons t y).tail ∈ cell) := by simpa
  exact ((tail_sym b).smooth
    (fun _ _ => bump_cd.contDiffAt) (in_box b)).bound_one w le_top

def cut (v : Field E) (x : X 4) := gate x • v x
def wrap (v : Field E) := cut v ∘ foldX

section
omit [FiniteDimensional ℝ E]

theorem collar (v : Field E) (x : X 4) (h : ‖x.tail‖ ∈ Icc (π-0.1) (π+0.1)) : cut v x = 0 := by
  rw [cut, gate_zero _ (by linarith only [Real.pi_gt_three, h.1]), zero_smul]

theorem wrap_eq (v : Field E) (x : X 4) (m : x.tail ∈ cell) :
    wrap v =ᶠ[𝓝 x] cut v :=
  (X.continuous_tail.norm.continuousAt.eventually
    (gt_mem_nhds ((mem_closedBall_zero_iff.mp m).trans_lt
      (lt_add_of_pos_right _ (by norm_num))))).mono fun _ l => comp_foldX_eq (collar v) l.le

theorem wrap_cd (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (wrap v) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cat_comp_foldX (collar v) (gate_cd.smul hv).contDiffAt

open Classical in
/-- Turn a smooth field into a `St` by cutoff and spatial periodization. -/
def smooth (v : Field E) : St E :=
  if hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v then
    ⟨wrap v, wrap_cd hv, fun x k => congrArg (cut v) (foldX_space x k)⟩
  else 0

theorem smooth_val (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) : (smooth v).val = wrap v := by
  rw [smooth, dite_eq_left hv]

end

theorem smooth_cost (t : ℋ ℝ) {u : ℋ (Field E)} {p : Purse} {n : ℕ}
    (hu : Ev (ContDiff ℝ (↑(⊤ : ℕ∞)) u)) (z : (whole t).Z p n u) :
    (whole t).Z p n (smooth u).val := by
  refine (z_scale (gate_cost t _) z).germ ?_
  evt [hu]
  rw [smooth_val hu]
  exact fun _ m => (wrap_eq _ _ (by rwa [X.tail_cons])).symm

/-! ### The assembled extension -/

def preLift (h : Horizon) (v : Field E) :=
  spread (v ∘ shiftMap true h) ∘ shiftMap false h

def lift (h : Horizon) (v : Field E) : St E :=
  smooth (preLift h v)

theorem lift_zero (h : Horizon) : lift h (0 : Field E) = 0 := by
  have e : preLift h (0 : Field E) = 0 := by
    funext x
    exact congrFun disk_zero _
  rw [lift, e]
  apply SM.val_injective
  rw [smooth_val (v := 0) contDiff_const]
  funext x
  exact smul_zero _

variable [Epoch]

section
variable [Cur] {s : ℝ} {h : Horizon} (g : WorkGraph s h)
include g

theorem maps_plate (t) : MapsTo (onRow true h t) disk (row s t) := by
  intro y m
  change X.cons _ _ ∈ work s
  rw [← shift_cons, shift_mem g, rad_cons]
  exact m

omit [FiniteDimensional ℝ E] in
theorem over (hv : COn ⊤ v (work s)) : OverDisk (v ∘ shiftMap true h) :=
  fun y m t => (hv _ ((shift_mem g _).mpr (by rwa [rad_cons]))).comp _ (shift_cd _ g).contDiffAt

theorem preLift_cd (hv : COn ⊤ v (work s)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (preLift h v) :=
  (over g hv).cd.comp (shift_cd false g)

theorem preLift_eq (hv : COn ⊤ v (work s)) {x} (m : x ∈ work s) :
    preLift h v x = v x := by
  have e : shiftMap true h (shiftMap false h x) = x := invert false g x
  have a := (shift_mem g _).mp (e.symm ▸ m)
  have b := (over g hv).agree ((shiftMap false h x) 0) _ a
  rwa [X.cons_tail, Function.comp_apply, e] at b

theorem preLift_slice {u : Field E} (t)
    (e : ∀ y ∈ row s t, u (X.cons t y) = v (X.cons t y)) (y) :
    preLift h u (X.cons t y) = preLift h v (X.cons t y) := by
  simp only [preLift, Function.comp_apply, shift_cons, spread_cons]
  refine congrFun (disk_congr (fun z m => ?_)) _
  simp only [Function.comp_apply, shift_cons]
  exact e _ (maps_plate g t m)

theorem graph_small {x} (m : x ∈ work s) : rad x ≤ 1 :=
  (sub_nonpos.mp ((g.mem x).mp m)).trans ((g.range x).2.le.trans (by norm_num))

theorem lift_spec : WingAt s (lift h (E := E)) where
  zero := lift_zero _
  eqOn hv x m := by
    have a := graph_small g m
    rw [lift, smooth_val (preLift_cd g hv), (wrap_eq _ x (cell_of_small a)).self_of_nhds,
      cut, gate_one _ a, one_smul, preLift_eq g hv m]
  slice hu hv t e y := by
    rw [lift, lift, smooth_val (preLift_cd g hu), smooth_val (preLift_cd g hv)]
    obtain ⟨z, hz⟩ : ∃ z, foldX (X.cons t y) = X.cons t z :=
      ⟨_, by simpa only [foldX_time, X.cons_zero] using (X.cons_tail (foldX (X.cons t y))).symm⟩
    simp only [wrap, Function.comp_apply, hz, cut, preLift_slice g t e]

theorem maps_cell (t) : MapsTo (onRow false h t) cell cell := by
  intro y m
  refine mem_closedBall_zero_iff.mpr (le_trans ?_ (mem_closedBall_zero_iff.mp m))
  rw [onRow, Function.comp_apply, space, X.tail_cons]
  apply norm_le_of_polar (vec_ang false (gap_hi g _) y)
  rw [vec_len false (gap_hi g _)]
  apply (radial_mono (gap_hi g _)).le_iff_le.mp
  rw [bend, radius_shrink (gap_hi g _)]
  exact radial_lb (gap_hi g _) _

end

variable {s : ℋ ℝ} {h : ℋ Horizon} (w : Warp s h) (t : ℋ ℝ)
include w

theorem Warp.back : Cross false h (whole t) (whole t) where
  time := Ev.all rfl
  map := w.graph.mono (fun g => maps_cell g t)
  ina := Ev.all fun [Cur] {_} m => m
  inb := Ev.all fun [Cur] {_} m => m

variable [Desk] (hs : Width s)

theorem Warp.forward : Cross true h (plate t) (hs.leaf t) where
  time := Ev.all rfl
  map := w.graph.mono (fun g => maps_plate g t)
  ina := Ev.all fun [Cur] {_} m => cell_of_small ((show _ ≤ (0.2 : ℝ) from m).trans (by norm_num))
  inb := w.graph.mono fun g y m => cell_of_small (by
    simpa only [rad_cons] using graph_small g (x := X.cons t y) m)

theorem Warp.lift_cost {u : ℋ (Field E)} {p : Purse} {n : ℕ}
    (hv : Ev (COn ⊤ u (work s))) (z : (hs.leaf t).Z p n u) :
    (whole t).Z p n (lift h u).val := by
  have a := (w.forward t hs).mixed w z
  have b := spread_cost (whole t) ((w.graph.and hv).mono (fun d => over d.1 d.2)) a
  have c := (w.back t).mixed w b
  exact smooth_cost t ((w.graph.and hv).mono (fun d => preLift_cd d.1 d.2)) c

include hs

theorem Warp.wing : Wing s (lift h (E := E)) where
  spec := w.graph.mono (fun g => lift_spec g)
  cost n t {u} hv := by
    have z : (hs.leaf t).Z (bid (zNorm n t (row s t) u)) n u :=
      Leaf.Mixed.of_cost (hv.mono (fun r _ m => (r _ m).lower le_top)) Purse.bid_self
    exact (w.lift_cost t hs hv z).cost

omit w in
theorem wing_exists : ∃ L : ℋ (Field E → St E), Wing s L := by
  obtain ⟨_, _, p⟩ := hs.props
  obtain ⟨h, e⟩ := Ev.exists_iff.mp (p.mono (fun g => g.graph))
  exact ⟨_, Warp.wing ⟨Desk.rims, hs.level, e⟩ hs⟩

end FoldWing

-- end internal

/-- Availability of budgeted, slice-respecting extensions for Outer. -/
public theorem wings : Usually Wings := /-impl-/ by
  apply Desk.usually.mono
  intro _ _
  exact ⟨fun _ _ _ _ _ => FoldWing.wing_exists⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

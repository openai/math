module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPrimerBasic

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBaseBlend

/-!
# Comparing generators and their fluence

For ADS aprobe and aexit. Our formulation of the compact frame
ODEs for comparing generators in the compact core (through the tip!).
This is the basic engine both for probe signature and rough-to-smooth
stability. Some estimates are more generous than needed, some rather
sensitive to rates.

## Comparisons

Besides the cheap and paid jet estimates, it is important to have
estimates with no losses. This file provides pointwise pair comparisons,
with a simple calculus, all at the base scale (no loss budgets).

* `Gap a x y`: difference costs `a`.
* `Pair a x y`: also both bounded. Preserved by smooth maps.
* `Wide a x y`: boundedness required of y, not of x. For example in
  comparing a rough and a smooth orbit, a rough connection coefficient
  might be close in RMS but unbounded in sup. In this case, working
  at each time with a scale `a` from the RMS comparator, we can still
  linearly combine `Wide` comparisons, even with coefficients that differ
  between orbits (`Pair` coefficients).

## Orbit

* `orbit`: the calibration ray, augmented with angular derivatives E
  and optionally a trace variable N.
* `drive`: drift (orbit derivative) and press (news derivative).
  `easy_drive` gives full differentiated bounds through the tip,
  on smooth orbits. `Compare.drift` works even on rough orbits
  (unbounded connection allowed; but properly conditioned:
  `Ready` coframe, `Fit` state).
* `Calm.residual`, `Fine.half_residual`: propagation along
  actual compact calibrations, by drive up to O(1/R).
  `Calm.screen`: similarly read off angular derivatives of position,
  even on rough arcs.
* `Rim.matched`, `Rim.resemble`: starting agreements for orbit
  comparisons.

## Stability (`FluorAPI`)

Compare a rough and a smooth compactification. See `Rough.Scene.close`,
`makeFluor`. This argument uses the same geometric mechanism but
reorganizes the estimates compared with ADS aprobe/aexit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open _root_.Filter _root_.Set Cartan Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

@[expose] public section Orbit

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

/-- Bounded. -/
def Bdd (x : Hy E) : Prop := ‖x‖ ≲ 1

/-- Difference comparison, optionally with boundedness. -/
structure Compare (left right : Prop) (a : Hy ℝ) (x y : Hy E) : Prop where
  cost : ‖x - y‖ ≲ a
  check_left : left → Bdd x
  check_right : right → Bdd y

abbrev Gap : Hy ℝ → Hy E → Hy E → Prop := Compare False False
abbrev Wide : Hy ℝ → Hy E → Hy E → Prop := Compare False True
abbrev Pair : Hy ℝ → Hy E → Hy E → Prop := Compare True True

variable {a b : Hy ℝ} {x y z : Hy E} {u v : Hy F}
variable {ι : Type} [Fintype ι]

lemma via (h : ‖x‖ ≲ a) (k : ‖y‖ ≲ a) : ‖x + y‖ ≲ a := by vgrow [h, k]

lemma via_sub (h : ‖x‖ ≲ a) (k : ‖y‖ ≲ a) : ‖x - y‖ ≲ a := by vgrow [h, k]

lemma fst_via {p : Hy (E × F)} (h : ‖p‖ ≲ a) : ‖p.1‖ ≲ a := by vgrow [h]

lemma snd_via {p : Hy (E × F)} (h : ‖p‖ ≲ a) : ‖p.2‖ ≲ a := by vgrow [h]

lemma via_prod (h : ‖x‖ ≲ a) (k : ‖u‖ ≲ a) : ‖(x, u)‖ ≲ a := by vgrow [h, k]

lemma eval_via {p : Hy (ι → E)} (h : ‖p‖ ≲ a) (i) : ‖p i‖ ≲ a :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..))) h

lemma via_pi {p : Hy (ι → E)} (h : ∀ i, ‖p i‖ ≲ a) : ‖p‖ ≲ a := by
  have k : (∑ i, ‖p i‖) ≲ a := .sum (fun i _ => h i)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) k
  intro j
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i => ?_
  exact Finset.single_le_sum (f := fun i => ‖p i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

namespace Bdd

lemma cost (h : Bdd x) : ‖x‖ ≲ 1 := h
lemma fixed (c : E) : Bdd c := Bound.const _
lemma of_near {c : E} (h : Near (𝓝 c) x) : Bdd x := near_cost h
lemma near [ProperSpace E] (h : Bdd x) : ∃ c, Near (𝓝 c) x := has_near h
lemma add (h : Bdd x) (k : Bdd y) : Bdd (x + y) := via h k
lemma sub (h : Bdd x) (k : Bdd y) : Bdd (x - y) := via_sub h k
lemma neg (h : Bdd x) : Bdd (-x) := by simpa only [Bdd, norm_neg] using h
lemma prod (h : Bdd x) (k : Bdd u) : Bdd (x, u) := via_prod h k
lemma fst {p : Hy (E × F)} (h : Bdd p) : Bdd p.1 := fst_via h
lemma snd {p : Hy (E × F)} (h : Bdd p) : Bdd p.2 := snd_via h
lemma pi {p : Hy (ι → E)} (h : ∀ i, Bdd (p i)) : Bdd p := via_pi h
lemma eval {p : Hy (ι → E)} (h : Bdd p) (i) : Bdd (p i) := eval_via h i
lemma real (h : a ≲ 1) : Bdd a := by unfold Bdd; ugrow [h]
lemma val (h : Bdd a) : a ≲ 1 := by ugrow [h.cost]

end Bdd

lemma gap_of (h : ‖x - y‖ ≲ a) : Gap a x y := ⟨h, False.elim, False.elim⟩

variable {L R S : Prop}

namespace Compare

lemma left (h : Compare True R a x y) : Bdd x := h.check_left trivial
lemma right (h : Compare L True a x y) : Bdd y := h.check_right trivial

lemma mono (h : Compare L R a x y) (k : a ≲ b) : Compare L R b x y :=
  ⟨h.cost.trans k, h.check_left, h.check_right⟩

lemma gap (h : Compare L R a x y) : Gap a x y := gap_of h.cost
lemma wide (h : Compare L True a x y) : Wide a x y := ⟨h.cost, False.elim, h.check_right⟩
lemma with_right (h : Compare L R a x y) (k : Bdd y) : Compare L True a x y :=
  ⟨h.cost, h.check_left, fun _ => k⟩
lemma with_left (h : Compare L R a x y) (k : Bdd x) : Compare True R a x y :=
  ⟨h.cost, fun _ => k, h.check_right⟩

lemma pair (h : Compare L R a x y) (h₁ : Bdd x) (h₂ : Bdd y) : Pair a x y :=
  (h.with_right h₂).with_left h₁

lemma strong (h : Compare L True a x y) (k : a ≲ 1) : Pair a x y :=
  h.with_left (by simpa only [Bdd, sub_add_cancel] using via (h.cost.trans k) h.right.cost)

lemma symm (h : Compare L R a x y) : Compare R L a y x :=
  ⟨.trans (.of_ev_eq (.of_forall (norm_sub_rev _ _))) h.cost, h.check_right, h.check_left⟩

lemma trans {T : Prop} (h : Compare L R a x y) (k : Compare S T a y z) : Compare L T a x z :=
  ⟨by simpa only [sub_add_sub_cancel] using via h.cost k.cost, h.check_left, k.check_right⟩

lemma of_eq (h : Ev (x = y)) : Gap a x y := by
  refine gap_of (.trans (.of_ev_eq ?_) .zero)
  exact h.mono fun e => by rw [e, sub_self, norm_zero]

lemma refl : Gap a x x := of_eq (.of_forall rfl)

lemma same (h : Bdd x) : Compare L R a x x :=
  ⟨refl.cost, fun _ => h, fun _ => h⟩

lemma const (c : E) : Compare L R a c c := same (.fixed _)

lemma prod (h : Compare L R a x y) (k : Compare L R a u v) : Compare L R a (x, u) (y, v) :=
  ⟨via_prod h.cost k.cost, fun l => (h.check_left l).prod (k.check_left l),
    fun r => (h.check_right r).prod (k.check_right r)⟩

lemma fst {p q : Hy (E × F)} (h : Compare L R a p q) : Compare L R a p.1 q.1 :=
  ⟨fst_via h.cost, fun l => (h.check_left l).fst, fun r => (h.check_right r).fst⟩

lemma snd {p q : Hy (E × F)} (h : Compare L R a p q) : Compare L R a p.2 q.2 :=
  ⟨snd_via h.cost, fun l => (h.check_left l).snd, fun r => (h.check_right r).snd⟩

lemma eval {p q : Hy (ι → E)} (h : Compare L R a p q) (i) : Compare L R a (p i) (q i) :=
  ⟨eval_via h.cost i, fun l => (h.check_left l).eval i, fun r => (h.check_right r).eval i⟩

lemma pi {p q : Hy (ι → E)} (h : ∀ i, Compare L R a (p i) (q i)) : Compare L R a p q :=
  ⟨via_pi (fun i => (h i).cost), fun l => .pi (fun i => (h i).check_left l),
    fun r => .pi (fun i => (h i).check_right r)⟩

variable {κ : Type} [Fintype κ] {p q : Hy (Matrix ι κ E)}

lemma entry (h : Compare L R a p q) (i j) : Compare L R a (p i j) (q i j) :=
  (eval (p := fun i j => p i j) (q := fun i j => q i j) h i).eval j

lemma mat (h : ∀ i j, Compare L R a (p i j) (q i j)) : Compare L R a p q :=
  pi (p := fun i j => p i j) (q := fun i j => q i j) fun i => .pi (h i)

lemma neg (h : Compare L R a x y) : Compare L R a (-x) (-y) := by
  refine ⟨?_, fun l => (h.check_left l).neg, fun r => (h.check_right r).neg⟩
  simpa only [neg_sub_neg] using h.symm.cost

lemma add {x' y' : Hy E} (h : Compare L R a x y) (k : Compare L R a x' y') :
    Compare L R a (x + x') (y + y') := by
  refine ⟨?_, fun l => (h.check_left l).add (k.check_left l),
    fun r => (h.check_right r).add (k.check_right r)⟩
  simpa only [add_sub_add_comm] using via h.cost k.cost

lemma sub {x' y' : Hy E} (h : Compare L R a x y) (k : Compare L R a x' y') :
    Compare L R a (x - x') (y - y') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma zero (h : ‖x‖ ≲ a) : Wide a x 0 :=
  (gap_of (by simpa only [sub_zero] using h)).with_right (.fixed _)

lemma size (h : Compare L R a x 0) : ‖x‖ ≲ a := by
  simpa only [sub_zero] using h.cost

lemma real {s t : Hy ℝ} (h : s - t ≲ a) : Gap a s t := gap_of (by ugrow [h])
lemma val {s t : Hy ℝ} (h : Compare L R a s t) : s - t ≲ a := by ugrow [h.cost]

end Compare

lemma Bdd.congr (h : Bdd x) (k : Ev (x = y)) : Bdd y :=
  (Compare.of_eq (a := 1) k).symm.with_right h |>.strong .rfl |>.left

lemma Compare.eq_left (h : Compare L R a x y) (k : Ev (z = x)) : Compare L R a z y :=
  ⟨((Compare.of_eq k).trans h).cost,
    fun l => (h.check_left l).congr (k.mono Eq.symm), h.check_right⟩

lemma Compare.eq_right (h : Compare L R a x y) (k : Ev (z = y)) : Compare L R a x z :=
  (h.symm.eq_left k).symm

lemma Compare.by_err (h : Compare L R a x y) {u v : Hy E}
    (k : Ev (u - v = x - y)) : Gap a u v :=
  gap_of (.trans (.of_ev_eq (k.mono (congrArg norm))) h.cost)

lemma Compare.fsum {p q : Hy (ι → E)} (h : ∀ i, Compare L R a (p i) (q i)) :
    Compare L R a (∑ i, p i) (∑ i, q i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-! ### Linear and bilinear -/

lemma clm_cost (A : Hy (E →L[ℝ] F)) (x : Hy E) : ‖A x‖ ≲ ‖A‖ * ‖x‖ :=
  .of_le (.of_forall (norm_nonneg _)) (.of_forall (A.le_opNorm x))

lemma Bdd.clm (h : Bdd x) {A : Hy (E →L[ℝ] F)} (k : Bdd A) : Bdd (A x) := by
  unfold Bdd; ugrow [clm_cost A x, h.cost, k.cost]

lemma Compare.clm (h : Compare L R a x y) {A : Hy (E →L[ℝ] F)} (k : Bdd A) :
    Compare L R a (A x) (A y) := by
  refine ⟨?_, fun l => (h.check_left l).clm k, fun r => (h.check_right r).clm k⟩
  simp only [← map_sub]
  ugrow [clm_cost A (x - y), k.cost, h.cost]

lemma Compare.lin [FiniteDimensional ℝ E] (h : Compare L R a x y) {f : E → F}
    (k : IsLinearMap ℝ f) : Compare L R a (f x) (f y) :=
  h.clm (.fixed (k.mk' f).toContinuousLinearMap)

lemma Compare.eval_clm {A B : Hy (E →L[ℝ] F)} (h : Compare L True a A B)
    (k : Compare True R a x y) : Compare L R a (A x) (B y) :=
  .trans (h.clm (k.left.clm (.fixed (ContinuousLinearMap.apply ℝ F))))
    (k.clm h.right)

def bundle [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (w : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp w).toContinuousLinearMap

lemma Compare.bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Compare L True a x y) (k : Compare True R a u v)
    {f : E → F → G} (b : IsBilinearMap ℝ f) :
    Compare L R a (f x u) (f y v) :=
  (h.clm (.fixed (bundle b.toLinearMap))).eval_clm k

lemma Compare.smul {s t : Hy ℝ} (h : Compare L True a s t)
    (k : Compare True R a x y) : Compare L R a (s • x) (t • y) :=
  (h.clm (.fixed (ContinuousLinearMap.lsmul ℝ ℝ (E := E)))).eval_clm k

lemma Compare.mul {s t p q : Hy ℝ} (h : Compare L True a s t)
    (k : Compare True R a p q) : Compare L R a (s * p) (t * q) :=
  h.smul k

/-! ### Smooth maps -/

lemma change {f : Hy (E → F)} (D : Hy (E →L[ℝ] F))
    (h : ∀ z : Hy E, Gap ‖x - y‖ z y →
      Ev (DifferentiableAt ℝ f z) ∧ Gap b (fderiv ℝ f z) D) :
    Gap (b * ‖x - y‖) (f x - f y) (D (x - y)) := by
  have via {z : Hy E} (hz : Ev (z ∈ segment ℝ y x)) : Gap ‖x - y‖ z y :=
    gap_of (.of_le (.of_forall (norm_nonneg _)) (hz.mono norm_sub_le_of_mem_segment))
  obtain ⟨C, _, k⟩ := uniformizeBound (· ∈ segment ℝ y x) (fun z => ‖fderiv ℝ f z - D‖)
    (fun _ => b) fun z hz => (h z (via hz)).2.cost
  have dif : Ev (∀ z ∈ segment ℝ y x, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z (via hz)).1
  have cost : Ev (‖f x - f y - D (x - y)‖ ≤ C * |b| * ‖x - y‖) :=
    filter_all _ => (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le' ¡dif
      (fun z hz => (le_abs_self _).trans ((¡k) z hz)) (left_mem_segment ..) (right_mem_segment ..)
  exact gap_of (by ugrow [cost])

/-- Smooth bounds to all finite orders on the monad. -/
def Easy (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ y : Hy E, ‖y - x‖ ≺ 1 → AllJetAt .base 1 f y

variable {f : Hy (E → F)}

omit [NormedSpace ℝ E] in
lemma sub_refl_tiny (x : Hy E) : ‖x - x‖ ≺ 1 := by
  simp only [sub_self, norm_zero]
  ugrow []

namespace Easy

lemma jet (h : Easy f x) : AllJetAt .base 1 f x := h _ (sub_refl_tiny x)

lemma shift (h : Easy f x) (k : ‖y - x‖ ≺ 1) : Easy f y :=
  fun z hz => h z (by
    have : ‖(z - y) + (y - x)‖ ≺ 1 := by vgrow [hz, k]
    simpa only [sub_add_sub_cancel] using this)

lemma val (h : Easy f x) : Bdd (f x) := Budget.bound_base.mp h.jet.val

lemma diff (h : Easy f x) : Ev (DifferentiableAt ℝ f x) :=
  (h.jet 1).cd.mono fun c => c.differentiableAt (by simp)

lemma fd (h : Easy f x) : Easy (fderiv ℝ f) x :=
  fun y hy => (h y hy).fderiv

lemma fixed {g : E → F} {x₀ : E} (hx : Near (𝓝 x₀) x) (h : ContDiffAt ℝ ∞ g x₀) :
    Easy g x :=
  fun _ k => .of_near h (near_shift hx k)

lemma lip (k : Easy f y) (tiny : ‖x - y‖ ≺ 1) : Gap ‖x - y‖ (f x) (f y) := by
  have t := change (b := 1) (f := f) (x := x) (y := y) 0 fun _ h => by
    have j := k.shift (h.cost.trans_strict tiny)
    exact ⟨j.diff, (Compare.zero j.fd.val.cost).gap⟩
  apply gap_of
  simpa only [zero_apply, sub_zero, one_mul] using t.cost

end Easy

lemma Compare.map (h : Compare L R a x y) (u : Easy f x) (v : Easy f y) :
    Pair a (f x) (f y) := by
  suffices g : Gap ‖x - y‖ (f x) (f y) from (g.mono h.cost).pair u.val v.val
  by_cases tiny : ‖x - y‖ ≺ 1
  · exact v.lip tiny
  · exact gap_of ((u.val.sub v.val).cost.trans (by ugrow [tiny]))

lemma Bdd.easy [ProperSpace E] (h : Bdd x) {g : E → F} (s : ContDiff ℝ ∞ g) : Easy g x := by
  obtain ⟨_, hx⟩ := h.near
  exact .fixed hx s.contDiffAt

lemma Compare.smooth [ProperSpace E] (h : Pair a x y) {g : E → F} (s : ContDiff ℝ ∞ g) :
    Pair a (g x) (g y) :=
  h.map (h.left.easy s) (h.right.easy s)

lemma Easy.linearize (h : Easy f z) (xy : Gap a x y) (yz : Gap a y z) (tiny : a ≺ 1) :
    Gap (a ^ 2) (f x - f y) (fderiv ℝ f z (x - y)) := by
  refine (change (b := a) _ ?_).mono (by ugrow [xy.cost])
  intro w hw
  have wz := (hw.mono xy.cost).trans yz
  have hw' := h.shift (wz.cost.trans_strict tiny)
  exact ⟨hw'.diff, (wz.map hw'.fd h.fd).gap⟩

/-! ### Gronwall with stopping -/

lemma dist_via_mem {a b x : ℝ} (h : x ∈ uIcc a b) : dist a x + dist x b = dist a b := by
  simp only [Real.dist_eq]
  rcases mem_uIcc.mp h with ⟨l, r⟩|⟨l, r⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr l), abs_of_nonpos (sub_nonpos.mpr r),
      abs_of_nonpos (sub_nonpos.mpr (l.trans r))]
    rarith
  · rw [abs_of_nonneg (sub_nonneg.mpr r), abs_of_nonneg (sub_nonneg.mpr l),
      abs_of_nonneg (sub_nonneg.mpr (l.trans r))]
    rarith

lemma stop {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b))
    (ha : f a ≤ 1) (hb : 1 ≤ f b) :
    ∃ t ∈ uIcc a b, f t = 1 ∧ ∀ x ∈ uIcc a t, f x ≤ 1 := by
  have k : IsCompact (uIcc a b ∩ f ⁻¹' {1}) :=
    isCompact_uIcc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_singleton)
      inter_subset_left
  obtain ⟨t, ⟨ht, one⟩, min⟩ := k.exists_isMinOn
    (intermediate_value_uIcc hf (mem_uIcc_of_le ha hb))
    (f := dist a) (by fun_prop)
  refine ⟨t, ht, one, fun x hx => ?_⟩
  by_contra! lt
  have sub := uIcc_subset_uIcc left_mem_uIcc
    ((uIcc_subset_uIcc left_mem_uIcc ht) hx)
  obtain ⟨y, hy, h⟩ := intermediate_value_uIcc (hf.mono sub) (mem_uIcc_of_le ha lt.le)
  have d : dist a t ≤ dist a y := min ⟨sub hy, h⟩
  have e : y = x := dist_le_zero.mp (by
    rarith [d, dist_via_mem hy, dist_via_mem hx, @dist_nonneg ℝ _ x t])
  exact lt.ne' (e ▸ h)

/-- Gronwall, permitting a bootstrap when the errors are small. -/
lemma Trail.watch [CompleteSpace E] {w : Hy (ℝ → E)} {δ : Hy ℝ} {e : Hy (ℝ → ℝ)}
    (tw : Trail a b w) (he : Weight a b e) (hlen : b - a ≲ 1)
    (ha : ‖w a‖ ≲ δ) (herr : (∫ t in a..b, e t) ≲ δ) (tiny : δ ≺ 1)
    (h : ∀ t : Hy ℝ, In a b t → Bdd (w t) → ‖deriv w t‖ ≲ ‖w t‖ + e t) :
    ∀ t : Hy ℝ, In a b t → ‖w t‖ ≲ δ := by
  refine tw.gronwall he hlen ha herr (fun t ht => h t ht ?_)
  by_contra bad
  have start : Ev (‖w a‖ ≤ 1) := by ugrow [ha, tiny]
  have fail : Ev (1 ≤ ‖w t‖) := by unfold Bdd at bad; ugrow [bad]
  obtain ⟨s, st⟩ := ev_exists.mp
    (show Ev (∃ s ∈ uIcc a t, ‖w s‖ = 1 ∧ ∀ x ∈ uIcc a s, ‖w x‖ ≤ 1) from
      filter_all _ => stop ¡(tw.cut .start ht).through.norm.on ¡start ¡fail)
  have hs : In a b s := In.trans st.left .start ht
  have cost : ‖w s‖ ≲ δ := by
    refine (tw.cut .start hs).gronwall (he.cut .start hs) ((hs.bound .start).trans hlen)
      ha ((he.narrow .start hs).trans herr) (fun t ht => h t (ht.trans .start hs) ?_) s .stop
    exact Bound.of_le (.of_forall (norm_nonneg _)) (filter_all _ => (¡st).2.2 _ ¡ht)
  show False
  ugrow [tiny, cost, st.right.left]

/-- Gronwall, with a forcing term small only after integration.
Correct the trajectory by the forcing primitive. -/
lemma Trail.beaten [CompleteSpace E] [CompleteSpace F]
    {w : Hy (ℝ → E)} {d : Hy (ℝ → F)} {A : Hy (ℝ → F →L[ℝ] E)} {δ : Hy ℝ}
    (tw : Trail a b w) (td : Trail a b d) (tA : Trail a b A) (hlen : b - a ≲ 1)
    (ha : ‖w a‖ ≲ δ)
    (prim_small : ∀ t : Hy ℝ, In a b t → ‖∫ u in a..t, d u‖ ≲ δ)
    (slow : ∀ t : Hy ℝ, In a b t → Bdd (A t) ∧ Bdd (deriv A t))
    (h : ∀ t : Hy ℝ, In a b t → Gap (‖w t‖ + |δ|) (deriv w t) (A t (d t))) :
    ∀ t : Hy ℝ, In a b t → ‖w t‖ ≲ δ := by
  let p : Hy (ℝ → F) := fun t => ∫ u in a..t, d u
  have small {t : Hy ℝ} (ht : In a b t) {B : Hy (F →L[ℝ] E)} (hB : Bdd B) :
      ‖B (p t)‖ ≲ δ := by
    have s : ‖p t‖ ≲ δ := prim_small t ht
    ugrow [clm_cost B (p t), s, hB.cost]
  let c : Hy (ℝ → E) := fun t => A t (p t)
  have tp : Trail a b p := td.prim.1
  have tc : Trail a b c :=
    fun t ht => filter_all _ => (¡(tA t ht)).clm_apply ¡(tp t ht)
  have cs {t : Hy ℝ} (ht : In a b t) : ‖c t‖ ≲ δ := small ht (slow t ht).1
  suffices ∀ t : Hy ℝ, In a b t → ‖w t - c t‖ ≲ δ by
    intro t ht; simpa only [sub_add_cancel] using via (this t ht) (cs ht)
  refine (tw.sub tc).gronwall_const hlen (via_sub ha (cs .start)) fun t ht => ?_
  have e : Ev (deriv (fun s => w s - c s) t =
      deriv w t - A t (d t) - deriv A t (p t)) :=
    filter_all _ => by
      have dp := (¡(tp.diff ht)).hasDerivAt
      have e : deriv p t = d t := ¡(td.prim.2 t ht)
      rw [e] at dp
      have dc : deriv c t = deriv A t (p t) + A t (d t) :=
        ((¡(tA.diff ht)).hasDerivAt.clm_apply dp).deriv
      rw [¡(tw.sub_der tc ht), dc, add_comm, sub_add_eq_sub_sub]
  refine (norm_eq e).1.trans (via_sub ((h t ht).cost.trans ?_)
    ((small ht (slow t ht).2).trans (by ugrow [])))
  vgrow! [cs ht]

end

/-! ### The calibration orbit and its ODE -/

open Signal

/-- Orbits for comparison: ((p, λ, V), E, N). Here N runs or is
a zero filler according to the application. -/
abbrev Y := State × (Fin 3 → V 6) × V 6

abbrev Y.p (y : Y) := y.1.1
abbrev Y.lam (y : Y) := y.1.2.1
abbrev Y.vel (y : Y) := y.1.2.2
abbrev Y.E (y : Y) := y.2.1
abbrev Y.N (y : Y) := y.2.2

/-- Read a tangent vector from a tractor. -/
def readV (A : Fiber) (r : ℝ) (w : V 6) :=
  r⁻¹ • ((coframe A)⁻¹ *ᵥ middle w)

def speed (A : Fiber) (y : Y) := readV A y.lam y.vel
def push (A : Fiber) (y : Y) := along A (speed A y)
def screenV (s : ℝ) (A : Fiber) (y : Y) (i : Fin 3) :=
  s • readV A y.lam (y.E i)

/-- Orbit derivative. -/
def drift (A : Fiber) (y : Y) : Y :=
  (velocity A y.lam y.vel, (fun i => -(push A y *ᵥ y.E i)), -(push A y *ᵥ y.N))

/-- The velocity tractor is exactly the ray derivative under drift. -/
def Solder (A : Fiber) (y : Y) : Prop :=
  (drift A y).lam • X + y.lam • (push A y *ᵥ X) = y.vel

/-- Curvature evaluation. -/
def two (K : Curvy) (v w : V 4) :=
  ∑ i, ∑ j, (v i * w j) • K i j

def tap (s r : ℝ) (K : Curvy) (v : V 4) (w : Fin 3 → V 4) (E : Fin 3 → V 6) : News :=
  Matrix.of fun i j => s / r * (two K v (w i) *ᵥ E j) 1

/-- Half-news derivative. -/
def press (s : ℝ) (A : Fiber) (K : Curvy) (y : Y) : News :=
  tap s y.lam K (speed A y) (screenV s A y) y.E

abbrev Sound := Fiber × Curvy
abbrev Input := ℝ × Sound × Y

def drive (p : Input) : Y × News :=
  (drift p.2.1.1 p.2.2, press p.1 p.2.1.1 p.2.1.2 p.2.2)

lemma press_sub (s : ℝ) (A : Fiber) (K J : Curvy) (y : Y) :
    press s A (K - J) y = press s A K y - press s A J y := by
  ext i j
  simp only [press, tap, Matrix.of_apply, Matrix.sub_apply, two, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib, Matrix.sub_mulVec, mul_sub]

lemma cd_drive (p : Input) (hd : (coframe p.2.1.1).det ≠ 0) (hl : p.2.2.lam ≠ 0) :
    ContDiffAt ℝ ∞ drive p := by
  have id : ContDiffAt ℝ ∞ (fun x => x) p := contDiffAt_id
  have hs := id.fst
  have ha := id.snd.fst.fst
  have hk := id.snd.fst.snd
  have hy := id.snd.snd
  have hr := hy.fst.snd.fst
  have he := contDiffAt_pi.mp hy.snd.fst
  have hv := cd_velocity ha hr hy.fst.snd.snd hd hl
  have hp := cd_evalOne ha hv.fst
  refine (hv.prodMk ((contDiffAt_pi.mpr (fun i => (hp.matrix_mulVec (he i)).neg)).prodMk
    (hp.matrix_mulVec hy.snd.snd).neg)).prodMk ?_
  refine contDiffAt_matrix.mpr fun i j => ?_
  have hw := hs.fun_smul (cd_velocity ha hr (he i) hd hl).fst
  refine (hs.div hr hl).mul (contDiffAt_pi.mp (ContDiffAt.matrix_mulVec ?_ (he j)) 1)
  refine ContDiffAt.sum fun u _ => ContDiffAt.sum fun v _ =>
    ((contDiffAt_pi.mp hv.fst u).mul (contDiffAt_pi.mp hw v)).smul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hk u) v)

variable {A B : Hy Fiber} {y y' : Hy Y} {r r' s s' a : Hy ℝ}
  {K K' : Hy Curvy}

/-- The coframe is bounded and invertible. No assumption on the rest
of the connection. -/
structure Ready (A : Hy Fiber) : Prop where
  bdd : Bdd (coframe A)
  det : 1 ≲ (coframe A).det

structure Fit (y : Hy Y) : Prop where
  bdd : Bdd y
  lam : y.lam ≐ 1

lemma Ready.nonzero (h : Ready A) : Ev ((coframe A).det ≠ 0) := by ugrow [h.det]
lemma Fit.nonzero (h : Fit y) : Ev (y.lam ≠ 0) := by ugrow [h.lam]

lemma near_nz_real {r₀ : ℝ} (h : Near (𝓝 r₀) r) : r₀ ≠ 0 ↔ 1 ≲ r := by
  rw [near_nz h]; constructor <;> intro k <;> ugrow [k]

lemma easy_inv (h : r ≐ 1) : Easy (·⁻¹) r := by
  obtain ⟨_, n⟩ := (Bdd.real h.1).near
  exact .fixed n (contDiffAt_id.inv ((near_nz_real n).mpr h.2))

lemma det_near {p : Hy (Mat 4 4)} {p₀ : Mat 4 4} (h : Near (𝓝 p₀) p) :
    p₀.det ≠ 0 ↔ 1 ≲ p.det :=
  near_nz_real (h.map_nhds (contDiffAt_id.matrix_det (k := ∞)).continuousAt)

lemma near_coframe {A₀ : Fiber} (h : Near (𝓝 A₀) A) :
    Near (𝓝 (coframe A₀)) (coframe A) :=
  h.map_nhds (cd_coframe contDiffAt_id (k := ∞)).continuousAt

lemma Ready.easy (h : Ready A) : Easy (·⁻¹) (coframe A) := by
  obtain ⟨_, n⟩ := h.bdd.near
  exact .fixed n (contDiffAt_id.matrix_inv ((det_near n).mpr h.det))

lemma easy_drive (hs : Bdd s) (ha : Bdd A) (hk : Bdd K) (ready : Ready A)
    (fit : Fit y) : Easy drive (s, (A, K), y) := by
  obtain ⟨p, n⟩ := (hs.prod ((ha.prod hk).prod fit.bdd)).near
  exact .fixed n (cd_drive p ((det_near (near_coframe n.snd.fst.fst)).mpr ready.det)
    ((near_nz_real n.snd.snd.fst.snd.fst).mpr fit.lam.2))

variable {v v' : Hy (V 6)}
namespace Compare

variable {L R : Prop}

lemma bi_mv {m n : ℕ} : IsBilinearMap ℝ (fun (p : Mat m n) u => p *ᵥ u) :=
  ⟨Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, fun _ _ _ => Matrix.mulVec_smul ..⟩

lemma mv {m n : ℕ} {p q : Hy (Mat m n)} {u w : Hy (V n)}
    (h : Compare L True a p q) (k : Compare True R a u w) :
    Compare L R a (p *ᵥ u) (q *ᵥ w) :=
  h.bi k bi_mv

lemma mid (h : Compare L R a v v') : Compare L R a (middle v) (middle v') :=
  h.lin ⟨middle_add, middle_smul⟩

lemma tractor {w w' : Hy (V 6)} (h : Compare L True a v v') (k : Compare True R a w w') :
    Compare L R a (Cartan.pair v w) (Cartan.pair v' w') :=
  h.bi k ⟨pair_add_left, pair_smul_left, pair_add_right, fun _ _ _ => pair_smul_right ..⟩

lemma along {w w' : Hy (V 4)} (h : Compare L True a A B) (k : Pair a w w') :
    Compare L True a (Exit.along A w) (Exit.along B w') :=
  fsum (fun i => ((k.eval i).symm.smul (h.eval i).symm).symm)

lemma coframe (h : Compare L R a A B) :
    Compare L R a (coframe A) (coframe B) :=
  h.lin ⟨by intros; ext; simp [Cartan.coframe, e, Matrix.add_mulVec, middle_add],
    by intros; ext; simp [Cartan.coframe, e, Matrix.smul_mulVec, middle_smul]⟩

lemma inv (h : Compare L R a r r') (h₁ : r ≐ 1) (h₂ : r' ≐ 1) :
    Pair a r⁻¹ r'⁻¹ :=
  h.map (easy_inv h₁) (easy_inv h₂)

lemma readV (h : Compare L R a A B) (k : Pair a r r') (m : Pair a v v')
    (a₁ : Ready A) (a₂ : Ready B) (l₁ : r ≐ 1) (l₂ : r' ≐ 1) :
    Pair a (readV A r v) (readV B r' v') :=
  (k.inv l₁ l₂).smul ((h.coframe.map a₁.easy a₂.easy).mv m.mid)

lemma mv_left {m n : ℕ} {p : Hy (Mat m n)} {u w : Hy (V n)}
    (h : Compare L R a u w) (k : Bdd p) :
    Compare L R a (p *ᵥ u) (p *ᵥ w) :=
  h.clm (k.clm (.fixed (bundle bi_mv.toLinearMap)))

lemma scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : Hy E}
    (h : Compare L R a u w) (k : Bdd r) : Compare L R a (r • u) (r • w) :=
  h.clm (k.clm (.fixed (ContinuousLinearMap.lsmul ℝ ℝ)))

lemma read_fixed (h : Compare L R a v v') (ha : Ready A) (hr : r ≐ 1) :
    Compare L R a (Ref.readV A r v) (Ref.readV A r v') :=
  (h.mid.mv_left ha.easy.val).scale (easy_inv hr).val

variable (h : Compare L True a A B) (k : Pair a y y')
  (a₁ : Ready A) (a₂ : Ready B) (f₁ : Fit y) (f₂ : Fit y')
include h k a₁ a₂ f₁ f₂

lemma speed : Pair a (speed A y) (speed B y') :=
  h.readV k.fst.snd.fst k.fst.snd.snd a₁ a₂ f₁.lam f₂.lam

lemma screenV (hs : Pair a s s') (i) : Pair a (screenV s A y i) (screenV s' B y' i) :=
  hs.smul (h.readV k.fst.snd.fst (k.snd.fst.eval i) a₁ a₂ f₁.lam f₂.lam)

-- For rough-vs-smooth comparisons.

omit h in
lemma drift (h : Wide a A B) : Wide a (drift A y) (drift B y') :=
  have v := h.speed k a₁ a₂ f₁ f₂
  have d := h.along v
  have l := k.fst.snd.fst
  have w := k.fst.snd.snd
  have m := (l.symm.mul ((d.mv (.const X)).eval 1).symm).symm
  (v.wide.prod (((w.eval 1).wide.sub m).prod (d.mv w).neg)).prod
    ((pi (fun i => (d.mv (k.snd.fst.eval i)).neg)).prod (d.mv k.snd.snd).neg)

end Compare

namespace Compare

lemma two {u u' w w' : Hy (V 4)}
    (h : Pair a K K') (i : Pair a u u') (j : Pair a w w') :
    Pair a (two K u w) (two K' u' w') :=
  .fsum fun n => .fsum fun m => ((i.eval n).mul (j.eval m)).smul ((h.eval n).eval m)

lemma tap {u u' : Hy (V 4)} {w w' : Hy (Fin 3 → V 4)} {E E' : Hy (Fin 3 → V 6)}
    (h : Pair a s s') (i : Pair a r r') (k : Pair a K K')
    (hu : Pair a u u') (hw : Pair a w w') (he : Pair a E E')
    (hr : r ≐ 1) (hr' : r' ≐ 1) :
    Pair a (tap s r K u w E) (tap s' r' K' u' w' E') := by
  simp only [Ref.tap, div_eq_mul_inv]
  exact .mat fun l j =>
    (h.mul (i.inv hr hr')).mul (((k.two hu (hw.eval l)).mv (he.eval j)).eval 1)

end Compare

lemma readV_smul (A : Fiber) (r s : ℝ) (v : V 6) :
    readV A r (s • v) = s • readV A r v := by
  rw [readV, readV, middle_smul, Matrix.mulVec_smul, smul_comm]

/-- Invert the ray derivative. -/
lemma readV_ξ {e : Lace} (f : Rig) {c : V 4}
    (h : DifferentiableAt ℝ e.lam c)
    (hd : (coframe (f.A (e.pos c))).det ≠ 0) (hl : e.lam c ≠ 0) (i) :
    readV (f.A (e.pos c)) (e.lam c) (D (e.A f) e.ξ c i) = pd i e.pos c := by
  rw [Lace.A, D_ξ _ h, readV, middle_add, middle_smul, middle_smul, middle_X, smul_zero, zero_add,
    ← coframe_mulVec, Matrix.mulVec_smul, inv_mulVec_mulVec₀ hd, inv_smul_smul₀ hl]

/-! ### Access from the calibration -/

def pose (n : Bool) (l : Lace) (f : Rig) (c : V 4) : Y :=
  (l.state c, l.E f c, if n then l.N f c else 0)

/-- The orbit. The boolean controls whether we run N. -/
def orbit (n : Bool) (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  pose n (line M f) f (tx s x)

abbrev conn (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  f.A (point M f x s)

abbrev sound (M : Model) (f : Rig) (x : V 3) (s : ℝ) :=
  hear f (point M f x s)

variable {M : Model} {ρ : ℝ} {z : Depth} {f : Hy Rig} {x : Hy (V 3)} {p : Hy (V 4)}

lemma pose_jet {budget : Budget} {l : Hy Lace} {c : Hy (V 4)}
    (h : SmoothJetAt budget 1 l.state c)
    (k : SmoothJetAt budget 1 (l.frame f) c) (n) :
    SmoothJetAt budget 1 (pose n l f) c := by
  refine h.prodMk (k.snd.fst.prodMk ?_)
  cases n
  · exact .const (budget.of_bound (.const _))
  · exact k.snd.snd.fst

/-- Drift translation in the first two slots, and soldering. -/
lemma solder_ξ {l : Lace} (f : Rig) {c : V 4}
    (h : DifferentiableAt ℝ l.lam c) (d : D (l.A f) l.ξ c 0 = l.vel c)
    (hd : (coframe (f.A (l.pos c))).det ≠ 0) (hl : l.lam c ≠ 0) (n) :
    let y := pose n l f c
    let A := f.A (l.pos c)
    pd 0 l.pos c = speed A y ∧ pd 0 l.lam c = (drift A y).lam ∧ Solder A y := by
  intro y A
  have p : pd 0 l.pos c = speed A y := by
    rw [← readV_ξ f h hd hl, d]
    rfl
  rw [Lace.A, D_ξ _ h, p, evalOne_e] at d
  change pd 0 l.lam c • X + y.lam • (push A y *ᵥ X) = y.vel at d
  have r : pd 0 l.lam c = (drift A y).lam := by
    change _ = y.vel 1 - y.lam * (push A y *ᵥ X) 1
    rw [← d, Pi.add_apply, Pi.smul_apply, X_one, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_one, add_sub_cancel_right]
  rw [r] at d
  exact ⟨p, r, d⟩

lemma pay {ε : Hy ℝ} (h : ε ≺[z.large] 1) : ε ≲ z.R⁻¹ := by
  ugrow [h, deep_paid z]

lemma via_match {E : Type} [NormedAddCommGroup E] {u w : Hy E} {ε : Hy ℝ}
    (h : ε ≲ a) (k : Ev (Match ε u w)) : Gap a u w :=
  gap_of ((Bound.of_le (.of_forall (norm_nonneg _)) k).trans h)

/- Projection helpers taking the laws into prices. -/

namespace Calm
variable (field : Calm M ρ z f)
include field

lemma via_law {G : Type} [NormedAddCommGroup G] {u w : Hy G}
    (hx : Angle x) (hs : In 0 1 s)
    (k : Ev (∀ ε, (line M f).Laws f (tx s x) ε → Match ε u w)) :
    Gap z.R⁻¹ u w := by
  obtain ⟨_, e, l⟩ := field.laws hx hs
  exact via_match (pay e) (filter_all _ => (¡k) _ ¡l)

lemma via_tip {G : Type} [NormedAddCommGroup G] {u w : Hy G}
    (hx : Angle x)
    (k : Ev (∀ ε, (line M f).AtTip f x ε → Match ε u w)) :
    Gap z.R⁻¹ u w := by
  obtain ⟨_, e, l⟩ := field.tip hx
  exact via_match (pay e) (filter_all _ => (¡k) _ ¡l)

lemma prepared (hp : Post M p) : Ready (f.A p) := by
  obtain ⟨c, hc, h⟩ := hp
  have n := (near_coframe (field.B_near hc h)).congr
    ((field.regular ⟨c, hc, h⟩).mono Rig.Regular.coframe_B)
  exact ⟨.of_near n, (det_near n).mp (field.margin hc).field.det_coframe_B⟩

lemma ready (hx : Angle x) (hs : In 0 1 s) : Ready (conn M f x s) :=
  field.prepared (field.point_post hx hs)

lemma poseCost (hx : Angle x) (hs : In 0 1 s) (n) :
    SmoothJetAt z.cheap 1 (pose n (line M f) f) (tx s x) :=
  pose_jet (field.state hx hs) (field.frame hx hs) n

lemma trail (hx : Angle x) (n) : Trail 0 1 (orbit n M f x) :=
  path_trail hx (fun _ hs => field.poseCost hx hs n)

lemma diff_lam (hx : Angle x) (hs : In 0 1 s) :
    Ev (DifferentiableAt ℝ (line M f).lam (tx s x)) :=
  filter_all _ => ((¡(field.state hx hs).sm).differentiableAt (by simp)).snd.fst

lemma lam_ne (hx : Angle x) (hs : In 0 1 s) :
    Ev ((line M f).lam (tx s x) ≠ 0) := by ugrow [field.lam_cost hx hs]

lemma solder (hx : Angle x) (hs : In 0 1 s) (n) :
    Ev (pd 0 (line M f).pos (tx s x) = speed (conn M f x s) (orbit n M f x s) ∧
      pd 0 (line M f).lam (tx s x) = (drift (conn M f x s) (orbit n M f x s)).lam ∧
      Solder (conn M f x s) (orbit n M f x s)) := by
  obtain ⟨_, _, tr⟩ := (field.curve hx hs).traces
  exact filter_all _ => solder_ξ f ¡(field.diff_lam hx hs) (¡tr).dξ
    ¡(field.ready hx hs).nonzero ¡(field.lam_ne hx hs) n

lemma screen (hx : Angle x) (hs : In 0 1 s) (n) (i : Fin 3) :
    Gap z.R⁻¹ (pd i.succ (line M f).pos (tx s x))
      (screenV s (conn M f x s) (orbit n M f x s) i) := by
  have d := field.via_law hx hs (.of_forall (fun _ k => k.dξ_ang i))
  refine ((d.read_fixed (field.ready hx hs) (field.lam_cost hx hs)).eq_left ?_).eq_right ?_
  · exact filter_all _ => (readV_ξ f ¡(field.diff_lam hx hs)
      ¡(field.ready hx hs).nonzero ¡(field.lam_ne hx hs) _).symm
  · exact filter_all _ => by rw [readV_smul, tx_zero]; rfl

lemma parallel {g : Hy (V 4 → V 6)} (hx : Angle x) (hs : In 0 1 s) (n)
    (k : Ev (∀ ε, (line M f).Laws f (tx s x) ε →
      Match ε (D ((line M f).A f) g (tx s x) 0) 0)) :
    Gap z.R⁻¹ (pd 0 g (tx s x)) (-(push (conn M f x s) (orbit n M f x s) *ᵥ g (tx s x))) :=
  (field.via_law hx hs k).by_err (filter_all _ => by
    rw [sub_zero, sub_neg_eq_add, push, ← (¡(field.solder hx hs n)).1]; rfl)

/-- Compact propagation along generators, with drift residuum
even on rough arcs. -/
lemma residual (hx : Angle x) (hs : In 0 1 s) (n) :
    Gap z.R⁻¹ (deriv (orbit n M f x) s) (drift (conn M f x s) (orbit n M f x s)) := by
  let dN : Hy (V 6) := if n then pd 0 ((line M f).N f) (tx s x) else 0
  have dn : Gap z.R⁻¹ dN
      (-(push (conn M f x s) (orbit n M f x s) *ᵥ (orbit n M f x s).N)) := by
    cases n
    · exact .of_eq (filter_all _ => by
        change 0 = -(_ *ᵥ 0)
        rw [Matrix.mulVec_zero, neg_zero])
    · exact field.parallel hx hs true (.of_forall (fun _ k => k.dN))
  have dv := field.parallel hx hs n (.of_forall (fun _ k => k.dV))
  have de (i : Fin 3) := field.parallel hx hs n (.of_forall (fun _ k => k.dE i))
  have r := field.solder hx hs n
  refine (((Compare.of_eq r.left).prod ((Compare.of_eq r.right.left).prod dv)).prod
    ((Compare.pi de).prod dn)).eq_left ?_
  filter_upwards [(field.state hx hs).sm, (field.frame hx hs).sm] with i p k
  have p := p.differentiableAt (by simp)
  have k := (k.differentiableAt (by simp)).snd
  have hj : HasDerivAt (fun t => (orbit n M f x t).N) dN s := by
    cases n
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_tx_left k.snd.fst
  have he : HasDerivAt (fun t => (line M f).E f (tx t x))
      (fun j => pd 0 (fun c => (line M f).E f c j) (tx s x)) s :=
    hasDerivAt_pi.mpr (fun j => hasDerivAt_tx_left (differentiableAt_pi.mp k.fst j))
  have lv := (hasDerivAt_tx_left p.snd.fst).prodMk (hasDerivAt_tx_left p.snd.snd)
  have en := he.prodMk hj
  exact (((hasDerivAt_tx_left p.fst).prodMk lv).prodMk en).deriv

lemma half_read (unit : Ev (rad x = 1)) (hs : In 0 1 s) :
    Gap z.R⁻¹ (deriv (half M f x) s)
      (read (line M f) f (tx s x) (sound M f x s).2) := by
  have hx := Angle.unit unit
  refine (.eq_left ((field.via_law hx hs (.of_forall (fun _ k => k.news))).trans (S := False) ?_)
    (path_der (field.jetP hx hs)))
  refine .mat fun i j => ?_
  have b : Bdd (s / (line M f).lam (tx s x)) :=
    .real (by ugrow [field.lam_cost hx hs, hs.tick_cost])
  have k := field.via_law hx hs (.of_forall (fun _ k => k.curvature i j))
  refine (((k.symm.eval 1).scale b).eq_left ?_).eq_right ?_
  · exact filter_all _ => by
      rw [Matrix.smul_apply, tx_zero, Lace.ξ, Pi.smul_apply, Pi.smul_apply, X_one]
      simp only [smul_eq_mul, mul_one]
      rarith [div_mul_cancel₀ s ¡(field.lam_ne hx hs) *
        (pd 0 ((line M f).Q f) (tx s x) i j)]
  · exact filter_all _ => by
      rw [Signal.read, Matrix.of_apply, tx_zero, sp_tx, ¡unit, one_pow, one_smul]
      rfl

end Calm

namespace Fine
variable (field : Fine M ρ z f)
include field

lemma poseCost (hx : Angle x) (hs : In 0 1 s) (n) :
    SmoothJetAt .base 1 (pose n (line M f) f) (tx s x) :=
  pose_jet (field.stateFirm hx hs) (field.frameFirm hx hs) n

lemma fit (hx : Angle x) (hs : In 0 1 s) (n) : Fit (orbit n M f x s) :=
  ⟨Budget.bound_base.mp (field.poseCost hx hs n).val, field.lam_cost hx hs⟩

lemma I_firm (hp : Post M p) : SmoothJetAt .base 1 f.I p :=
  (field.rawFirm hp).fst.map CEFE.Tcr.vecCL

lemma A_firm (hp : Post M p) : SmoothJetAt .base 1 f.A p :=
  .pi (fun i => ((field.rawFirm hp).snd.fst.apply i).map CEFE.TAlg.matCL)

lemma heard (hp : Post M p) : SmoothJetAt .base 1 (hear f) p := by
  have h := field.A_firm hp
  have m (i j : Fin 4) : SmoothJetAt .base 1 (fun q => f.A q i * f.A q j) p :=
    ((h.apply i).bilinear (bundle (LinearMap.mul ℝ (Mat 6 6))) (h.apply j)).mono (by ugrow [])
  exact h.prodMk (.pi (fun i => .pi (fun j =>
    ((((h.pd i).apply j).sub ((h.pd j).apply i)).add (m i j)).sub (m j i))))

lemma easy (hp : Post M p) : Easy (hear f) p :=
  fun _ h => (field.heard (hp.shift h)).jet

lemma soundCost (hx : Angle x) (hs : In 0 1 s) : Bdd (sound M f x s) :=
  (field.easy (field.point_post hx hs)).val

lemma connCost (hx : Angle x) (hs : In 0 1 s) : Bdd (conn M f x s) :=
  (field.soundCost hx hs).fst

lemma tapped (hx : Angle x) (hs : In 0 1 s) (hK : Bdd K) (n) :
    Pair z.R⁻¹ (Signal.read (line M f) f (tx s x) K)
      (press s (conn M f x s) K (orbit n M f x s)) := by
  have u := field.ready hx hs
  have v := field.fit hx hs n
  have y : Pair z.R⁻¹ _ _ := Compare.same v.bdd
  have c : Pair z.R⁻¹ _ _ := Compare.same (field.connCost hx hs)
  have t : Pair z.R⁻¹ _ _ := Compare.same (.real hs.tick_cost)
  have spr (i : Fin 3) := ((field.toCalm.screen hx hs n i).with_right
    (c.screenV y u u v v t i).right).strong (tiny_cut z).strict.bound
  exact Compare.tap (t.eq_left (.of_forall (tx_zero ..))) y.fst.snd.fst (.same hK)
    ((c.speed y u u v v).eq_left (field.solder hx hs n).left)
    (.pi spr) y.snd.fst v.lam v.lam

lemma half_residual (unit : Ev (rad x = 1)) (hs : In 0 1 s) (n) :
    Gap z.R⁻¹ (deriv (half M f x) s)
      (press s (conn M f x s) (sound M f x s).2 (orbit n M f x s)) :=
  have hx := Angle.unit unit
  (field.half_read unit hs).trans (field.tapped hx hs (field.soundCost hx hs).snd n).gap

end Fine

/-! ### Starting at the rim -/

lemma Angle.screen_bdd (hx : Angle x) : Bdd (screen x) := by
  obtain ⟨_, k, h⟩ := hx.near
  exact .of_near (h.map_nhds (cd_screen k (k := ∞)).continuousAt)

namespace Rim

variable {g : Hy Rig} {σ : ℝ}

def p₀ (M : Model) (x : V 3) := M.sl.map (M.sl.rim x)
def r₀ (M : Model) (x : V 3) := M.sl.factor (M.sl.rim x)
def v₀ (M : Model) (f : Rig) (x : V 3) :=
  r₀ M x • X - f.I (p₀ M x)
def A₀ (M : Model) (f : Rig) (x : V 3) (i) :=
  along (f.A (p₀ M x)) (pd i (p₀ M) x)
def E₀ (M : Model) (f : Rig) (x : V 3) (i) :=
  pd i (v₀ M f) x + A₀ M f x i *ᵥ v₀ M f x
def J₀ (M : Model) (f : Rig) (x : V 3) (i j : Fin 3) :=
  rad x ^ 2 • (pd i (fun y => E₀ M f y j) x + A₀ M f x i *ᵥ E₀ M f x j) +
    x i • E₀ M f x j + x j • E₀ M f x i

lemma post (h : Calm M ρ z f) (hx : Angle x) : Post M (p₀ M x) := by
  simpa only [point, line, Rig.pos_one, p₀] using h.point_post hx .stop

lemma geometry (m : M.Valid ∞) (hx : Angle x) :
    AllJetAt .base 1 (p₀ M) x ∧ AllJetAt .base 1 (r₀ M) x := by
  obtain ⟨_, k, n⟩ := hx.near
  exact ⟨.of_near ((m.gauge k).cd_map.comp _ (M.sl.cd_rim k)) n,
    .of_near ((m.gauge k).cd_factor.comp _ (M.sl.cd_rim k)) n⟩

section
variable {g : Rig} {x : V 3}

lemma at_rim (g : Rig) (x : V 3) :
    (line M g).state (tx 1 x) = (p₀ M x, r₀ M x, v₀ M g x) :=
  g.state_one M.sl x

lemma A_eq (d : DifferentiableAt ℝ (line M g).state (tx 1 x)) (i : Fin 3) :
    (line M g).A g (tx 1 x) i.succ = A₀ M g x i := by
  have p : DifferentiableAt ℝ (line M g).pos (tx 1 x) := d.fst
  have e : (fun y => (line M g).pos (tx 1 y)) = p₀ M := funext (g.pos_one M.sl)
  change along _ (pd i.succ _ _) = _
  rw [← pd_tx_right p i, e, show (line M g).pos (tx 1 x) = p₀ M x from congrFun e x]
  rfl

lemma E_eq (d : DifferentiableAt ℝ (line M g).state (tx 1 x)) (i : Fin 3) :
    (line M g).E g (tx 1 x) i = E₀ M g x i := by
  have v : DifferentiableAt ℝ (line M g).vel (tx 1 x) := d.snd.snd
  have e : (fun y => (line M g).vel (tx 1 y)) = v₀ M g := funext (g.vel_one M.sl)
  rw [Lace.E, D, ← pd_tx_right v i, A_eq d, e,
    show (line M g).vel (tx 1 x) = v₀ M g x from congrFun e x]
  rfl

lemma J_eq (d : ContDiffAt ℝ ∞ (line M g).state (tx 1 x))
    (p : DifferentiableAt ℝ ((line M g).frame g) (tx 1 x)) (i j : Fin 3) :
    (line M g).J g (tx 1 x) i j = J₀ M g x i j := by
  have k := d.differentiableAt (by simp)
  have h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (line M g).state (tx 1 y) :=
    ((txCLE 3).continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).eventually
      (((d.of_le (show (1 : ℕ∞ω) ≤ _ by simp)).eventually (by simp)).mono (fun _ u => u.differentiableAt (by simp)))
  have e : (fun y => (line M g).E g (tx 1 y) j) =ᶠ[𝓝 x] (fun y => E₀ M g y j) :=
    h.mono fun _ z => E_eq z j
  have dj : DifferentiableAt ℝ (fun y => (line M g).E g y j) (tx 1 x) :=
    differentiableAt_pi.mp p.snd.fst j
  rw [Lace.J, sp_tx, D, A_eq k, ← pd_tx_right dj, (e.pd i).self_of_nhds, E_eq k, E_eq k]
  rfl

end

lemma E_launch (f₀ : Calm M ρ z f) (hx : Angle x) (i) :
    Ev ((line M f).E f (tx 1 x) i = E₀ M f x i) :=
  filter_all _ => E_eq ((¡(f₀.state hx .stop).sm).differentiableAt (by simp)) i

lemma J_launch (f₀ : Calm M ρ z f) (hx : Angle x) (i j) :
    Ev ((line M f).J f (tx 1 x) i j = J₀ M f x i j) :=
  filter_all _ => J_eq ¡(f₀.state hx .stop).sm
    ((¡(f₀.frame hx .stop).sm).differentiableAt (by simp)) i j

lemma as_pair {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u v : Hy (V 3 → G)} {n : ℕ} (h : PairAt .base n a u v x x) : Pair a (u x) (v x) :=
  (gap_of (Budget.bound_base.mp h.val)).pair (Budget.bound_base.mp h.left.val)
    (Budget.bound_base.mp h.right.val)

/-- Launch agreements from fields as viewed on the rim. -/
lemma start (f₀ : Calm M ρ z f) (g₀ : Calm M σ z g) (hx : Angle x)
    (A : PairAt .base 1 a (fun y => f.A (p₀ M y)) (fun y => g.A (p₀ M y)) x x)
    (I : PairAt .base 2 a (fun y => f.I (p₀ M y)) (fun y => g.I (p₀ M y)) x x) (n) :
    Pair a (orbit n M f x 1) (orbit n M g x 1) ∧
      Pair a (half M f x 1) (half M g x 1) := by
  have geom := geometry f₀.blend.valid hx
  have p : PairAt .base 2 a _ _ _ _ := PairAt.refl (geom.1 2)
  have r : PairAt .base 2 a _ _ _ _ := PairAt.refl (geom.2 2)
  have v : PairAt .base 2 a (v₀ M f) (v₀ M g) x x :=
    (r.map_smooth (q := fun r => r • X) (by fun_prop)).sub I
  have b (i) : PairAt .base 1 a (fun y => A₀ M f y i) (fun y => A₀ M g y i) x x :=
    (A.prodMk (p.pd i)).map_smooth (q := fun z : Fiber × V 4 => along z.1 z.2)
      (contDiff_iff_contDiffAt.mpr fun _ => cd_evalOne contDiffAt_id.fst contDiffAt_id.snd)
  have e (i) : PairAt .base 1 a (fun y => E₀ M f y i) (fun y => E₀ M g y i) x x :=
    (v.pd i).add (((b i).prodMk (v.of_le (by decide))).map_smooth (q := fun z : Mat 6 6 × V 6 => z.1 *ᵥ z.2)
      (contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_id.fst.matrix_mulVec contDiffAt_id.snd))
  have radP : Pair a (rad x ^ 2) (rad x ^ 2) := .same (.real (by ugrow [hx.rad_cost]))
  have arg : Pair a x x := .same hx.cost
  have j₀ (i j) : Pair a (J₀ M f x i j) (J₀ M g x i j) :=
    ((radP.smul ((as_pair ((e j).pd i)).add
      ((as_pair (b i)).mv (as_pair (e j))))).add ((arg.eval i).smul (as_pair (e j)))).add
      ((arg.eval j).smul (as_pair (e i)))
  have S := (((as_pair p).prod ((as_pair r).prod (as_pair v))).eq_left
    (.of_forall (at_rim f x))).eq_right (.of_forall (at_rim g x))
  have E (i) := ((as_pair (e i)).eq_left (E_launch f₀ hx i)).eq_right (E_launch g₀ hx i)
  have J (i j) := ((j₀ i j).eq_left (J_launch f₀ hx i j)).eq_right (J_launch g₀ hx i j)
  have N : Pair a ((line M f).N f (tx 1 x)) ((line M g).N g (tx 1 x)) :=
    (Compare.const _).smul (.fsum (fun i => J i i))
  constructor
  · refine S.prod ((Compare.pi E).prod ?_)
    cases n
    · exact .const _
    · exact N
  · have b : Pair a (screen (sp (tx 1 x))) (screen (sp (tx 1 x))) := by
      simp only [sp_tx]; exact .same hx.screen_bdd
    exact .mat (fun i j => N.tractor ((J i j).add ((b.entry i j).smul N)))

lemma matched (h : Calm M ρ z f) (m : Fine M σ z M.f)
    (mch : Ev (Matched M f)) (hx : Angle x) (n) :
    Pair a (orbit n M f x 1) (orbit n M M.f x 1) ∧
      Pair a (half M f x 1) (half M M.f x 1) := by
  have s : Ev (∀ᶠ y in 𝓝 x, f.A (p₀ M y) = M.f.A (p₀ M y) ∧
      f.I (p₀ M y) = M.f.I (p₀ M y)) :=
    filter_all _ => (eventually_ne_nhds ¡hx.ne).mono
      (fun _ k => (¡mch).agrees _ (h.blend.valid.mem_rim k))
  have hp := post h hx
  have p (k : ℕ) : PairAt .base k a _ _ _ _ := PairAt.refl ((geometry h.blend.valid hx).1 k)
  exact start h m.toCalm hx
    (((p 1).comp_left (.refl ((m.A_firm hp).jet 1))).congr (s.mono fun s => s.mono (fun _ => And.left))
      (.of_forall (.of_forall fun _ => rfl)))
    (((p 2).comp_left (.refl ((m.I_firm hp).jet 2))).congr (s.mono fun s => s.mono (fun _ => And.right))
      (.of_forall (.of_forall fun _ => rfl))) n

lemma resemble (f₀ : Calm M ρ z f) (g₀ : Fine M σ z g) (r : Resemble M ρ z g f)
    (hx : Angle x) (n) :
    ‖orbit n M f x 1 - orbit n M g x 1‖ ≺[z.haze] 1 := by
  have hp := post f₀ hx
  let c : Hy ℝ := |jnorm 1 (fun y => f.A y - g.A y) (p₀ M x)| +
    |jnorm 2 (fun y => f.I y - g.I y) (p₀ M x)|
  have rim : Ev (p₀ M x ∈ M.Rim) := hx.ne.mono f₀.blend.valid.mem_rim
  have tiny : c ≺[z.haze] 1 := by unfold c; ugrow [r.rim_A _ rim, r.rim_I _ rim]
  have small := Budget.bound_base.mpr tiny.strict.bound
  have p (k : ℕ) : PairAt .base k c _ _ _ _ := PairAt.refl ((geometry f₀.blend.valid hx).1 k)
  have A : PairAt .base 1 c f.A g.A (p₀ M x) (p₀ M x) := by
    refine .of_right ((g₀.A_firm hp).jet _) small ⟨?_, by unfold c; ugrow []⟩
    exact filter_all _ => ((¡(f₀.regular hp)).cd_A.sub
      (¡(g₀.regular hp)).cd_A).of_le (WithTop.coe_le_coe.mpr le_top)
  have I : PairAt .base 2 c f.I g.I (p₀ M x) (p₀ M x) := by
    refine .of_right ((g₀.I_firm hp).jet _) small ⟨?_, by unfold c; ugrow []⟩
    exact filter_all _ => ((¡(f₀.regular hp)).cd_I.sub
      (¡(g₀.regular hp)).cd_I).of_le (WithTop.coe_le_coe.mpr le_top)
  ugrow [tiny, (start f₀ g₀.toCalm hx ((p 1).comp_left A) ((p 2).comp_left I) n).1.cost]

end Rim

end Orbit

variable {M : Model} {ρ σ : ℝ} {z : Depth} {f g : Hy Rig} {x : Hy (V 3)} {s a : Hy ℝ}

@[expose] public section

/-! ### Price helpers -/

section
variable {E : Type} [NormedAddCommGroup E] {b : Hy ℝ} {u u' v v' : Hy E}

/-- Perturb a pair comparison on both sides. -/
lemma Compare.wiggle (h : Pair a u v) (l : Gap b u' u) (r : Gap b v' v)
    (c : b ≲ a) (t : b ≲ 1) : Pair a u' v' :=
  (((l.with_right h.left).strong t).mono c).trans
    (h.trans (((r.with_right h.right).strong t).mono c).symm)

variable [NormedSpace ℝ E]

lemma Compare.smul_fixed {L R : Prop} (h : Compare L R a s b) (k : Bdd u) :
    Compare L R a (s • u) (b • u) :=
  h.clm (k.clm (.fixed (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip))

lemma Bdd.smul (h : Bdd s) (k : Bdd u) : Bdd (s • u) :=
  (((Compare.same k) : Pair 1 u u).scale h).left

lemma norm_scale (h : s ≐ 1) (u : Hy E) : ‖s • u‖ ≐ ‖u‖ := by
  simp only [norm_smul]
  ugrow [h]

end

/-- Ray intercept in tractor space. -/
def intercept (s : ℝ) (y : Y) :=
  y.lam • X - s • y.vel

lemma Compare.intercept {u u' : Hy Y} {s' : Hy ℝ}
    (h : Pair a u u') (k : Pair a s s') :
    Pair a (intercept s u) (intercept s' u') :=
  (h.fst.snd.fst.smul (.const X)).sub (k.smul h.fst.snd.snd)

lemma Calm.vel_bdd (h : Calm M ρ z f) (hx : Angle x) (hs : In 0 1 s) :
    Bdd ((line M f).vel (tx s x)) :=
  (show Bdd _ from h.state_cost hx hs).snd.snd

lemma Calm.intercept (h : Calm M ρ z f) (hx : Angle x) (hs : In 0 1 s) (n) :
    Pair z.R⁻¹ ((line M f).I f (tx s x)) (intercept s (orbit n M f x s)) := by
  have b : Bdd (Ref.intercept s (orbit n M f x s)) :=
    ((Bdd.real (h.lam_cost hx hs).1).smul (.fixed X)).sub
      ((Bdd.real hs.tick_cost).smul (h.vel_bdd hx hs))
  have k := h.via_law hx hs (.of_forall (fun _ l => l.ξ))
  refine ((k.symm.by_err ?_).with_right b).strong (tiny_cut z).strict.bound
  exact filter_all _ => by rw [tx_zero, Ref.intercept, sub_sub_eq_add_sub]; rfl

end

/-! ## Stability at the compact core

Given the RMS connection hypothesis along would-be generators,
and starting agreements, compare a rougher and a smoother fluence.
The conclusion is pointwise in angle. "Rough" here means no good
derivative estimates assumed (other than polynomial); the inputs
are still smooth.

* `Scene.snaps`: propagation from the rim, by the drift law.
  Gives pose and connection close in RMS. In particular frame
  angular variable E and traced variable N are close.
* This information controls angular curl and divergence of the
  E difference, still in RMS (`Snapshot.curl` and `div` via
  the link of angular derivatives to variable J).
* `Scene.gradient`: a local Hodge estimate then controls *all*
  angular derivatives of the difference (order one), hence all
  of the J difference.
* Thus for Q (part of the shear formula), again RMS difference
  small. Finish by Hardy inequality for news. -/

section
variable {B : Budget} {P Q : Hy ℝ → Hy ℝ → Prop} {e : Hy (ℝ → ℝ)}

/-- Envelope calculus. Think predicates of tick s and tolerance a.
Say an assertion is *lightly* true if it holds pointwise everywhere
once the tolerance dominates a weight that's small in L².
The weight must be nonnegative and continuous. -/
def Lightly (B : Budget) (P : Hy ℝ → Hy ℝ → Prop) :=
  ∃ e : Hy (ℝ → ℝ), Light B 0 1 e ∧
    ∀ s a : Hy ℝ, In 0 1 s → e s ≲ a → P s a

namespace Lightly

lemma into (h : Lightly B P) (k : ∀ s a : Hy ℝ, In 0 1 s → P s a → Q s a) :
    Lightly B Q := by
  obtain ⟨e, he, p⟩ := h
  exact ⟨e, he, fun s a hs c => k s a hs (p s a hs c)⟩

lemma covers (h : Light B 0 1 e) : Lightly B (fun s a => e s ≲ a) :=
  ⟨e, h, fun _ _ _ c => c⟩

lemma tiny {r : Hy ℝ} (h : r ≺[B] 1) : Lightly B (fun _ a => r ≲ a) :=
  (covers (.abs (by ugrow []) h)).into (fun _ _ _ c => by ugrow [c])

lemma and (h : Lightly B P) (k : Lightly B Q) :
    Lightly B (fun s a => P s a ∧ Q s a) := by
  obtain ⟨e, he, p⟩ := h
  obtain ⟨d, hd, q⟩ := k
  exact ⟨_, he.add hd, fun s a hs c =>
    ⟨p s a hs (by ugrow [c, he.nn hs, hd.nn hs]), q s a hs (by ugrow [c, he.nn hs, hd.nn hs])⟩⟩

lemma all {ι : Type} [Fintype ι] {P : ι → Hy ℝ → Hy ℝ → Prop}
    (h : ∀ i, Lightly B (P i)) : Lightly B (fun s a => ∀ i, P i s a) := by
  classical
  have k (t : Finset ι) : Lightly B (fun s a => ∀ i ∈ t, P i s a) := by
    induction t using Finset.induction with
    | empty =>
      exact (tiny (r := 0) (by ugrow [])).into (by simp)
    | insert i t _ ih =>
      exact ((h i).and ih).into (by simp)
  exact (k Finset.univ).into (by simp)

lemma square (h : Lightly B (fun s a => e s ≲ a)) :
    (∫ t in (0 : ℝ)..1, e t ^ 2) ≺[B] 1 := by
  obtain ⟨d, hd, p⟩ := h
  have k := hd.sq.compare (f := fun t => e t ^ 2) (fun s hs => by ugrow [p s (d s) hs .rfl])
  ugrow [k, hd.light]

end Lightly

end

namespace Rough

/-- Fields for comparison. -/
structure Scene (M : Model) (ρ σ : ℝ) (z : Depth) (f g : Hy Rig) : Prop where
  rough : Calm M ρ z f
  fine : Fine M σ z g
  resembles : Resemble M ρ z g f

/-- Pointwise hypotheses propagating along a generator.
The pose (including E and N) is bounded. Full connection at
the generator position need not be. -/
structure Snapshot (M : Model) (ρ σ : ℝ) (z : Depth) (f g : Hy Rig)
    (x : Hy (V 3)) (s a : Hy ℝ) : Prop extends Scene M ρ σ z f g where
  angle : Angle x
  tick : In 0 1 s
  tol : z.R⁻¹ ≲ a
  state : Pair a (orbit true M f x s) (orbit true M g x s)
  conn : Wide a (conn M f x s) (conn M g x s)

/-! ### Propagation along the generator -/

abbrev rift (M : Model) (f g : Rig) (x : V 3) (s : ℝ) :=
  ‖f.A (point M f x s) - g.A (point M f x s)‖

namespace Scene
variable (w : Scene M ρ σ z f g)
include w

lemma light (hx : Angle x) : Light z.haze 0 1 (rift M f g x) := by
  obtain ⟨_, sh⟩ := w.rough.shadow hx
  refine ⟨Through.weight ?_, w.resembles.along _ _ sh⟩
  intro s hs
  have p := w.rough.point_post hx hs
  exact filter_all _ => by
    have c := (¡(w.rough.point_jet hx hs).sm).continuousAt
    exact ((¡(w.rough.regular p)).cd_A.continuousAt.comp c).sub
      ((¡(w.fine.regular p)).cd_A.continuousAt.comp c)

lemma conn (hx : Angle x) (hs : In 0 1 s)
    (k : Gap a (orbit true M f x s) (orbit true M g x s))
    (d : rift M f g x s ≲ a) :
    Wide a (conn M f x s) (conn M g x s) :=
  have p : Gap a (point M f x s) (point M g x s) := k.fst.fst
  (gap_of d).trans (p.map (w.fine.easy (w.rough.point_post hx hs))
    (w.fine.easy (w.fine.point_post hx hs))).fst

lemma propagated (hx : Angle x) :
    ∃ r : Hy ℝ, r ≺[z.haze] 1 ∧
      ∀ s : Hy ℝ, In 0 1 s → Pair r (orbit true M f x s) (orbit true M g x s) := by
  let e : Hy (ℝ → ℝ) := fun s => rift M f g x s + |z.R⁻¹|
  have he : Light z.haze 0 1 e := (w.light hx).add
    (.abs (by ugrow []) (by ugrow [tiny_cut z, haze_imp z]))
  have rev := he.cut .stop .start
  let y : Hy (ℝ → Y) := fun s => orbit true M f x s - orbit true M g x s
  let r : Hy ℝ := ‖y 1‖ + |∫ t in (1 : ℝ)..0, e t|
  have tiny : r ≺[z.haze] 1 := by
    unfold r
    have rim : ‖y 1‖ ≺[z.haze] 1 := Rim.resemble w.rough w.fine w.resembles hx true
    ugrow [rim, rev.l1 (by ugrow [])]
  suffices ∀ s : Hy ℝ, In 1 0 s → ‖y s‖ ≲ r from
    ⟨r, tiny, fun s hs => ((gap_of (this s hs.symm)).with_right
      (w.fine.fit hx hs true).bdd).strong tiny.strict.bound⟩
  have t := w.rough.trail hx true
  have t' := w.fine.trail hx true
  have ty : Trail 1 0 y := (t.sub t').symm
  refine ty.watch rev.toWeight (by ugrow []) (by unfold r; ugrow [])
    (by unfold r; ugrow []) tiny.strict (fun s hs₀ b => ?_)
  have hs := hs₀.symm
  let u : Hy ℝ := ‖y s‖ + e s
  have cost : ‖y s‖ ≲ u := by unfold u; ugrow [he.nn hs]
  have nn : Ev (0 ≤ rift M f g x s) := .of_forall (norm_nonneg _)
  have tol : z.R⁻¹ ≲ u := by unfold u e; ugrow [nn]
  have d : rift M f g x s ≲ u := by unfold u e; ugrow [nn]
  have h := w.fine.fit hx hs true
  have bounded : Bdd (orbit true M f x s) := (b.add h.bdd).congr (.of_forall (sub_add_cancel ..))
  have k := (gap_of cost).pair bounded h.bdd
  have driver := k.drift (w.rough.ready hx hs) (w.fine.ready hx hs)
    ⟨bounded, w.rough.lam_cost hx hs⟩ h (w.conn hx hs k.gap d)
  exact (norm_eq (t.sub_der t' hs)).1.trans
    (((w.rough.residual hx hs true).mono tol).trans
      (driver.trans ((w.fine.residual hx hs true).mono tol).symm)).cost

lemma snaps (hx : Angle x) : Lightly z.haze (Snapshot M ρ σ z f g x) := by
  obtain ⟨r, hr, p⟩ := w.propagated hx
  have deep : z.R⁻¹ ≺[z.haze] 1 := by ugrow [tiny_cut z, haze_imp z]
  exact ((Lightly.tiny deep).and ((Lightly.tiny hr).and (.covers (w.light hx)))).into
    (fun s _ hs h =>
      have k := (p s hs).mono h.2.1
      ⟨w, hx, hs, h.1, k, w.conn hx hs k.gap h.2.2⟩)

end Scene

-- C denotes the calibration label being considered.

local notation "C" => tx s x

/-! ### Algebra from frame laws -/

lemma tf (h : Calm M ρ z f) (hx : Angle x) (hs : In 0 1 s) (i j) :
    Gap z.R⁻¹ ((line M f).TF f C i j)
      ((line M f).P f C i j • (line M f).vel C + (line M f).Q f C i j • (line M f).I f C) :=
  h.via_law hx hs (.of_forall (fun _ k => k.tf i j))

lemma tf_bdd (h : Fine M ρ z f) (hx : Angle x) (hs : In 0 1 s) (i j) :
    Bdd ((line M f).TF f C i j) := by
  have news := (h.frameFirm hx hs).snd.snd.snd.snd
  have p := (entry_cost _ i j).trans (Budget.bound_base.mp news.fst.val)
  have q := (entry_cost _ i j).trans (Budget.bound_base.mp news.snd.val)
  exact (((tf h.toCalm hx hs i j).with_right
    (((Bdd.real p).smul (h.vel_bdd hx hs)).add
      ((Bdd.real q).smul (h.intercept hx hs true).left))).strong (tiny_cut z).strict.bound).left

lemma sym_screen (x : V 3) (i j) : screen x i j = screen x j i := by
  simp only [screen, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  simp only [eq_comm, mul_comm]

lemma sym_j (h : Calm M ρ z f) (hx : Angle x) (hs : In 0 1 s) (i j) :
    Gap z.R⁻¹ ((line M f).J f C i j) ((line M f).J f C j i) := by
  have p := (h.via_law hx hs (.of_forall (fun _ k => k.stfP.symm))).entry j i
  have q := (h.via_law hx hs (.of_forall (fun _ k => k.stfQ.symm))).entry j i
  have k := (p.smul_fixed (h.vel_bdd hx hs)).add (q.smul_fixed (h.intercept hx hs true).left)
  refine ((tf h hx hs i j).trans (k.trans (tf h hx hs j i).symm)).by_err ?_
  exact filter_all _ => by rw [Lace.TF, Lace.TF, sym_screen, add_sub_add_right_eq_sub]

lemma easy_norm_inv (h : Calm M ρ z f) (hx : Angle x) (hs : In 0 1 s) :
    Easy (fun y => (y ⬝ᵥ y)⁻¹) ((line M f).I f C) := by
  obtain ⟨_, n⟩ := (h.intercept hx hs true).left.near
  exact .fixed n ((contDiffAt_id.dotProduct contDiffAt_id).inv
    (mt dotProduct_self_eq_zero.mp ((near_nz n).mpr (h.curve hx hs).I_ne)))

namespace Snapshot
variable (h : Snapshot M ρ σ z f g x s a)
include h

lemma E (i) : Pair a ((line M f).E f C i) ((line M g).E g C i) := h.state.snd.fst.eval i
lemma N : Pair a ((line M f).N f C) ((line M g).N g C) := h.state.snd.snd
lemma radP : Pair a (rad x ^ 2) (rad x ^ 2) := .same (.real (by ugrow [h.angle.rad_cost]))
lemma tickP : Pair a s s := .same (.real h.tick.tick_cost)

lemma I : Pair a ((line M f).I f C) ((line M g).I g C) :=
  ((h.rough.intercept h.angle h.tick true).mono h.tol).trans
    ((h.state.intercept h.tickP).trans ((h.fine.intercept h.angle h.tick true).mono h.tol).symm)

lemma L : Pair a ((line M f).L f C) ((line M g).L g C) := by
  have r := h.I.map (easy_norm_inv h.rough h.angle h.tick)
    (easy_norm_inv h.fine.toCalm h.angle h.tick)
  have w := r.smul ((Compare.const tau).mv h.I)
  have v := h.state.fst.snd.snd
  have t := ((w.sub ((w.tractor v).smul (h.N.sub v))).sub
    ((w.tractor h.N).smul v)).sub
    (h.radP.smul (Compare.fsum (fun i => (w.tractor (h.E i)).smul (h.E i))))
  simp only [Lace.L, sp_tx, div_eq_mul_inv]
  exact t.sub (((t.tractor t).mul (.const _)).smul h.I)

lemma angular (i : Fin 3) :
    Pair a (pd i.succ (line M f).pos C) (pd i.succ (line M g).pos C) :=
  have l := h.rough.ready h.angle h.tick
  have r := h.fine.ready h.angle h.tick
  have k : Fit (orbit true M f x s) := ⟨h.state.left, h.rough.lam_cost h.angle h.tick⟩
  (h.conn.screenV h.state l r k (h.fine.fit h.angle h.tick true) h.tickP i).wiggle
    (h.rough.screen h.angle h.tick true i) (h.fine.screen h.angle h.tick true i)
    h.tol (tiny_cut z).strict.bound

lemma pull (i : Fin 3) :
    Wide a ((line M f).A f C i.succ) ((line M g).A g C i.succ) :=
  h.conn.along (h.angular i)

end Snapshot

/-! ### J and angular gradient of E -/

abbrev gradE (l : Lace) (f : Rig) (c : V 4) (i j : Fin 3) :=
  pd i.succ (fun y => l.E f y j) c

abbrev bias (l : Lace) (f : Rig) (s : ℝ) (x : V 3) (i j : Fin 3) :=
  let c := tx s x
  rad x ^ 2 • (l.A f c i.succ *ᵥ l.E f c j) +
    x i • l.E f c j + x j • l.E f c i

lemma j_eq (l : Lace) (f : Rig) (s x i j) :
    l.J f (tx s x) i j = rad x ^ 2 • gradE l f (tx s x) i j + bias l f s x i j := by
  rw [Lace.J, D, sp_tx, smul_add, add_assoc, add_assoc]
  simp only [bias, gradE, add_assoc]

abbrev gradDiff (M : Model) (f g : Rig) (c : V 4) (i j : Fin 3) :=
  gradE (line M f) f c i j - gradE (line M g) g c i j

abbrev jDiff (M : Model) (f g : Rig) (c : V 4) (i j : Fin 3) :=
  (line M f).J f c i j - (line M g).J g c i j

namespace Snapshot
variable (h : Snapshot M ρ σ z f g x s a)
include h

lemma compare_grad (i j) :
    Gap a (jDiff M f g C i j) (rad x ^ 2 • gradDiff M f g C i j) := by
  have x₀ : Pair a x x := .same h.angle.cost
  have k : Wide a (bias (line M f) f s x i j) (bias (line M g) g s x i j) :=
    ((((h.pull i).mv (h.E j)).scale h.radP.left).add ((x₀.eval i).smul (h.E j)).wide).add
      ((x₀.eval j).smul (h.E i)).wide
  exact k.by_err (filter_all _ => by
    rw [jDiff, j_eq, j_eq, gradDiff, smul_sub, add_sub_add_comm, add_sub_cancel_left])

lemma via_grad {u v : Hy (V 6)}
    (k : Gap a u (rad x ^ 2 • v)) (b : ‖u‖ ≲ a) : ‖v‖ ≲ a :=
  (norm_scale (s := rad x ^ 2) (by ugrow [h.angle.rad_cost]) v).2.trans
    (k.symm.trans (Compare.zero b)).size

lemma curl (i j) : ‖gradDiff M f g C i j - gradDiff M f g C j i‖ ≲ a := by
  refine h.via_grad (((h.compare_grad i j).sub (h.compare_grad j i)).eq_right
    (.of_forall (smul_sub ..))) ?_
  exact (((sym_j h.rough h.angle h.tick i j).sub (sym_j h.fine.toCalm h.angle h.tick i j)).mono h.tol).cost

lemma div : ‖∑ i, gradDiff M f g C i i‖ ≲ a := by
  refine h.via_grad ((Compare.fsum (fun i => h.compare_grad i i)).eq_right
    (.of_forall (Finset.smul_sum ..))) ?_
  have d : ‖(-(1 / 2 : ℝ)) • ∑ i, jDiff M f g C i i‖ ≲ a := by
    simp only [jDiff, Finset.sum_sub_distrib, smul_sub]
    exact h.N.cost
  exact (norm_scale (s := -(1 / 2)) (by ugrow []) _).2.trans d

lemma tf_pair (i j) (grad : ‖gradDiff M f g C i j‖ ≲ a) :
    Wide a ((line M f).TF f C i j) ((line M g).TF g C i j) := by
  have grad' := (Compare.zero grad).scale h.radP.left
  simp only [smul_zero] at grad'
  have e := gap_of ((h.compare_grad i j).trans grad').size
  have b : Pair a (screen x) (screen x) := .same h.angle.screen_bdd
  refine Compare.with_right (R := False) ?_ (tf_bdd h.fine h.angle h.tick i j)
  simp only [Lace.TF, sp_tx]
  exact e.add (((b.entry i j).smul h.N).gap)

lemma shear (grad : ∀ i j, ‖gradDiff M f g C i j‖ ≲ a) :
    Wide a (shearAux M f x s) (shearAux M g x s) :=
  .mat fun i j => (h.L.symm.tractor (h.tf_pair i j (grad i j)).symm).symm

end Snapshot

/-! ### Hodge estimate and conclusion -/

/-- Difference of E, one component. -/
abbrev form (M : Model) (f g : Rig) (k : Fin 6) (i : Fin 3) (s : ℝ) (x : V 3) :=
  ((line M f).E f (tx s x) i - (line M g).E g (tx s x) i) k

namespace Scene
variable (w : Scene M ρ σ z f g)
include w

lemma jet (hx : Angle x) (hs : In 0 1 s) (k i) :
    SmoothJetAt z.cheap 1 (fun p => form M f g k i p.2 p.1) (x, s) := by
  have id := JAt.id (s := True) (z.cheap.of_bound (via_prod hx.cost (Bdd.real hs.tick_cost)))
  have j := (id.snd.prodMk id.fst).map (txCLE 3).toContinuousLinearMap
  have e := ((w.rough.frame hx hs).snd.fst.apply i).sub ((w.fine.frame hx hs).snd.fst.apply i)
  exact j.comp_left (e.apply k)

lemma pd_form (hx : Angle x) (hs : In 0 1 s) (k) :
    Ev (∀ i j, pd i (form M f g k j s) x = gradDiff M f g C i j k) := by
  filter_upwards [(w.rough.frame hx hs).snd.fst.sm, (w.fine.frame hx hs).snd.fst.sm]
    with t p q i j
  have p := differentiableAt_pi.mp (p.differentiableAt (by simp)) j
  have q := differentiableAt_pi.mp (q.differentiableAt (by simp)) j
  have d := p.sub q
  exact (pd_tx_right (differentiableAt_pi.mp d k) i).trans
    ((pd_apply d k).trans (congrFun (pd_sub p q) k))

omit w in
lemma component {v : Hy (V 6)} (h : ‖v‖ ≲ a) (k) : v k ≲ a := by
  ugrow [eval_via h k]

lemma hodge (k : Fin 6) (c : ℝ) (hc : 0 < c)
    (ball : ∀ y : Hy (V 3), Ev (‖y - x‖ ≤ c) → Angle y) :
    Hodge.Form z.h⁻¹ x c (form M f g k) where
  huge := huge_h z
  pos := hc
  jet i y h s hs := w.jet (ball y h) hs k i
  val i y h := Lightly.square ((w.snaps (ball y h)).into fun _ _ _ j =>
    ((j.E i).eval k).val)
  curl i j y h := by
    refine Lightly.square ((w.snaps (ball y h)).into fun s _ hs snap => ?_)
    have e := w.pd_form snap.angle hs k
    refine Bound.trans (Bound.of_ev_eq ?_) (component (snap.curl i j) k)
    exact filter_all _ => by rw [(¡e) i j, (¡e) j i]; rfl
  div y h := by
    refine Lightly.square ((w.snaps (ball y h)).into fun s _ hs snap => ?_)
    have e := w.pd_form snap.angle hs k
    refine Bound.trans (Bound.of_ev_eq ?_) (component snap.div k)
    exact filter_all _ => by simp only [¡e, Finset.sum_apply]

omit w in
lemma ball (hx : Angle x) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Hy (V 3), Ev (‖y - x‖ ≤ c) → Angle y := by
  obtain ⟨u, k, n⟩ := hx.near
  let c := ‖u‖ / 4
  have pos := norm_pos_iff.mpr k
  have pc : 0 < c := by unfold c; rarith [pos]
  refine ⟨c, pc, fun y h => ⟨?_, ?_⟩⟩
  · have d : ‖y - x‖ ≲ 1 := by ugrow [h, Bound.const c]
    simpa only [sub_add_cancel] using via d hx.cost
  · have lower := fixed_lower _ pc.ne'
    refine lower.trans (.of_le (.of_forall pc.le) ?_)
    have near : Ev (‖u - x‖ ≤ c) := by
      simp only [norm_sub_rev u]
      ugrow [near_iff.mp n, lower, pc]
    exact filter_all _ => by
      have e := norm_le_norm_sub_add x y
      rw [norm_sub_rev] at e
      rarith [e, norm_le_norm_sub_add u x, ¡near, ¡h, pc, show c = ‖u‖ / 4 from rfl]

lemma gradient (hx : Angle x) :
    Lightly z.haze (fun s' a => ∀ i j, ‖gradDiff M f g (tx s' x) i j‖ ≲ a) := by
  obtain ⟨c, p, h⟩ := ball hx
  refine .all (P := fun i s' a => ∀ j, ‖gradDiff M f g (tx s' x) i j‖ ≲ a) (fun i =>
    .all (P := fun j s' a => ‖gradDiff M f g (tx s' x) i j‖ ≲ a) (fun j => ?_))
  have el (k : Fin 6) := Lightly.covers ((w.hodge k c p h).light i j)
  refine (Lightly.all el).into (fun s a hs d => via_pi (fun k => ?_))
  refine Bound.trans (.of_ev_eq ?_) (d k)
  exact filter_all _ => by rw [(¡(w.pd_form hx hs k)) i j, Real.norm_eq_abs]

lemma close (hx : Angle x) :
    fluor M.sl f z.R x - fluor M.sl g z.R x ≺[z.haze] 1 :=
  fluence_transfer w.rough w.fine hx
    ⟨((w.rough.trailQ hx).sub (w.fine.trailQ hx)).through.weight,
      Lightly.square (((w.snaps hx).and (w.gradient hx)).into
        (fun _ _ _ k => (k.1.shear k.2).cost))⟩

end Scene
end Rough

variable [CoastAPI] [PadAPI] [CurveAPI] [ScriAPI]

public lemma fine (h : Clear M ρ z f) :
    Fine M ρ z f ∧ ∃ σ, Fine M σ z M.f := by
  obtain ⟨σ, b⟩ := h.blend.valid.base_blend_any h.blend.low
  have m := Fine.model (calm h.quiet (b z))
  exact ⟨Fine.from (calm h.quiet h.blend) h.firm m, σ, m⟩

public theorem makeFluor : FluorAPI where
  bounded h _ hx := (fine h).1.bounded (.unit hx)
  resemble h k r _ hx := Rough.Scene.close ⟨calm h.quiet k, (fine h).1, r⟩ (.unit hx)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Ref.makeFluor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Ref

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.Plane
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Target
import Mathlib.Tactic.LinearCombination

/-!
# Plykin construction: preliminaries and interfaces

We set up the grid, a way to periodize localized smooth corrections,
and some calculus. Then we give the main interfaces for the cover,
projection, and quotient dynamics.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Plane

section Basics
/-!
## Preliminaries for Plykin construction

Lattice geometry, periodic smooth corrections, and calculus helpers.
-/

section Grid
/-!
Facts about the period grid, half grid, and marker placement.
-/

lemma beta_gt : 1000 < beta := lt_trans (by norm_num) beta_bounds.1

lemma beta_pos : 0 < beta := lt_trans (by norm_num) beta_gt

def grid : AddSubgroup Pt where
  carrier := {p | Lattice p}
  add_mem' := Lattice.add
  zero_mem' := ⟨0, 0, by simp [shift]⟩
  neg_mem' := Lattice.neg

def half : AddSubgroup Pt where
  carrier := {p | p + p ∈ grid}
  add_mem' := by
    rintro x y (hx : x + x ∈ grid) (hy : y + y ∈ grid)
    change (x + y) + (x + y) ∈ grid
    rw [add_add_add_comm]
    exact grid.add_mem hx hy
  zero_mem' := by change 0 + 0 ∈ grid; simp
  neg_mem' := by
    rintro x (hx : x + x ∈ grid)
    change -x + -x ∈ grid
    rw [← neg_add]
    exact grid.neg_mem hx

lemma le_half : grid ≤ half := fun _ hp ↦ grid.add_mem hp hp

lemma A_mem {p : Pt} (hp : p ∈ grid) : A p ∈ grid := Lattice.image hp

lemma A_sub_mem {p : Pt} (hp : p ∈ half) : A p - p ∈ grid := by
  obtain ⟨m, n, h⟩ := hp
  refine ⟨250*n, m + 500*n, ?_⟩
  have h₂ : (A p - p) + (A p - p) = _ := (sub_add_sub_comm ..).trans
    (congrArg₂ (· - ·) ((map_add A p p).symm.trans (congrArg A h.symm)) h.symm)
  apply smul_right_injective Pt (show (2:ℝ) ≠ 0 from two_ne_zero)
  change (2:ℝ) • _ = (2:ℝ) • _
  rw [two_smul ℝ, two_smul ℝ]
  rw [h₂, A_shift, eq_sub_iff_add_eq, ← shift_add, ← shift_add]
  congr 1 <;> ring

lemma A_grid_surj {q : Pt} (hq : q ∈ grid) : ∃ p ∈ grid, A p = q := by
  obtain ⟨m, n, rfl⟩ := hq
  refine ⟨shift (1001*m - 500*n) (-2*m + n), ⟨_, _, rfl⟩, ?_⟩
  rw [A_shift]
  congr 1 <;> ring

lemma snd_bound (p : Pt) : |p.2| ≤ ‖p‖ := le_max_right _ _
lemma fst_bound (p : Pt) : |p.1| ≤ ‖p‖ := le_max_left _ _

def dif : Pt →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

lemma dif_bound (p : Pt) : |dif p| ≤ ‖p‖ + ‖p‖ :=
  (abs_sub ..).trans (add_le_add (fst_bound p) (snd_bound p))

private lemma small_dif_aux {p : Pt} (hp : p ∈ half) (h : |dif p| < 240) :
    dif p = 0 ∧ ∃ m : ℤ, p.1 + p.1 = m := by
  obtain ⟨m, n, hp⟩ := hp
  have hd : dif p = (n : ℝ) * ((beta-r)/4) := by
    have hh : dif p + dif p = _ := (map_add ..).symm.trans (congrArg dif hp.symm)
    rw [shift_apply] at hh
    change dif p + dif p = (m + n * ((beta-1)/2)) - (m + n * ((r-1)/2)) at hh
    linear_combination hh / 2
  have hspan : 240 ≤ |(beta-r)/4| :=
    le_trans (by linarith only [beta_gt, r_lt]) (le_abs_self ((beta-r)/4))
  have hn : n = 0 := by
    by_contra hn
    have : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [hd, abs_mul] at h
    exact not_lt_of_ge (hspan.trans (le_mul_of_one_le_left (abs_nonneg _) this)) h
  subst n
  rw [hd, Int.cast_zero, zero_mul]
  refine ⟨rfl, m, ?_⟩
  rw [shift_apply, Int.cast_zero, zero_mul, zero_mul, add_zero] at hp
  exact congrArg Prod.fst hp.symm

lemma small_dif {p : Pt} (hp : p ∈ half) (h : |dif p| < 240) : dif p = 0 :=
  (small_dif_aux hp h).1

lemma half_zero_of_small {p : Pt} (hp : p ∈ half) (h : ‖p‖ < 1/2) : p = 0 := by
  obtain ⟨hd, m, hm⟩ := small_dif_aux hp
    ((dif_bound p).trans_lt ((add_lt_add h h).trans (by norm_num)))
  have : |(m:ℝ)| < 1 := by
    rw [← hm]
    have hu := (fst_bound p).trans_lt h
    exact (abs_add_le ..).trans_lt ((add_lt_add hu hu).trans_le (by norm_num))
  have hm' : |m| < 1 := by exact_mod_cast this
  have : m = 0 := Classical.byContradiction fun hn ↦ hm'.not_ge (Int.one_le_abs hn)
  rw [this, Int.cast_zero] at hm
  have hu : p.1 = 0 := by linear_combination hm / 2
  exact Prod.ext hu ((sub_eq_zero.mp (show p.1 - p.2 = 0 from hd)).symm.trans hu)

lemma half_sep {p q : Pt} (hp : p ∈ half) (hq : q ∈ half) (h : dist p q < 1/2) : p = q :=
  sub_eq_zero.mp (half_zero_of_small (half.sub_mem hp hq) (by rwa [← dist_eq_norm]))

private lemma marker_dif {p : Pt} {d : ℝ} (hp : p ∈ marker d) :
    d - 6 ≤ dif p ∧ dif p ≤ d + 6 := by
  change _ ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ _
  exact ⟨(show d - 6 = -2 - (-d + 4) by ring).trans_le (sub_le_sub hp.1.1 hp.2.2),
    (sub_le_sub hp.1.2 hp.2.1).trans_eq (by ring)⟩

lemma not_half {p : Pt} (h : 0 < dif p) (h' : dif p < 240) : p ∉ half :=
  fun hp ↦ h.ne' (small_dif hp ((abs_of_pos h).trans_lt h'))

lemma marker_avoids {d : ℝ} (lo : 50 ≤ d) (hi : d ≤ 150)
    {p c : Pt} (hp : p ∈ marker d) (hc : c ∈ half) : 1 < dist p c := by
  by_contra! hpc
  rw [dist_eq_norm] at hpc
  have h := (dif_bound (p-c)).trans (add_le_add hpc hpc)
  rw [map_sub, abs_le] at h
  have hd := marker_dif hp
  apply not_half _ _ hc
  · linarith only [lo, hd.1, h.2]
  · linarith only [hi, hd.2, h.1]

lemma marker_separate {p q : Pt} (hp : p ∈ marker 50) (hq : q ∈ marker 150) :
    q - p ∉ grid ∧ q + p ∉ grid := by
  obtain ⟨pl, ph⟩ := marker_dif hp
  obtain ⟨ql, qh⟩ := marker_dif hq
  constructor
  · intro h
    apply not_half _ _ (le_half h)
    · rw [map_sub]; exact lt_of_lt_of_le (by norm_num) (sub_le_sub ql ph)
    · rw [map_sub]; exact (sub_le_sub qh pl).trans_lt (by norm_num)
  · intro h
    apply not_half _ _ (le_half h)
    · rw [map_add]; exact lt_of_lt_of_le (by norm_num) (add_le_add ql pl)
    · rw [map_add]; exact (add_le_add qh ph).trans_lt (by norm_num)

def cell : Set Pt :=
  (fun x : Pt ↦ x.1 • e + x.2 • f) '' (Icc 0 1 ×ˢ Icc 0 1)

lemma compact_cell : IsCompact cell :=
  (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))

lemma coords_surj (p : Pt) : ∃ a b : ℝ, a • e + b • f = p := by
  have hn : beta - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt
    (r_lt.trans ((by norm_num : (1:ℝ)/1000 < 1000).trans beta_gt)))
  let b := (p.1-p.2)*2 / (beta-r)
  have hb : b * (beta-r) = _ := div_mul_cancel₀ _ hn
  refine ⟨p.2 - b * ((r-1)/2), b, Prod.ext ?_ ?_⟩
  · change (_ - _ : ℝ) * 1 + b * ((beta-1)/2) = _
    linear_combination hb / 2
  · change (_ - _ : ℝ) * 1 + b * ((r-1)/2) = _
    rw [mul_one, sub_add_cancel]

lemma reduce (p : Pt) : ∃ q ∈ cell, ∃ l ∈ grid, q + l = p := by
  obtain ⟨a, b, rfl⟩ := coords_surj p
  have h (t : ℝ) : Int.fract t ∈ Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨_, ⟨(Int.fract a, Int.fract b), ⟨h _, h _⟩, rfl⟩, shift ⌊a⌋ ⌊b⌋, ⟨_, _, rfl⟩, ?_⟩
  rw [shift, add_add_add_comm, ← add_smul, ← add_smul]
  rw [Int.fract_add_floor, Int.fract_add_floor]

lemma discrete_half : IsDiscrete (half : Set Pt) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun p hp ↦
    ⟨Metric.ball p (1/2), Metric.isOpen_ball, Subset.antisymm
      (fun _ h ↦ half_sep h.2 hp h.1)
      (singleton_subset_iff.mpr ⟨Metric.mem_ball_self (by norm_num), hp⟩)⟩

lemma closed_half : IsClosed (half : Set Pt) := by
  have : DiscreteTopology half := isDiscrete_iff_discreteTopology.mp discrete_half
  exact AddSubgroup.isClosed_of_discreteTopology

lemma closed_grid : IsClosed (grid : Set Pt) := by
  have : DiscreteTopology grid :=
    isDiscrete_iff_discreteTopology.mp (discrete_half.mono le_half)
  exact AddSubgroup.isClosed_of_discreteTopology

lemma finite_half : (cell ∩ (half : Set Pt)).Finite :=
  (compact_cell.inter_right closed_half).finite (discrete_half.mono inter_subset_right)

end Grid

section Periodize
/-!
Replicate a smooth correction of small support around every
grid (or half-grid) point. Also our standard cutoffs.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Replica (G : AddSubgroup Pt) (d D : Pt → E) : Prop where
  smooth : ContDiff ℝ ∞ D
  odd : ∀ p, D (-p) = -D p
  periodic : ∀ p, ∀ c ∈ G, D (p+c) = D p
  near : ∀ {p c}, c ∈ G → dist p c < 1/8 → D p = d (p-c)
  far : ∀ {p}, (∀ c ∈ G, ¬ dist p c < 1/8) → D =ᶠ[𝓝 p] fun _ ↦ 0

lemma replicate {G : AddSubgroup Pt} (hG : G ≤ half) {d : Pt → E}
    (sm : ContDiff ℝ ∞ d) (odd : ∀ p, d (-p) = -d p) (supp : ∀ p, 1/16 ≤ ‖p‖ → d p = 0) :
    ∃ D, Replica G d D := by
  classical
  let P (p : Pt) := ∃ c ∈ G, dist p c < 1/8
  let D (p : Pt) := if h : P p then d (p - h.choose) else 0
  have near {p c : Pt} (hc : c ∈ G) (hpc : dist p c < 1/8) : D p = d (p-c) := by
    have h : P p := ⟨_, hc, hpc⟩
    have hsep := (dist_triangle h.choose p c).trans_lt
      (add_lt_add ((dist_comm _ _).trans_lt h.choose_spec.2) hpc)
    exact (dite_eq_left h).trans (by
      rw [half_sep (hG h.choose_spec.1) (hG hc) (hsep.trans (by norm_num))])
  have far {p : Pt} (hp : ¬ P p) : D =ᶠ[𝓝 p] fun _ ↦ 0 := by
    refine eventually_of_mem (Metric.ball_mem_nhds p (show 0 < (1:ℝ)/16 by norm_num)) ?_
    intro q hq
    by_cases h : P q
    · obtain ⟨c, hc, hqc⟩ := h
      apply (near hc hqc).trans
      apply supp
      rw [← dist_eq_norm]
      exact le_of_not_gt fun h' ↦ hp ⟨c, hc, (dist_triangle p q c).trans_lt
        ((add_lt_add ((dist_comm _ _).trans_lt (Metric.mem_ball.mp hq)) h').trans_le
          (by norm_num))⟩
    · exact dite_eq_right h
  have smD : ContDiff ℝ ∞ D := by
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    by_cases h : P p
    · obtain ⟨c, hc, hpc⟩ := h
      exact (sm.comp (contDiff_id.sub (contDiff_const (c := c)))).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hpc))
          (fun _ ↦ near hc))
    · exact contDiffAt_const.congr_of_eventuallyEq (far h)
  refine ⟨D, smD, ?_, ?_, near, fun h ↦ far (by rintro ⟨c, hc, hpc⟩; exact h c hc hpc)⟩
  · intro p
    by_cases h : P p
    · obtain ⟨c, hc, hpc⟩ := h
      rw [near hc hpc, near (G.neg_mem hc) ((dist_neg_neg ..).trans_lt hpc),
        neg_sub_neg, ← neg_sub p, odd]
    · have hn : ¬ P (-p) := by
        rintro ⟨c, hc, hpc⟩
        exact h ⟨-c, G.neg_mem hc, by rw [← dist_neg_neg, neg_neg]; exact hpc⟩
      rw [(far h).eq_of_nhds, (far hn).eq_of_nhds, neg_zero]
  · intro p l hl
    by_cases h : P p
    · obtain ⟨c, hc, hpc⟩ := h
      rw [near hc hpc, near (G.add_mem hc hl) ((dist_add_right ..).trans_lt hpc),
        add_sub_add_right_eq_sub]
    · have hn : ¬ P (p+l) := by
        rintro ⟨c, hc, hpc⟩
        exact h ⟨c-l, G.sub_mem hc hl, by rw [← dist_add_right _ _ l, sub_add_cancel]; exact hpc⟩
      exact (far hn).eq_of_nhds.trans (far h).eq_of_nhds.symm

lemma Replica.jet {G : AddSubgroup Pt} {d D : Pt → E} (h : Replica G d D) (p : Pt) :
    D p = 0 ∧ fderiv ℝ D p = 0 ∨ ∃ c ∈ G, dist p c < 1/8 ∧
      D p = d (p-c) ∧ fderiv ℝ D p = fderiv ℝ d (p-c) := by
  by_cases hp : ∃ c ∈ G, dist p c < 1/8
  · obtain ⟨c, hc, hpc⟩ := hp
    have he : D =ᶠ[𝓝 p] fun q ↦ d (q-c) :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hpc))
        (fun _ ↦ h.near hc)
    exact .inr ⟨c, hc, hpc, he.eq_of_nhds, he.fderiv_eq.trans (fderiv_comp_sub c)⟩
  · have he := h.far (p := p) (fun c hc hpc ↦ hp ⟨c, hc, hpc⟩)
    exact .inl ⟨he.eq_of_nhds, he.fderiv_eq.trans (fderiv_const_apply _)⟩

def bump (x : ℝ) := Real.smoothTransition (2 * (1 - x^2))

lemma bump_sm : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

lemma bump_nonneg (x : ℝ) : 0 ≤ bump x := Real.smoothTransition.nonneg _

lemma bump_le (x : ℝ) : bump x ≤ 1 := Real.smoothTransition.le_one _

lemma bump_neg (x : ℝ) : bump (-x) = bump x := by rw [bump, bump, neg_sq]

lemma bump_one {x : ℝ} (hx : |x| ≤ 1/2) : bump x = 1 := by
  have h : x^2 ≤ (1/2 : ℝ)^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  exact Real.smoothTransition.one_of_one_le (by linarith only [h])

lemma bump_zero {x : ℝ} (hx : 1 ≤ |x|) : bump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (sub_nonpos.mpr ((one_le_sq_iff_one_le_abs x).mpr hx)))

def mask (p : Pt) := bump p.1 * bump p.2

lemma mask_sm : ContDiff ℝ ∞ mask :=
  (bump_sm.comp contDiff_fst).mul (bump_sm.comp contDiff_snd)

lemma mask_nonneg (p : Pt) : 0 ≤ mask p := mul_nonneg (bump_nonneg _) (bump_nonneg _)

lemma mask_le (p : Pt) : mask p ≤ 1 :=
  (mul_le_of_le_one_left (bump_nonneg _) (bump_le _)).trans (bump_le _)

lemma mask_neg (p : Pt) : mask (-p) = mask p := congrArg₂ (· * ·) (bump_neg _) (bump_neg _)

lemma mask_one {p : Pt} (hp : ‖p‖ ≤ 1/2) : mask p = 1 := by
  rw [mask, bump_one ((fst_bound p).trans hp), bump_one ((snd_bound p).trans hp), one_mul]

lemma mask_zero {p : Pt} (hp : 1 ≤ ‖p‖) : mask p = 0 := by
  change 1 ≤ max |p.1| |p.2| at hp
  rcases le_max_iff.mp hp with h | h
  · rw [mask, bump_zero h, zero_mul]
  · rw [mask, bump_zero h, mul_zero]

end Periodize

section Calculus
open Function
/-!
Conveniences for regular points and global diffeomorphisms (always real
Banach spaces here). Keeping raw functions as the main data.
-/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Regular (n : ℕ∞ω) (f : E → F) (x : E) : Prop where
  pos : n ≠ 0
  smooth : ContDiffAt ℝ n f x
  invertible : (fderiv ℝ f x).IsInvertible

namespace Regular

variable {n : ℕ∞ω} {f : E → F} {x : E}

lemma congr {f₁ : E → F} (hf : Regular n f x) (he : f₁ =ᶠ[𝓝 x] f) : Regular n f₁ x :=
  ⟨hf.pos, hf.smooth.congr_of_eventuallyEq he, by rw [he.fderiv_eq]; exact hf.invertible⟩

lemma cont (hf : Regular n f x) : ContinuousAt f x := hf.smooth.continuousAt

lemma diff (hf : Regular n f x) : DifferentiableAt ℝ f x :=
  hf.smooth.differentiableAt hf.pos

lemma comp {g : F → G} (hg : Regular n g (f x)) (hf : Regular n f x) :
    Regular n (g ∘ f) x :=
  ⟨hf.pos, hg.smooth.comp x hf.smooth, by
    rw [fderiv_comp x hg.diff hf.diff]
    exact hg.invertible.comp hf.invertible⟩

lemma to_one (hf : Regular ∞ f x) : Regular 1 f x :=
  ⟨one_ne_zero, hf.smooth.of_le (by simp), hf.invertible⟩

lemma strict (hf : Regular n f x) :
    ∃ L : E ≃L[ℝ] F, HasStrictFDerivAt f (L : E →L[ℝ] F) x := by
  obtain ⟨L, hL⟩ := hf.invertible
  exact ⟨L, by rw [hL]; exact hf.smooth.hasStrictFDerivAt hf.pos⟩

variable [CompleteSpace E]

lemma map_nhds (hf : Regular n f x) : map f (𝓝 x) = 𝓝 (f x) :=
  let ⟨_, h⟩ := hf.strict; h.map_nhds_eq_of_equiv

lemma inverse (hf : Regular n f x) :
    ∃ g : F → E, Regular n g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  obtain ⟨L, hL⟩ := hf.strict
  exact ⟨_, ⟨hf.pos, hf.smooth.to_localInverse hL.hasFDerivAt hf.pos,
      L.symm, hL.to_localInverse.hasFDerivAt.fderiv.symm⟩,
    hL.eventually_left_inverse.self_of_nhds, hL.eventually_left_inverse,
    hL.eventually_right_inverse⟩

lemma cancel {g : F → G} (hf : Regular n f x) (hg : Regular n (g ∘ f) x) : Regular n g (f x) := by
  obtain ⟨j, hj, h, _, hr⟩ := hf.inverse
  exact (Regular.comp (by rw [h]; exact hg) hj (g := g ∘ f)).congr
    (hr.mono fun _ hz ↦ congrArg g hz.symm)

end Regular

structure Good (f : E → F) : Prop where
  regular : ∀ x, Regular ∞ f x
  bij : Bijective f

namespace Good

variable {f : E → F}

lemma comp {g : F → G} (hg : Good g) (hf : Good f) : Good (g ∘ f) :=
  ⟨fun x ↦ (hg.regular _).comp (hf.regular x), hg.bij.comp hf.bij⟩

lemma inj (hf : Good f) : Injective f := hf.bij.1
lemma surj (hf : Good f) : Surjective f := hf.bij.2

lemma left (hf : Good f) (x : E) : invFun f (f x) = x := leftInverse_invFun hf.inj x

lemma right (hf : Good f) (y : F) : f (invFun f y) = y :=
  rightInverse_invFun hf.surj y

lemma smooth (hf : Good f) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (hf.regular x).smooth

lemma cle (L : E ≃L[ℝ] F) : Good (fun x ↦ L x) :=
  ⟨fun _ ↦ ⟨by simp, L.contDiff.contDiffAt, L, L.hasFDerivAt.fderiv.symm⟩, L.bijective⟩

lemma identity : Good (id : E → E) := cle (.refl ℝ E)

lemma inverse [CompleteSpace E] (hf : Good f) : Good (invFun f) := by
  refine ⟨fun y ↦ ?_, ⟨LeftInverse.injective hf.right, RightInverse.surjective hf.left⟩⟩
  obtain ⟨x, rfl⟩ := hf.surj y
  exact (hf.regular x).cancel
    ((identity.regular x).congr (Eventually.of_forall hf.left))

lemma shift (a : E) : Good (fun x ↦ x + a) :=
  ⟨fun x ↦ ⟨by simp, contDiffAt_id.add contDiffAt_const, .refl ℝ E,
    ((hasFDerivAt_id x).add_const a).fderiv.symm⟩, (Equiv.addRight a).bijective⟩

lemma scale {a : ℝ} (ha : a ≠ 0) : Good (fun x : E ↦ a • x) :=
  cle (Units.mk0 a ha • .refl ℝ E)

end Good

open scoped NNReal

lemma good_small (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : E → E, ContDiff ℝ ∞ d → (∀ x, ‖fderiv ℝ d x‖ ≤ ε) →
      Good (fun x ↦ x + d x) := by
  let L := ContinuousLinearEquiv.refl ℝ E
  let L' : E →L[ℝ] E := L
  have hopen : IsOpen {A : E →L[ℝ] E | A.IsInvertible} := ContinuousLinearEquiv.isOpen
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds (x := L') ⟨L, rfl⟩)
  obtain ⟨c, hc, h⟩ := exists_between (lt_min hr (show (0:ℝ) < 1 from one_pos))
  obtain ⟨hcr, hc1⟩ := lt_min_iff.mp h
  refine ⟨c, hc, fun d hd hbound ↦ ?_⟩
  let f (x : E) := x + d x
  have fd (x : E) : HasFDerivAt f (L' + fderiv ℝ d x) x :=
    (hasFDerivAt_id x).add (hd.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have bd (x : E) : ‖L' + fderiv ℝ d x - L'‖ ≤ c := by
    rw [add_sub_cancel_left]; exact hbound x
  refine ⟨fun x ↦ ⟨by simp, contDiffAt_id.add hd.contDiffAt, ?_⟩, ?_⟩
  · change (fderiv ℝ f x).IsInvertible
    apply hb
    rw [Metric.mem_ball, dist_eq_norm, (fd x).fderiv]
    exact (bd x).trans_lt hcr
  · have ha : ApproximatesLinearOn f (L : E →L[ℝ] E) univ ⟨c, hc.le⟩ :=
      fun _ hx _ hy ↦ convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun x _ ↦ (fd x).hasFDerivWithinAt) (fun x _ ↦ bd x) hy hx
    refine (ha.toHomeomorph f (.inr ?_)).bijective
    change (⟨c, _⟩ : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    simp
    exact hc1

/-- Compactness to uniformize a parameter. -/
lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {s : Set Y} (hs : IsCompact s) {P : X → Y → Prop}
    (h : ∀ y ∈ s, ∀ᶠ z : X × Y in 𝓝 (x, y), P z.1 z.2) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ s, P a y := by
  have sub : {x} ×ˢ s ⊆ interior {z | P z.1 z.2} := by
    rintro ⟨a, y⟩ ⟨(rfl : a = x), hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨u, v, hu, _, hx, hs', huv⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior sub
  exact eventually_of_mem (hu.mem_nhds (hx rfl)) fun a ha y hy ↦
    show (a, y) ∈ {z | P z.1 z.2} from interior_subset (huv ⟨ha, hs' hy⟩)

end Calculus

end Basics

section Cover
/-!
## Cover and quotient dynamics interfaces

`Projects` is the interface for the projection realizing torus/± as a sphere. Removing the
image of zero (the pole) leaves a complex plane. The projection has a
regular local inverse except at remaining corners. In a neighborhood of
those corners it is holomorphic.

`Cat` is the interface for the modified cat map on the cover plane
(the universal cover of the torus). `Plant` is the part that we keep
after quotienting: a periodic trapping region with two markers,
with hyperbolicity estimates there.

`Seed` is the interface after quotienting; we retain the effective dynamics
on the cover of the trapping region, and knowledge of non-entrants.
It is designed to persist through our isotopy construction.
-/

def cx : Pt ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

structure Projects (q : Pt → ℂ) : Prop where
  even : ∀ p, q (-p) = q p
  shift : ∀ p, ∀ l ∈ grid, q (p+l) = q p
  surj : ∀ z, ∃ p, p ∉ grid ∧ q p = z
  fiber : ∀ {p v}, p ∉ grid → v ∉ grid → q p = q v → v-p ∈ grid ∨ v+p ∈ grid
  map_nhds : ∀ {p}, p ∉ grid → map q (𝓝 p) = 𝓝 (q p)
  regular : ∀ {p}, p ∉ half → Regular ∞ q p
  corner : ∀ {p}, p ∈ half → p ∉ grid → AnalyticAt ℂ (q ∘ cx.symm) (cx p)
  pole : ∀ᶠ p in 𝓝 (0:Pt), q p = ((cx p)^2)⁻¹

lemma regular_of_analytic {g : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ g z) (hd : deriv g z ≠ 0) :
    Regular ∞ g z := by
  let L := Units.mk0 _ hd • ContinuousLinearEquiv.refl ℂ ℂ
  refine ⟨by simp, ha.contDiffAt.restrict_scalars ℝ, L.restrictScalars ℝ, ?_⟩
  rw [(ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact ContinuousLinearMap.ext fun v ↦ mul_comm (deriv g z) v

def nonentrants {X : Type} (H : X → X) (U : Set X) : Set X :=
  {x | ∀ n : ℕ, H^[n] x ∉ U}

def Repeats (S : Set Pt) : Prop := ∀ l ∈ grid, MapsTo (· + l) S S

def Repeated {X : Type} (f : Pt → X) : Prop := ∀ p, ∀ l ∈ grid, f (p+l) = f p

structure Plant (S : Set Pt) (F : Pt → Pt) : Prop where
  opened : IsOpen S
  repeats : Repeats S
  lanes : HasLanes S
  marker₁ : marker 50 ⊆ S
  marker₂ : marker 150 ⊆ S
  good : Good F
  translate : ∀ p, ∀ l ∈ grid, F (p+l) = F p + A l
  trapped : MapsTo F (closure S) S
  horiz : ∀ p, (F p).1 = beta * p.1
  vert : ∀ p, |(F p).2 - r * p.2| ≤ 1/20
  slopes : ∀ p ∈ S, ‖fderiv ℝ F p - A‖ ≤ 1/20

structure Cat (S : Set Pt) (F : Pt → Pt) : Prop extends Plant S F where
  odd : ∀ p, F (-p) = -F p
  source : ∀ c ∈ half, ∀ᶠ u in 𝓝 (0:Pt), F (c+u) = A c + beta • u
  avoids : ∀ p ∈ closure S, p ∉ half
  outside : ∀ p ∈ nonentrants F S, p ∈ half

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Expands (H : E → E) (x : E) : Prop :=
  H x = x ∧ ∃ a : ℝ, 4 ≤ a ∧ HasFDerivAt H (a • ContinuousLinearMap.id ℝ E) x

structure Seed (S : Set Pt) (F : Pt → Pt) (Q : Pt → E) (G : E → E) : Prop
    extends Plant S F where
  repeated : Repeated Q
  regularQ : ∀ p ∈ closure S, Regular ∞ Q p
  distinct : ∀ p ∈ marker 50, ∀ v ∈ marker 150, Q p ≠ Q v
  goodG : Good G
  semiconj : ∀ p ∈ closure S, G (Q p) = Q (F p)
  finite : (nonentrants G (Q '' S)).Finite
  expands : ∀ z ∈ nonentrants G (Q '' S), Expands G z

/-- Scalar factor outside. -/
def shrink : ℝ := r^2

lemma shrink_pos : 0 < shrink := pow_pos r_pos 2

lemma shrink_lt : shrink < 1/100 :=
  lt_trans (pow_lt_pow_left₀ r_lt r_pos.le (by decide : 2 ≠ 0)) (by norm_num)

variable {S : Set Pt}

lemma Repeats.closure (h : Repeats S) : Repeats (closure S) :=
  fun l hl ↦ (h l hl).closure (continuous_id.add continuous_const)

lemma Repeats.reduce (h : Repeats S) {p : Pt} (hp : p ∈ S) :
    ∃ v ∈ cell ∩ S, ∃ l ∈ grid, v+l = p := by
  obtain ⟨v, hv, l, hl, rfl⟩ := Plykin.reduce p
  exact ⟨v, ⟨hv, (add_neg_cancel_right v l) ▸ h (-l) (grid.neg_mem hl) hp⟩, l, hl, rfl⟩

lemma Repeated.compact_image {X : Type} [TopologicalSpace X] {f : Pt → X}
    (hf : Repeated f) (hs : Repeats S) (hc : IsClosed S) (h : ContinuousOn f S) :
    IsCompact (f '' S) := by
  have he : f '' (cell ∩ S) = f '' S := by
    apply Subset.antisymm (image_mono inter_subset_right)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, hv, l, hl, rfl⟩ := hs.reduce hp
    exact ⟨v, hv, (hf v l hl).symm⟩
  rw [← he]
  exact (compact_cell.inter_right hc).image_of_continuousOn (h.mono inter_subset_right)

lemma marker_compact (d : ℝ) : IsCompact (marker d) := isCompact_Icc.prod isCompact_Icc

variable {F : Pt → Pt} {Q : Pt → E} {G : E → E}

lemma Plant.nonempty (h : Plant S F) : S.Nonempty :=
  (show (marker 50).Nonempty from ⟨(0, -50),
    show (0:ℝ) ∈ Icc (-2) 2 from ⟨by norm_num, by norm_num⟩,
    show (-50:ℝ) ∈ Icc (-50-4) (-50+4) from ⟨by norm_num, by norm_num⟩⟩).mono h.marker₁

lemma Seed.image_open (h : Seed S F Q G) {U : Set Pt} (hu : IsOpen U) (hs : U ⊆ S) :
    IsOpen (Q '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← (h.regularQ p (subset_closure (hs hp))).map_nhds]
  exact image_mem_map (hu.mem_nhds hp)

lemma Seed.continuousOn (h : Seed S F Q G) : ContinuousOn Q (closure S) :=
  fun p hp ↦ (h.regularQ p hp).cont.continuousWithinAt

lemma Seed.image_compact (h : Seed S F Q G) : IsCompact (Q '' closure S) :=
  h.repeated.compact_image h.repeats.closure isClosed_closure h.continuousOn

lemma Seed.maps (h : Seed S F Q G) : MapsTo G (Q '' closure S) (Q '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨F p, h.trapped hp, (h.semiconj p hp).symm⟩

end Cover

section Disk
open SmoothBranching
/-!
## Nominal seed on disk
-/

abbrev DiskPt := V 2

/-- The geometric properties we arrange at zero tolerance. -/
structure Ready (S : Set Pt) (F : Pt → Pt) (Q : Pt → DiskPt) (t : Turn DiskPt) : Prop
    extends Seed S F Q t.go where
  inside : ∀ p ∈ closure S, Q p ∈ disk
  inward : ∀ x ∈ disk, rad (t.go x) ≤ 1/4
  gap : ∀ p ∈ marker 50, ∀ v ∈ marker 150, 1 ≤ t.cost (Q v) - t.cost (Q p)

end Disk

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plykin

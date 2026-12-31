module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Sol
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Comparison, height barriers and the timelike anchor

See `Sol.lean` for the setup.

* Comparison is by the classical maximum principle for the scalar Hamilton--Jacobi
  equation, using that the RHS is independent of gradient on the outer collar.
* To trap the height, compare to the anchor by ODE, then compare to constant barriers
  by (a variant of) the HJ comparison. The lower barrier is allowed to fail near
  the anchor: the graph lies above that barrier there thanks to the slope bound.

This supplies `Comparison` unconditionally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {s r t : ℝ}

/-! ### Maximum principle -/

private lemma deriv_nonneg {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d t)
    (ht : t ∈ Ioc s r) (hm : IsMaxOn f (Icc s r) t) : 0 ≤ d := by
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT ht.1] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos
    (sub_nonpos.mpr (hm ⟨hy.1.le, hy.2.le.trans ht.2⟩)) (sub_nonpos.mpr hy.2.le)

/-- Maximum principle: check differential inequality only at positive spatial maxima. -/
private lemma nonpos {X : Type*} [TopologicalSpace X] {D : Set X} (comp : IsCompact D)
    {f : ℝ × X → ℝ} (hc : ContinuousOn f (Icc s r ×ˢ D))
    (init : ∀ x ∈ D, f (s, x) ≤ 0) (L : ℝ)
    (diff : ∀ t ∈ Icc s r, ∀ x ∈ D, IsMaxOn (fun y => f (t, y)) D x → 0 < f (t, x) →
      ∃ d, HasDerivAt (fun a => f (a, x)) d t ∧ d < L * f (t, x))
    (p : ℝ × X) (hp : p ∈ Icc s r ×ˢ D) : f p ≤ 0 := by
  by_contra! h
  let w := fun q => Real.exp (-L * q.1) * f q
  have cw : ContinuousOn w (Icc s r ×ˢ D) :=
    ((continuous_const.mul continuous_fst).rexp.continuousOn).mul hc
  obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, m⟩ :=
    (isCompact_Icc.prod comp).exists_isMaxOn ⟨p, hp⟩ cw
  have posw : 0 < w p := mul_pos (Real.exp_pos _) h
  have pos : 0 < f (t, x) :=
    pos_of_mul_pos_right (posw.trans_le (m hp)) (Real.exp_pos _).le
  have lt : s < t := lt_of_le_of_ne ht.1 fun eq => pos.not_ge (eq ▸ init x hx)
  have mx : IsMaxOn (fun y => f (t, y)) D x := fun y hy =>
    (mul_le_mul_iff_right₀ (Real.exp_pos (-L * t))).mp (m (a := (t, y)) ⟨ht, hy⟩)
  obtain ⟨d, hd, bd⟩ := diff t ht x hx mx pos
  have nn := deriv_nonneg (((hasDerivAt_id' t).const_mul (-L)).exp.mul hd)
    (show t ∈ Ioc s r from ⟨lt, ht.2⟩) (fun a ha => m (a := (a, x)) ⟨ha, hx⟩)
  rw [mul_one, mul_assoc, ← mul_add, neg_mul L (f (t, x)), neg_add_eq_sub] at nn
  exact (mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr bd)).not_ge nn

private lemma pair_lip {A B : Type*} [TopologicalSpace A] [PseudoMetricSpace B]
    {D : Set A} (comp : IsCompact D) {f g : A → B}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D) {h : B → ℝ} (hh : LocallyLipschitz h) :
    ∃ L : ℝ, ∀ x ∈ D, h (f x) - h (g x) ≤ L * dist (f x) (g x) := by
  obtain ⟨L, lip⟩ := hh.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((comp.image_of_continuousOn hf).union (comp.image_of_continuousOn hg))
  refine ⟨L, fun x hx => (le_abs_self _).trans ?_⟩
  rw [← Real.dist_eq]
  exact lip.dist_le_mul _ (Or.inl (mem_image_of_mem _ hx)) _ (Or.inr (mem_image_of_mem _ hx))

private lemma tuple_dist {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (t : ℝ) (x : A) (p : B) {z y : ℝ} (h : 0 < z - y) :
    dist (t, x, z, p) (t, x, y, p) = z - y := by
  rw [Prod.dist_eq, Prod.dist_eq (x := (x, z, p)), Prod.dist_eq (x := (z, p)),
      dist_self, dist_self, dist_self]
  change max 0 (max 0 (max (dist z y) 0)) = _
  rw [Real.dist_eq, abs_of_pos h, max_eq_left h.le, max_eq_right h.le, max_eq_right h.le]

/-! ### HJ comparison

Use Lipschitz regularity of the Hamiltonian on a compact set containing the first graph
and the graph with second solution height, first solution gradient. At a
spatial maximum of the difference the gradients agree (or we are in the outer collar).
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {τ : ℝ} {H : ℝ × E × ℝ × (E →L[ℝ] ℝ) → ℝ}
variable {u v : ℝ × E → ℝ × (E →L[ℝ] ℝ)}

private lemma change_gradient (reg : Reg τ H)
    {D : Set E} (dom : ∀ x : E, ‖x‖ < 8 → D ∈ 𝓝 x)
    {x : E} (lu : LegendrianAt τ (fun y => u (t, y)) x)
    (lv : LegendrianAt τ (fun y => v (t, y)) x)
    (mx : IsMaxOn (fun y => (u (t, y)).1 - (v (t, y)).1) D x) (z : ℝ) :
    H (t, x, z, (u (t, x)).2) = H (t, x, z, (v (t, x)).2) := by
  rcases lt_or_ge ‖x‖ 8 with h | h
  · have zero := (mx.isLocalMax (dom x h)).hasFDerivAt_eq_zero (HasFDerivAt.sub lu lv)
    rw [(smul_right_inj (inv_ne_zero reg.pos.ne')).mp (sub_eq_zero.mp zero)]
  · exact (reg.outer t x h _ _).trans (reg.outer t x h _ _).symm

private lemma rhs_bound {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K : Set (ℝ × A)} (comp : IsCompact K)
    {f g : ℝ × A → ℝ × B} (cf : ContinuousOn f K) (cg : ContinuousOn g K)
    {h : ℝ × A × ℝ × B → ℝ} (hh : LocallyLipschitz h) :
    ∃ L : ℝ, ∀ t x, (t, x) ∈ K → 0 < (f (t, x)).1 - (g (t, x)).1 →
      h (t, x, f (t, x)) - h (t, x, (g (t, x)).1, (f (t, x)).2) <
      L * ((f (t, x)).1 - (g (t, x)).1) := by
  obtain ⟨L, lip⟩ := pair_lip comp
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk cf))
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk (cg.fst.prodMk cf.snd))) hh
  refine ⟨L + 1, fun t x hx pos => (lip (t, x) hx).trans_lt ?_⟩
  rw [show dist (t, x, f (t, x)) (t, x, (g (t, x)).1, (f (t, x)).2) =
      (f (t, x)).1 - (g (t, x)).1 from tuple_dist t x (f (t, x)).2 pos]
  exact mul_lt_mul_of_pos_right (lt_add_one _) pos

omit [NormedSpace ℝ E] in
private lemma compact_domain [ProperSpace E] (x : E) (hx : ‖x‖ < 10) :
    ∃ D : Set E, IsCompact D ∧ x ∈ D ∧ (∀ y ∈ D, ‖y‖ < 10) ∧
      (∀ y : E, ‖y‖ < 8 → D ∈ 𝓝 y) := by
  let R := max ‖x‖ 8
  refine ⟨{y | ‖y‖ ≤ R}, ?_, le_max_left ‖x‖ 8,
    fun y hy => lt_of_le_of_lt hy (max_lt hx (by norm_num)), ?_⟩
  · simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : E) R
  · exact fun y hy => continuous_norm.continuousAt
      (Iic_mem_nhds (hy.trans_le (le_max_right ..)))

private lemma compare_aux [ProperSpace E] (reg : Reg τ H)
    (cu : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → ContinuousAt u (t, x))
    (cv : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → ContinuousAt v (t, x))
    (init : ∀ x, ‖x‖ < 10 → (u (s, x)).1 ≤ (v (s, x)).1)
    (test : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → (v (t, x)).1 < (u (t, x)).1 →
      LegendrianAt τ (fun y => u (t, y)) x ∧ LegendrianAt τ (fun y => v (t, y)) x ∧
      ∃ d ≤ H (t, x, u (t, x)) - H (t, x, v (t, x)),
        HasDerivAt (fun t => (u (t, x)).1 - (v (t, x)).1) d t)
    (t : ℝ) (ht : t ∈ Icc s r) (x : E) (hx : ‖x‖ < 10) :
    (u (t, x)).1 ≤ (v (t, x)).1 := by
  obtain ⟨D, comp, mem, sub, dom⟩ := compact_domain x hx
  have hu : ContinuousOn u (Icc s r ×ˢ D) :=
    fun _ hp => (cu _ hp.1 _ (sub _ hp.2)).continuousWithinAt
  have hv : ContinuousOn v (Icc s r ×ˢ D) :=
    fun _ hp => (cv _ hp.1 _ (sub _ hp.2)).continuousWithinAt
  obtain ⟨L, lip⟩ := rhs_bound (isCompact_Icc.prod comp) hu hv reg.cd.locallyLipschitz
  apply sub_nonpos.mp
  refine nonpos comp (hu.fst.sub hv.fst)
    (fun y hy => sub_nonpos.mpr (init y (sub y hy))) L ?_ (t, x) ⟨ht, mem⟩
  intro t ht x hx mx pos
  obtain ⟨lu, lv, d, bd, der⟩ := test t ht x (sub x hx) (sub_pos.mp pos)
  have gap := lip t x ⟨ht, hx⟩ pos
  rw [change_gradient reg dom lu lv mx (v (t, x)).1] at gap
  exact ⟨d, der, bd.trans_lt gap⟩

private lemma compare_sol [ProperSpace E]
    (hu : Sol τ H u (Icc s r)) (hv : Sol τ H v (Icc s r)) (reg : Reg τ H)
    (init : ∀ x, ‖x‖ < 10 → (u (s, x)).1 ≤ (v (s, x)).1) :
    ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → (u (t, x)).1 ≤ (v (t, x)).1 := by
  apply compare_aux reg hu.cts hv.cts init
  intro t ht x hx _
  have a := hu.sol t ht x hx
  have b := hv.sol t ht x hx
  exact ⟨a.legendrian, b.legendrian, _, le_rfl, a.time.sub b.time⟩

/-! ### Anchor comparison -/

private lemma fence {f g : ℝ → ℝ} (init : f s ≤ g s)
    (test : ∀ t ∈ Icc s r, ∃ f' g', ContinuousAt f t ∧ ContinuousAt g t ∧
      HasDerivWithinAt f f' (Ici t) t ∧ HasDerivWithinAt g g' (Ici t) t ∧
      (f t = g t → f' < g'))
    (t : ℝ) (ht : t ∈ Icc s r) : f t ≤ g t := by
  choose! f' g' h using test
  exact image_le_of_deriv_right_lt_deriv_boundary'
    (fun t ht => (h t ht).1.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).2.2.1)
    init
    (fun t ht => (h t ht).2.1.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).2.2.2.1)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).2.2.2.2) ht

variable {a : ℝ → E × ℝ} {K : ℝ}

private lemma above
    (hu : Sol τ H u (Icc s r)) (b : Barriers τ H (Icc s r) K a)
    (slope : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → ‖(u (t, x)).2‖ ≤ τ * K)
    (init : (a s).2 ≤ (u (s, (a s).1)).1) :
    ∀ t ∈ Icc s r, (a t).2 ≤ (u (t, (a t).1)).1 := by
  apply fence init
  intro t ht
  obtain ⟨cts, v, der, lt⟩ := b.path t ht
  have dx : HasDerivWithinAt (fun t => (a t).1) v.1 (Ici t) t :=
    hasFDerivAt_fst.comp_hasDerivWithinAt (f := a) t der
  have dz : HasDerivWithinAt (fun t => (a t).2) v.2 (Ici t) t :=
    hasFDerivAt_snd.comp_hasDerivWithinAt (f := a) t der
  have hx : ‖(a t).1‖ < 10 := (b.angle t ht).trans (by norm_num)
  have c := ((hu.cts t ht _ hx).comp (f := fun t => (t, (a t).1))
    (continuousAt_id.prodMk cts.fst)).fst
  refine ⟨_, _, cts.snd, c, dz, (hu.sol t ht _ hx).alongWithin dx, fun eq => ?_⟩
  have bound := lt _ (slope t ht _ hx)
  rwa [eq] at bound

/-! ### Trapping -/

private lemma slope_estimate (hu : Sol τ H u (Icc s r)) (pos : 0 < τ)
    (slope : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → ‖(u (t, x)).2‖ ≤ τ * K)
    (ht : t ∈ Icc s r) (x y : E) (hx : ‖x‖ < 10) (hy : ‖y‖ < 10) :
    |(u (t, x)).1 - (u (t, y)).1| ≤ K * ‖x - y‖ := by
  have ball : Convex ℝ {z : E | ‖z‖ < 10} := by
    simpa only [Metric.ball, dist_zero_right] using convex_ball (0 : E) 10
  refine ball.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => (u (t, z)).1) (f' := fun z => τ⁻¹ • (u (t, z)).2)
    (fun z hz => HasFDerivAt.hasFDerivWithinAt (hu.sol t ht z hz).legendrian)
    ?_ hy hx
  intro z hz
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr pos.le), inv_mul_le_iff₀ pos]
  exact slope t ht z hz

private lemma sep {za ua ux d : ℝ} (height : |za| ≤ 1 / 3) (ha : za ≤ ua)
    (slope : |ux - ua| ≤ d) (lo : ux < -1) : 1 / 3 ≤ d := by
  linarith only [(abs_le.mp height).1.trans ha, (abs_le.mp slope).1, lo]

private lemma legend_const (τ z : ℝ) (x : E) :
    LegendrianAt τ (fun _ => (z, 0)) x := by
  unfold LegendrianAt
  rw [smul_zero]
  exact hasFDerivAt_const _ _

/-- Heights stay in the interval given inward pointing barriers.
The hypotheses need only hold at hypothetical violations. -/
public lemma Sol.boundA [ProperSpace E] (A : ℝ)
    (hu : Sol τ H u (Icc s r)) (reg : Reg τ H)
    (init : ∀ x, ‖x‖ < 10 → |(u (s, x)).1| ≤ A)
    (lo : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 →
      (u (t, x)).1 < -A → 0 ≤ H (t, x, -A, 0))
    (hi : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 →
      A < (u (t, x)).1 → H (t, x, A, 0) ≤ 0)
    (t : ℝ) (ht : t ∈ Icc s r) (x : E) (hx : ‖x‖ < 10) :
    |(u (t, x)).1| ≤ A := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine compare_aux (u := fun _ => (-A, 0)) reg
      (fun _ _ _ _ => continuousAt_const) hu.cts
      (fun x hx => (abs_le.mp (init x hx)).1) ?_ t ht x hx
    intro t ht x hx low
    have sol := hu.sol t ht x hx
    exact ⟨legend_const τ (-A) x, sol.legendrian, _,
      sub_le_sub (lo t ht x hx low) le_rfl, (hasDerivAt_const t (-A)).sub sol.time⟩
  · refine compare_aux (v := fun _ => (A, 0)) reg hu.cts
      (fun _ _ _ _ => continuousAt_const)
      (fun x hx => (abs_le.mp (init x hx)).2) ?_ t ht x hx
    intro t ht x hx high
    have sol := hu.sol t ht x hx
    exact ⟨sol.legendrian, legend_const τ A x, _,
      sub_le_sub le_rfl (hi t ht x hx high), sol.time.sub (hasDerivAt_const t A)⟩

public lemma Sol.bound [ProperSpace E]
    (hu : Sol τ H u (Icc s r)) (reg : Reg τ H)
    (init : ∀ x, ‖x‖ < 10 → |(u (s, x)).1| ≤ 1)
    (lo : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 →
      (u (t, x)).1 < -1 → 0 ≤ H (t, x, -1, 0))
    (hi : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 →
      1 < (u (t, x)).1 → H (t, x, 1, 0) ≤ 0)
    (t : ℝ) (ht : t ∈ Icc s r) (x : E) (hx : ‖x‖ < 10) :
    |(u (t, x)).1| ≤ 1 :=
  hu.boundA 1 reg init lo hi t ht x hx

private lemma trap [ProperSpace E]
    (hu : Sol τ H u (Icc s r)) (reg : Reg τ H) (b : Barriers τ H (Icc s r) K a)
    (slope : ∀ t ∈ Icc s r, ∀ x, ‖x‖ < 10 → ‖(u (t, x)).2‖ ≤ τ * K)
    (init : Box (a s) (fun x => u (s, x)))
    (t : ℝ) (ht : t ∈ Icc s r) :
    Box (a t) (fun x => u (t, x)) := by
  have aboveAll := above hu b slope init.above
  refine ⟨hu.bound reg init.bound ?_
    (fun t ht x hx _ => (b.upper t ht x hx).le) t ht, aboveAll t ht⟩
  intro t ht x hx low
  have slopeAt := slope_estimate hu reg.pos slope ht x (a t).1 hx
    ((b.angle t ht).trans (by norm_num))
  exact (b.lower t ht x hx (sep (b.height t ht) (aboveAll t ht) slopeAt low)).le

public section

/-- The comparison and trapping lemmas. -/
theorem comparison : Comparison where
  compare := compare_sol
  inv := trap

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.HJ.comparison

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

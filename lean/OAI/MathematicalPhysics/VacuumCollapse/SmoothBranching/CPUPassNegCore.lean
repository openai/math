module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Derivative estimates for implicitly defined centers (Ci)

Calculus for intensive quantities (inverses, slot amplitudes, etc.) in
chains whose length varies.

* A quantitative implicit jet bound in a variable Banach space. The
  variation in the space costs nothing: to reduce to the fixed-space
  theorem, embed into the ℓ∞ product.
* `Cage`: a non-concentration condition at a test radius. This gives
  nondegeneracy, uniqueness of roots in a halo, and (in finite dimension)
  existence.
* Using these in the CPU convention with a frequency allowance per
  derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

noncomputable section
open scoped FilterAll

section
namespace Ultra

open Filter Topology ContinuousLinearMap
open scoped FastInstances FastInstances.Normed

variable {b : Budget}
variable {E F : Hy Type}
  [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
  [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]

lemma VJet.id_center {x : Family E} {k : Hy ℕ} :
    VJet b k 1 (fun y => y - x) x := by
  have h : VJet b k 1 (fun y => y) (-x + x) := .id (by
    simp only [neg_add_cancel, norm_zero]; exact .zero)
  simpa only [← sub_eq_neg_add] using h.comp_add_left (-x)

/-- Fiber derivative (final variables at a pair). -/
def fderivFiber {X E F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X × E → F) (x : X) (y : E) : E →L[ℝ] F :=
  fderiv ℝ (fun z => f (x,z)) y

/-- Invertibility with the inverse bounded modulo the budget. -/
structure VUnit (b : Budget) (L : Family (E →L[ℝ] F)) : Prop where
  isInvertible : Ev L.IsInvertible
  bound : ‖L.inverse‖ ≲[b] 1

lemma VUnit.congr {L L' : Family (E →L[ℝ] F)}
    (h : VUnit b L) (e : Ev (L = L')) : VUnit b L' :=
  ⟨filter_all _ => ¡e ▸ ¡h.isInvertible,
    .trans (.of_ev_eq (filter_all _ => by rw [¡e])) h.bound⟩

private theorem retraction_aux {ι : Type} (E : ι → Type)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : NormedSpace ℝ M)
      (_ : CompleteSpace M) (p : ∀ i, M →L[ℝ] E i) (j : ∀ i, E i →L[ℝ] M),
      ∀ i, ‖p i‖ ≤ 1 ∧ ‖j i‖ ≤ 1 ∧ ∀ x, p i (j i x) = x := by
  classical
  refine ⟨lp E ⊤, inferInstance, inferInstance, inferInstance,
    lp.evalCLM ℝ E ⊤, lp.singleContinuousLinearMap ℝ E ⊤, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact opNorm_le_bound _ zero_le_one fun x =>
      (lp.norm_apply_le_norm ENNReal.top_ne_zero x i).trans (one_mul _).ge
  · exact opNorm_le_bound _ zero_le_one fun x =>
      (lp.norm_single ENNReal.zero_lt_top i x).le.trans (one_mul _).ge
  · exact lp.single_apply_self ⊤ i

private theorem retraction (E : Hy Type)
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], CompleteSpace E] :
    ∃ (M : Type) (_ : NormedAddCommGroup M) (_ : NormedSpace ℝ M)
      (_ : CompleteSpace M)
      (p : Family (M →L[ℝ] E)) (j : Family (E →L[ℝ] M)),
      ‖p‖ ≲[b] 1 ∧ ‖j‖ ≲[b] 1 ∧ Ev (∀ x, p (j x) = x) := by
  obtain ⟨M, _, _, _, p, j, h⟩ := retraction_aux (@E)
  exact ⟨M, inferInstance, inferInstance, inferInstance, p inferInstance, j inferInstance,
    .of_le (filter_all _ => norm_nonneg _) (filter_all i => (h i).1),
    .of_le (filter_all _ => norm_nonneg _) (filter_all i => (h i).2.1),
    filter_all i => (h i).2.2⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem VJet.implicit [CompleteSpace X] [∀ [UIdx], CompleteSpace E]
    {R : Family (X × E → F)} {x : Hy X} {g : Family (X → E)} {k : Hy ℕ}
    (h : VJet b k 1 R (x, g x)) (hk : Ev (1 ≤ k)) (hw : b.PowClosed k)
    (hd : VUnit b (fderivFiber R x (g x)))
    (hc : Ev (ContinuousAt g x))
    (hr : Ev (∀ᶠ z in 𝓝 x, R (z, g z) = 0)) :
    VJet b k 1 (fun z => g z - g x) x := by
  obtain ⟨M, _, _, _, p, j, hp, hj, e⟩ := retraction (b := b) E
  let a : Hy (X → M) := fun z => j (g z)
  let L : Family (F →L[ℝ] E) := (fderivFiber R x (g x)).inverse
  let proj : Family (X × M → X × E) := fun z => (z.1, p z.2)
  let d : Hy (X × M → M) := fun z => z.2 - a x
  let T : Hy (X × M → M) := fun z => d z + j (L (R (proj z)) - p (d z))
  have hT : VJet b k 1 T (x, a x) := by
    have idj : VJet b k 1 (fun z => z - (x, a x)) (x, a x) := .id_center
    have jd : VJet b k 1 d (x, a x) := idj.snd
    have jp : VJet b k 1 (fun z => proj z - proj (x, a x)) (x, a x) :=
      (idj.fst.prodMk (jd.map p hp)).congr (filter_all _ => Eventually.of_forall fun z =>
        Prod.ext rfl (map_sub p z.2 (a x)).symm)
    have hrp : VJet b k 1 R (proj (x, a x)) :=
      h.congr_point (filter_all _ => Prod.ext rfl ((¡e) (g x)).symm)
    exact jd.add ((((hrp.comp_centered jp hw).map L hd.bound).sub (jd.map p hp)).map j hj)
  have eq : Ev (fderiv ℝ T (x, a x) ∘L inr ℝ X M = ContinuousLinearMap.id ℝ M) := by
    filter_upwards [e, hk, h.cd, hT.cd, hd.isInvertible] with i e hk h hT hi
    have nz : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hk
    have dr : DifferentiableAt ℝ (fun y => R (x,y)) (g x) :=
      (h.differentiableAt nz).comp (g x) (hasFDerivAt_prodMk_right x (g x)).differentiableAt
    let D := fderivFiber R x (g x)
    have dr' : HasFDerivAt (fun y => R (x,y)) D (p (a x)) := by
      dsimp only [a]
      rw [e]
      exact dr.hasFDerivAt
    have dl : HasFDerivAt (fun y => L (R (proj (x,y)))) p (a x) := by
      have q := L.hasFDerivAt.comp (a x) (dr'.comp _ p.hasFDerivAt)
      rwa [← comp_assoc, show L ∘L D = _ from hi.inverse_comp_self, id_comp] at q
    have dd : HasFDerivAt (fun y => d (x,y)) (ContinuousLinearMap.id ℝ M) (a x) :=
      (hasFDerivAt_id _).sub_const _
    exact ((hT.differentiableAt nz).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x (a x))).unique
      (by simpa only [comp_id, sub_self, comp_zero, add_zero] using!
        dd.add (j.hasFDerivAt.comp (a x) (dl.sub (p.hasFDerivAt.comp _ dd))))
  have iu : UnitOn b (fderiv ℝ T (x, a x) ∘L inr ℝ X M) :=
    (UnitOn.of_near (A := ContinuousLinearMap.id ℝ M) ⟨.refl .., rfl⟩
      tendsto_const_nhds).congr (filter_all _ => (¡eq).symm)
  have ha : JetAt b k 1 (fun z => a z - a x) x := by
    refine hT.jetAt.implicit_hyper hk iu ?_ ?_ hw
    · exact filter_all _ => j.continuous.continuousAt.comp ¡hc
    · filter_upwards [e, hr] with i e hr
      filter_upwards [hr] with z hz
      simp only [T, d, proj, a, e, map_sub, hz, map_zero, zero_sub, add_neg_cancel]
  exact (ha.vJet.map p hp).congr (filter_all _ => Eventually.of_forall fun z => by
    simp only [a, map_sub, ¡e])

/-! ## Coercivity at a test radius -/

open Budget Metric

variable {f : Family (E → F)} {x y z : Family E}

lemma halo_vlip
    (hf : ∀ z : Family E, ‖z - x‖ ≺[b] 1 → VJet b 1 1 f z)
    (h : ‖y - x‖ ≺[b] 1) :
    ‖f y - f x‖ ≲[b] ‖y - x‖ := by
  have j (w : Family E) (hw : Ev (w ∈ closedBall x ‖y - x‖)) : VJet b 1 1 f w :=
    hf w ((Budget.Bound.norm_of_le (by simpa only [mem_closedBall, dist_eq_norm] using hw) .rfl).trans_strict h)
  obtain ⟨C, hC, _, hh⟩ := b.uniform (· ∈ closedBall x ‖y - x‖)
    (fun w => ‖fderiv ℝ f w‖) (fun _ => 1) fun w hw => (j w hw).fderiv.val
  simp only [abs_norm, abs_one, mul_one] at hh
  have hd : Ev (∀ w ∈ closedBall x ‖y - x‖, DifferentiableAt ℝ f w) :=
    ev_forall'.mpr fun w => ev_imp.mpr fun hw =>
      (j w hw).cd.mono fun hj => hj.differentiableAt (by simp)
  exact .norm_of_le (filter_all _ =>
    (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le ¡hd ¡hh
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_eq_norm ..).le))
    ((b.bound_one.mpr hC).mul_left .rfl)

lemma halo_remainder
    (hf : ∀ v : Family E, ‖v - z‖ ≺[b] 1 → VJet b 2 1 f v)
    (hx : ‖x - z‖ ≺[b] 1) (hy : ‖y - z‖ ≺[b] 1) (hn : Ev (‖x-y‖ ≠ 0)) :
    ‖f x - f y - fderiv ℝ f z (x - y)‖ ≺[b] ‖x - y‖ := by
  have wz (w : Family E) (hw : Ev (w ∈ closedBall y ‖x - y‖)) : ‖w - z‖ ≺[b] 1 :=
    ((Budget.Bound.norm_of_le (by simpa only [mem_closedBall, dist_eq_norm] using hw) .rfl).trans_strict
      (hx.norm_gap_trans hy.norm_gap_symm)).norm_gap_trans hy
  obtain ⟨C, hC, _, hh⟩ := b.uniform_little (· ∈ closedBall y ‖x - y‖)
    (fun w => ‖fderiv ℝ f w - fderiv ℝ f z‖) (fun _ => 1)
    fun w hw => ((halo_vlip (fun v hv => (hf v hv).fderiv) (wz w hw)).trans_strict (wz w hw)).little
  simp only [abs_norm, abs_one, mul_one] at hh
  have hd : Ev (∀ w ∈ closedBall y ‖x-y‖, HasFDerivAt f (fderiv ℝ f w) w) :=
    ev_forall'.mpr fun w => ev_imp.mpr fun hw =>
      (hf w (wz w hw)).cd.mono fun hj => (hj.differentiableAt (by simp)).hasFDerivAt
  have hc : C * ‖x-y‖ ≺[b] ‖x-y‖ := by simpa using hC.mul_bound .rfl hn
  refine Budget.Bound.trans_strict (.norm_of_le ?_ .rfl) hc
  exact filter_all _ => (convex_closedBall ..).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w h => ((¡hd) w h).hasFDerivWithinAt) ¡hh
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall.mpr (dist_eq_norm ..).le)

/-- Residual nonconcentration at test radius `d`. -/
structure Cage (b : Budget) (f : Family (E → F)) (x : Family E) (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺[b] 1
  seed : ‖f x‖ ≺[b] d
  shell (y : Family E) : Ev (‖y - x‖ = d) → d ≲[b] ‖f y‖
  smooth (y : Family E) : ‖y - x‖ ≺[b] 1 → VJet b 2 1 f y

namespace Cage

variable {d : Hy ℝ}

lemma deriv (h : Cage b f x d) (hz : ‖z - x‖ ≺[b] 1) (v : Family E) :
    ‖v‖ ≲[b] ‖fderiv ℝ f z v‖ := by
  by_contra q
  change ‖fderiv ℝ f z v‖ ≺[b] ‖v‖ at q
  let t : Hy ℝ := d / ‖v‖
  let w : Family E := x + t • v
  have ht : Ev (0 < t) := filter_all _ => div_pos ¡h.pos ((norm_nonneg _).lt_of_ne (¡q.nz).symm)
  have eq : Ev (‖w - x‖ = d) := filter_all _ => by
    simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ¡ht, t,
      div_mul_cancel₀ _ ¡q.nz]
  have hw : ‖w - z‖ ≺[b] 1 :=
    ((Budget.Bound.of_ev_eq eq).trans_strict h.tiny).norm_gap_trans hz.norm_gap_symm
  have rem := (halo_remainder (fun u hu => h.smooth u (hu.norm_gap_trans hz)) hw
    hz.norm_gap_symm (filter_all _ => ¡eq ▸ ¡h.seed.nz)).trans_bound (.of_ev_eq eq)
  have lin : ‖fderiv ℝ f z (w - x)‖ ≺[b] d := by
    refine Budget.Bound.trans_strict (.of_ev_eq ?_)
      ((q.mul_bound .rfl (ht.mono fun h => h.ne')).trans_bound (.of_ev_eq ?_))
    · exact filter_all _ => by
        simp only [w, add_sub_cancel_left, map_smul, norm_smul,
          Real.norm_eq_abs, abs_of_pos ¡ht, mul_comm]
    · exact filter_all _ => (mul_comm ..).trans (div_mul_cancel₀ _ ¡q.nz)
  have small : ‖f w‖ ≺[b] d := by
    simpa only [sub_add_cancel] using (rem.norm_add lin).norm_add h.seed
  exact small (h.shell w eq)

lemma anti (h : Cage b f x d) (hy : ‖y - x‖ ≺[b] 1) (hz : ‖z - x‖ ≺[b] 1) :
    ‖y - z‖ ≲[b] ‖f y - f z‖ := by
  by_contra q
  change ‖f y - f z‖ ≺[b] ‖y - z‖ at q
  have r := halo_remainder h.smooth hy hz q.nz
  have small : ‖fderiv ℝ f x (y-z)‖ ≺[b] ‖y-z‖ := by
    simpa only [sub_add_cancel] using r.norm_gap_symm.norm_add q
  exact small (h.deriv (hy.norm_gap_symm.norm_gap_trans hy) _)

private lemma invert {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    (L : G →L[ℝ] G) {C : ℝ} (hC : 0 < C) (h : ∀ v, ‖v‖ ≤ C * ‖L v‖) :
    L.IsInvertible ∧ ‖L.inverse‖ ≤ C := by
  have inj : Function.Injective L := by
    intro v w eq
    simpa [eq, sub_eq_zero] using h (v - w)
  have hi : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv, rfl⟩
  refine ⟨hi, opNorm_le_bound _ hC.le fun v => ?_⟩
  simpa only [hi.self_apply_inverse] using h (L.inverse v)

variable [∀ [UIdx], FiniteDimensional ℝ E] {g : Family (E → E)}

lemma unit (h : Cage b g x d) (hy : ‖y - x‖ ≺[b] 1) : VUnit b (fderiv ℝ g y) := by
  obtain ⟨C, hc, hp, hh⟩ := b.uniform (fun _ => True) (fun v => ‖v‖)
    (fun v => ‖fderiv ℝ g y v‖) fun v _ => h.deriv hy v
  simp only [abs_norm, true_implies] at hh
  have r := (hp.and hh).mono fun h => invert _ h.1 h.2
  exact ⟨r.left, .norm_of_le r.right (b.bound_one.mpr hc)⟩

private lemma zero {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {g : G → G} {y : G}
    (hc : ContDiffAt ℝ 2 g y) (hi : (fderiv ℝ g y).IsInvertible)
    (hm : ∀ᶠ z in 𝓝 y, ‖g y‖ ≤ ‖g z‖) : g y = 0 := by
  by_contra hn
  have hh : ∀ᶠ z in 𝓝 (g y), ‖g y‖ ≤ ‖z‖ := by
    rw [← (hc.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr hi.surjective)]
    exact hm
  have ht : Tendsto (fun r : ℝ => r • g y) (𝓝 1) (𝓝 (g y)) := by
    have ct : Continuous (fun r : ℝ => r • g y) := continuous_id.smul continuous_const
    simpa only [one_smul] using ct.tendsto 1
  obtain ⟨r, hr, hr'⟩ := ((ht.mono_left nhdsWithin_le_nhds).eventually hh |>.and
    (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact hr.not_gt (by
    rw [norm_smul, Real.norm_of_nonneg hr'.1.le]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hr'.2)

lemma solve (h : Cage b g x d) :
    ∃ y : Family E, ‖y - x‖ ≲[b] ‖g x‖ ∧ Ev (g y = 0) := by
  have hx : Ev (x ∈ closedBall x d) := h.pos.mono fun hp => mem_closedBall_self hp.le
  have near (y : Family E) (hy : Ev (y ∈ closedBall x d)) : ‖y-x‖ ≺[b] 1 :=
    (Budget.Bound.norm_of_le (by simpa only [mem_closedBall, dist_eq_norm] using hy)
      .rfl).trans_strict h.tiny
  have hc : Ev (∀ y ∈ closedBall x d, ContinuousAt g y) :=
    ev_forall'.mpr fun y => ev_imp.mpr fun hy =>
      (h.smooth y (near y hy)).cd.mono fun hj => hj.continuousAt
  have ex : Ev (∃ y ∈ closedBall x d, ∀ z ∈ closedBall x d, ‖g y‖ ≤ ‖g z‖) :=
    filter_all _ => (isCompact_closedBall ..).exists_isMinOn ⟨x, ¡hx⟩
      (f := fun z => ‖g z‖) (fun y hy => ((¡hc) y hy).norm.continuousWithinAt)
  obtain ⟨y, hy⟩ := ev_exists'.mp ex
  have hz := near y hy.left
  have cost := (h.anti hz (near x hx)).trans
    (.norm_sub (.norm_of_le (filter_all _ => (¡hy).2 _ ¡hx) .rfl) .rfl)
  have interior := (cost.trans_strict h.seed).strict.lt_mul zero_lt_one
  refine ⟨y, cost, ?_⟩
  filter_upwards [(h.unit hz).isInvertible, (h.smooth y hz).cd, interior, h.pos, hy]
    with i hi hc hint hp hy
  have m : y ∈ ball x d := by
    simpa only [mem_ball, dist_eq_norm, abs_norm, one_mul, abs_of_pos hp] using hint
  apply zero (by simpa using hc) hi
  exact (isOpen_ball.eventually_mem m).mono fun z hz => hy.2 _ (ball_subset_closedBall hz)

end Cage

omit [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], NormedSpace ℝ F] in
private lemma pair
    {s t : Family F} (hx : ‖x-y‖ ≺[b] 1) (hs : ‖s-t‖ ≺[b] 1) :
    ‖(x,s)-(y,t)‖ ≺[b] 1 :=
  Budget.Bound.trans_strict (.norm_of_le (filter_all _ =>
    max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) .rfl) (hx.add hs)

lemma Cage.germ {R : Family (X × E → F)} {g : Family (X → E)}
    {d : Hy ℝ} {u : Hy X}
    (c : Cage b (fun y => R (u, y)) x d)
    (h : ∀ v : Hy X, ‖v-u‖ ≺[b] 1 → ‖g v - x‖ ≺[b] 1 ∧ Ev (R (v, g v) = 0))
    (hj : ∀ p : Family (X × E), ‖p-(u,x)‖ ≺[b] 1 → VJet b 1 1 R p) :
    Ev (ContinuousAt g u) ∧ Ev (∀ᶠ v in 𝓝 u, R (v, g v) = 0) := by
  have us : Ev (u ∈ ball u d) := c.pos.mono mem_ball_self
  have near (v : Hy X) (hv : Ev (v ∈ ball u d)) : ‖v-u‖ ≺[b] 1 :=
    (Budget.Bound.norm_of_le (filter_all _ => le_of_lt (by
      simpa only [mem_ball, dist_eq_norm] using ¡hv)) .rfl).trans_strict c.tiny
  have hr : Ev (∀ v ∈ ball u d, R (v,g v) = 0) :=
    ev_forall.mpr fun v => ev_imp.mpr fun hv => (h v (near v hv)).2
  refine ⟨?_, filter_all _ => (isOpen_ball.eventually_mem ¡us).mono (¡hr)⟩
  obtain ⟨gu, eu⟩ := h u (near u us)
  have lip (v : Hy X) (hv : Ev (v ∈ ball u d)) :
      ‖g v - g u‖ ≲[b] ‖v-u‖ := by
    obtain ⟨gv, ev⟩ := h v (near v hv)
    have same : Ev (‖(u,g v)-(v,g v)‖ = ‖v-u‖) :=
      filter_all _ => by simp [Prod.norm_def, norm_sub_rev]
    have a := halo_vlip
      (fun w hw => hj w (hw.norm_gap_trans (pair (near v hv) gv)))
      ((Budget.Bound.of_ev_eq same).trans_strict (near v hv))
    exact (c.anti gv gu).trans (.trans (.of_ev_eq (filter_all _ => by rw [¡ev, ¡eu]))
      (a.trans (.of_ev_eq same)))
  obtain ⟨C, _, hp, hh⟩ := b.uniform (· ∈ ball u d) (fun v => ‖g v-g u‖) (fun v => ‖v-u‖) lip
  simp only [abs_of_nonneg dist_nonneg, ← dist_eq_norm] at hh
  filter_upwards [hp, hh, c.pos] with i hp hh hd
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min d (ε/C), lt_min hd (div_pos hε hp), fun v hv =>
    (hh v (lt_min_iff.mp hv).1).trans_lt ((lt_div_iff₀' hp).mp (lt_min_iff.mp hv).2)⟩

/-! ## Array operations on jets -/

variable {I : Hy Type} {k : Hy ℕ} {A : Hy ℝ}

lemma VJet.uniform [∀ [UIdx], Nonempty I] {f : Family (I → E → F)} {P : Family (I → Prop)}
    (hf : ∀ i : Family I, Ev (P i) → VJet b k A (f i) x) :
    ∃ C : Hy ℝ, C ≲[b] A ∧ Ev (0 ≤ C) ∧
      Ev (∀ i, P i → ContDiffAt ℝ k (f i) x ∧ jnorm k (f i) x ≤ C) := by
  obtain ⟨c, hc, hp, hh⟩ := b.uniform P (fun i => jnorm k (f i) x)
    (fun _ => A) fun i hi => (hf i hi).bound
  refine ⟨c * |A|, (b.bound_one.mpr hc).mul_left (.abs .rfl),
    filter_all _ => mul_nonneg (¡hp).le (abs_nonneg _),
    ev_forall'.mpr fun i => ev_imp.mpr fun hi =>
      (hf i hi).cd.and (filter_all _ => (le_abs_self _).trans ((¡hh) i ¡hi))⟩

lemma VJet.sum [∀ [UIdx], Nonempty I] {f : Family (I → E → F)} {s : Family (Finset I)}
    (hf : ∀ i : Family I, Ev (i ∈ s) → VJet b k A (f i) x)
    (hs : ↑s.card ≲[b] 1) :
    VJet b k A (fun y => ∑ i ∈ s, f i y) x := by
  obtain ⟨C, hc, _, hh⟩ := uniform hf
  exact .of_bound (hs.mul_left hc) (filter_all _ => ⟨.sum (fun i hi => ((¡hh) i hi).1),
    (jnorm_fun_sum (fun i hi => ((¡hh) i hi).1)).trans
      ((Finset.sum_le_card_nsmul _ _ _ (fun i hi => ((¡hh) i hi).2)).trans
        (nsmul_eq_mul ..).le)⟩)

variable [∀ [UIdx], Fintype I]

private lemma pi_base {E F I : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → I → F} {x : E} {k : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ContDiffAt ℝ k (fun y => f y i) x ∧ jnorm k (fun y => f y i) x ≤ C) :
    ContDiffAt ℝ k f x ∧ jnorm k f x ≤ C := by
  have hd := contDiffAt_pi.mpr (fun i => (h i).1)
  refine ⟨hd, jnorm_le_iff.mpr fun j hj =>
    ContinuousMultilinearMap.opNorm_le_bound hc fun v => ?_⟩
  have hv : 0 ≤ ∏ l, ‖v l‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hv)).mpr fun i => ?_
  let L : (I → F) →L[ℝ] F := proj i
  change ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) v‖ ≤ _
  rw [← L.iteratedFDeriv_comp_left hd (by exact_mod_cast hj)]
  exact (ContinuousMultilinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right ((iteratedFDeriv_le_jnorm hj).trans (h i).2) hv)

lemma VJet.pi [∀ [UIdx], Nonempty I] {f : Family (E → I → F)}
    (hf : ∀ i : Family I, VJet b k A (fun y => f y i) x) :
    VJet b k A f x := by
  obtain ⟨C, hc, hp, hh⟩ := uniform (f := fun i y => f y i) (P := fun _ => True)
    fun i _ => hf i
  exact .of_bound hc (filter_all _ => pi_base ¡hp (fun i => (¡hh) i trivial))

lemma VJet.apply {f : Family (E → I → F)} (hf : VJet b k A f x) (i : Family I) :
    VJet b k A (fun y => f y i) x := by
  let L : Family ((I → F) →L[ℝ] F) := proj i
  refine hf.map L (.norm_of_le ?_ .rfl)
  exact filter_all _ =>
    opNorm_le_bound _ zero_le_one fun z => (norm_le_pi_norm z i).trans (one_mul _).ge

end Ultra
end

namespace CPU

open Ultra Param
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable [Scale]

/-! ## Variable-dimensional `Jet`

The definition and some basic lemmas are repeated from `Cb.Jet` in
the setting of a variable-dimensional ambient space. We need it
here for long-passage centers and action Hessians.
-/

variable {E F G : Hy Type}
  [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
  [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]
  [∀ [UIdx], NormedAddCommGroup G] [∀ [UIdx], NormedSpace ℝ G]
  {p q a b : Hy ℝ} {x y : Family E} {j k : Hy ℕ}
  {f g : Family (E → F)}

def XJet (k : Hy ℕ) (p a : Hy ℝ) (f : Family (E → F)) (x : Family E) : Prop :=
  Ev (ContDiffAt ℝ k f x) ∧
    ∀ i : Hy ℕ, Ev (i ≤ k) → ‖iteratedFDeriv ℝ i f x‖ ≲[sub] hh ^ (a - i * p)

section
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : Hy (X → Y)} {x : Hy X}

lemma Jet.xJet (h : Jet k p a f x) : XJet k p a f x := h

lemma XJet.jet (h : XJet k p a f x) : Jet k p a f x := h

end

namespace XJet

lemma cd (hf : XJet k p a f x) : Ev (ContDiffAt ℝ k f x) := hf.1

lemma iter (hf : XJet k p a f x) (e : Ev (j ≤ k)) :
    ‖iteratedFDeriv ℝ j f x‖ ≲[sub] hh ^ (a - j * p) :=
  hf.2 j e

lemma val (hf : XJet k p a f x) : ‖f x‖ ≲[sub] hh ^ a := by
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_zero] using
    hf.iter (.of_forall (Nat.zero_le _))

lemma of_le (hf : XJet k p a f x) (e : Ev (j ≤ k)) :
    XJet j p a f x :=
  ⟨filter_all _ => (¡hf.cd).of_le (by exact_mod_cast ¡e), fun _ h ↦
    hf.iter (filter_all _ => (¡h).trans ¡e)⟩

lemma mono_each [Fact Scale.Ok] (hf : XJet k p a f x)
    (e : Ev (∀ i : ℕ, i ≤ k → b - i * q ≤ a - i * p)) : XJet k q b f x :=
  ⟨hf.1, fun i h ↦ (hf.iter h).trans (scaleOk.rpow_le (filter_all _ => (¡e) i ¡h))⟩

lemma mono [Fact Scale.Ok] (hf : XJet k p a f x) (ep : Ev (p ≤ q)) (ea : Ev (b ≤ a)) :
    XJet k q b f x := by
  apply hf.mono_each
  exact filter_all _ => fun i _ ↦ sub_le_sub ¡ea
    (mul_le_mul_of_nonneg_left ¡ep (Nat.cast_nonneg i))

lemma mono_p [Fact Scale.Ok] (hf : XJet k p a f x) (e : Ev (p ≤ q)) : XJet k q a f x :=
  hf.mono e (.of_forall le_rfl)

lemma mono_cost [Fact Scale.Ok] (hf : XJet k p a f x) (e : Ev (b ≤ a)) : XJet k p b f x :=
  hf.mono (.of_forall le_rfl) e

lemma congr (hf : XJet k p a f x) (he : Ev (g =ᶠ[𝓝 x] f)) : XJet k p a g x := by
  refine ⟨filter_all _ => (¡hf.cd).congr_of_eventuallyEq ¡he, fun i e ↦ ?_⟩
  exact Budget.Bound.trans (.of_ev_eq
    (he.mono fun h ↦ congrArg _ (h.iteratedFDeriv ℝ i).eq_of_nhds)) (hf.iter e)

lemma congr_point (hf : XJet k p a f x) (he : Ev (x = y)) : XJet k p a f y := by
  refine ⟨filter_all _ => by simpa only [¡he] using ¡hf.cd, fun i e ↦ ?_⟩
  exact Budget.Bound.trans (.of_ev_eq (he.mono fun h => by rw [h])) (hf.iter e)

lemma congr_cost (hf : XJet k p a f x) (e : Ev (a = b)) : XJet k p b f x := by
  refine ⟨hf.1, fun i h ↦ (hf.iter h).trans ?_⟩
  exact .of_ev_eq (e.mono fun h => by rw [h])

lemma congr_p (hf : XJet k p a f x) (e : Ev (p = q)) : XJet k q a f x := by
  refine ⟨hf.1, fun i h ↦ (hf.iter h).trans ?_⟩
  exact .of_ev_eq (e.mono fun h => by rw [h])

lemma zero_iff : XJet k 0 a f x ↔ VJet sub k (hh ^ a) f x := by
  constructor
  · intro h
    refine VJet.of_iter h.1 fun i e ↦ ?_
    simpa only [mul_zero, sub_zero] using h.iter e
  · intro h
    refine ⟨h.cd, fun i e ↦ ?_⟩
    simpa only [mul_zero, sub_zero] using h.iter e

section
variable [Fact Scale.Ok]

/-- Pulling back by a zoom changes the jet exponent. -/
lemma zoom_shift
    (hf : XJet k p a f (x + hh ^ q • y)) :
    XJet k (p - q) a (fun z ↦ f (x + hh ^ q • z)) y := by
  refine ⟨hf.1.mono fun h ↦ h.comp (f := fun z ↦ x + hh ^ q • z) _
      (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)),
    fun j e ↦ ?_⟩
  calc
    _ ≲[sub] (hh ^ q) ^ j * ‖iteratedFDeriv ℝ j f (x + hh ^ q • y)‖ :=
      .of_ev_eq ((scaleOk.rpow_pos q).mono (norm_iter_zoom f x y j))
    _ ≲[sub] (hh ^ q) ^ j * hh ^ (a - j * p) := .mul (.refl _) (hf.iter e)
    _ ≲[sub] _ := .of_ev_eq (scaleOk.pos.mono fun h ↦ by
      rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_add h]
      congr 1
      ring)

/-- Scaling by the jet's own exponent gives a jet bound
where all orders are at the same cost. -/
lemma zoom_at
    (hf : XJet k p a f (x + hh ^ p • y)) :
    VJet sub k (hh ^ a) (fun z ↦ f (x + hh ^ p • z)) y :=
  zero_iff.mp (hf.zoom_shift.congr_p (.of_forall (sub_self _)))

lemma zoom (hf : XJet k p a f x) :
    VJet sub k (hh ^ a) (fun z ↦ f (x + hh ^ p • z)) 0 :=
  zoom_at (hf.congr_point (.of_forall (by simp)))

lemma of_zoom
    (hf : VJet sub k (hh ^ a) (fun z ↦ f (x + hh ^ p • z)) 0) : XJet k p a f x := by
  apply XJet.congr
  · exact (zoom_shift (q := -p) (x := -(hh ^ (-p) • x)) ((zero_iff.mpr hf).congr_point
        (.of_forall (neg_add_cancel _).symm))).congr_p (.of_forall (by simp))
  · filter_upwards [scaleOk.pos] with i h
    refine Filter.Eventually.of_forall fun z ↦ ?_
    beta_reduce
    rw [smul_add, smul_neg, smul_smul, smul_smul, ← Real.rpow_add h, add_neg_cancel,
      Real.rpow_zero, one_smul, one_smul, add_neg_cancel_left]

lemma zero : XJet k p a (fun _ ↦ (0 : F)) x :=
  of_zoom VJet.zero

lemma const {c : Family F} (hc : ‖c‖ ≲[sub] hh ^ a) : XJet k p a (fun _ ↦ c) x :=
  of_zoom (.const hc)

lemma add (hf : XJet k p a f x) (hg : XJet k p a g x) : XJet k p a (fun z ↦ f z + g z) x :=
  of_zoom (hf.zoom.add hg.zoom)

lemma neg (hf : XJet k p a f x) : XJet k p a (fun z ↦ -f z) x :=
  of_zoom hf.zoom.neg

protected lemma sub (hf : XJet k p a f x) (hg : XJet k p a g x) :
    XJet k p a (fun z ↦ f z - g z) x :=
  of_zoom (hf.zoom.sub hg.zoom)

lemma prodMk {g : Family (E → G)} (hf : XJet k p a f x) (hg : XJet k p a g x) :
    XJet k p a (fun z ↦ (f z, g z)) x :=
  of_zoom (hf.zoom.prodMk hg.zoom)

lemma of_zoom_mul
    (hf : VJet sub k (hh ^ a * hh ^ b) (fun z ↦ f (x + hh ^ p • z)) 0) :
    XJet k p (a + b) f x :=
  of_zoom (hf.mono (.of_ev_eq (scaleOk.pos.mono fun h => (Real.rpow_add h _ _).symm)))

lemma fst {f : Family (E → F × G)} (hf : XJet k p a f x) :
    XJet k p a (fun z ↦ (f z).1) x :=
  of_zoom hf.zoom.fst

lemma snd {f : Family (E → F × G)} (hf : XJet k p a f x) :
    XJet k p a (fun z ↦ (f z).2) x :=
  of_zoom hf.zoom.snd

lemma pi {I : Hy Type} [∀ [UIdx], Fintype I]
    {f : Family (E → I → F)}
    [∀ [UIdx], Nonempty I] (hf : ∀ i : Family I, XJet k p a (fun z ↦ f z i) x) :
    XJet k p a f x :=
  of_zoom (.pi fun i ↦ (hf i).zoom)

lemma apply {I : Hy Type} [∀ [UIdx], Fintype I]
    {f : Family (E → I → F)} (hf : XJet k p a f x) (i : Family I) :
    XJet k p a (fun z ↦ f z i) x :=
  of_zoom (hf.zoom.apply i)

lemma clm {m : Family (F →L[ℝ] G)} (hf : XJet k p a f x) (hm : ‖m‖ ≲[sub] 1) :
    XJet k p a (fun z ↦ m (f z)) x :=
  of_zoom ((hf.zoom.clm_comp hm).mono (.of_ev_eq (.of_forall (one_mul _))))

lemma clm_cost {m : Family (F →L[ℝ] G)} (hf : XJet k p a f x) (hm : ‖m‖ ≲[sub] hh ^ b) :
    XJet k p (b + a) (fun z ↦ m (f z)) x :=
  of_zoom_mul (hf.zoom.clm_comp hm)

lemma const_smul {c : Hy ℝ} (hf : XJet k p a f x) (hc : c ≲[sub] 1) :
    XJet k p a (fun z ↦ c • f z) x :=
  of_zoom ((hf.zoom.const_smul hc).mono (.of_ev_eq (.of_forall (one_mul _))))

lemma const_smul_cost {c : Hy ℝ} (hf : XJet k p a f x) (hc : c ≲[sub] hh ^ b) :
    XJet k p (b + a) (fun z ↦ c • f z) x :=
  of_zoom_mul (hf.zoom.const_smul hc)

lemma clm_apply {f : Family (E → F →L[ℝ] G)}
    (hf : XJet k p a f x) (hg : XJet k p b g x) (hk : Std YY k) :
    XJet k p (a + b) (fun z ↦ f z (g z)) x :=
  of_zoom_mul (hf.zoom.clm_apply hg.zoom (sub_powers hk))

lemma smul {f : Family (E → ℝ)}
    (hf : XJet k p a f x) (hg : XJet k p b g x) (hk : Std YY k) :
    XJet k p (a + b) (fun z ↦ f z • g z) x :=
  of_zoom_mul (hf.zoom.smul hg.zoom (sub_powers hk))

lemma center (hf : XJet k p a f x) :
    XJet k p a (fun z ↦ f z - f x) x :=
  hf.sub (const hf.val)

lemma comp_centered {g : Family (F → G)} (hg : XJet k q a g (f x))
    (hf : XJet k p q (fun z ↦ f z - f x) x) (hk : Std YY k) :
    XJet k p a (fun z ↦ g (f z)) x := by
  let h : Family (E → F) := fun z ↦ (hh ^ q)⁻¹ • (f (x + hh ^ p • z) - f x)
  have hh' : VJet sub k 1 h 0 :=
    (hf.zoom.const_smul (.refl _)).mono (.of_ev_eq
      ((scaleOk.rpow_pos q).mono fun e ↦ inv_mul_cancel₀ e.ne'))
  have e : Ev (0 = h 0) := .of_forall (by simp [h])
  refine of_zoom ((hh'.comp_left (hg.zoom.congr_point e) (sub_powers hk)).congr ?_)
  filter_upwards [scaleOk.rpow_pos q] with i hp
  exact Filter.Eventually.of_forall fun z ↦ by
    change _ = g (f x + hh ^ q • ((hh ^ q)⁻¹ • _))
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]

lemma comp {g : Family (F → G)} (hg : XJet k q a g (f x)) (hf : XJet k p q f x)
    (hk : Std YY k) : XJet k p a (fun z ↦ g (f z)) x :=
  hg.comp_centered hf.center hk

lemma shift (hf : XJet k p a f (x + y)) : XJet k p a (fun z ↦ f (x + z)) y := by
  apply of_zoom
  simpa only [add_assoc] using hf.zoom

lemma id_sub : XJet k p p (fun z ↦ z - x) x := by
  apply of_zoom
  have hz : ‖(0 : E)‖ ≲[sub] 1 := .norm_zero_bound
  have h := (VJet.id (k := k) hz).const_smul (.refl (hh ^ p))
  simpa only [add_sub_cancel_left, mul_one] using h

lemma id (h : ‖x‖ ≲[sub] hh ^ p) : XJet k p p (fun z ↦ z) x := by
  simpa only [sub_add_cancel] using (id_sub (k := k) (x := x)).add (const h)

end

/-! ### Derivatives -/

protected lemma fderiv (hf : XJet (k + 1) p a f x) :
    XJet k p (a - p) (fderiv ℝ f) x := by
  refine ⟨hf.cd.mono fun h ↦ h.fderiv_right (Nat.cast_succ k).ge, fun j e ↦ ?_⟩
  simp only [norm_iteratedFDeriv_fderiv]
  exact (hf.iter (e.mono Nat.succ_le_succ)).trans (.of_ev_eq (.of_forall (by
    intro
    rw [Nat.cast_succ]
    congr 1
    ring)))

variable [Fact Scale.Ok]

lemma sum {I : Hy Type} [∀ [UIdx], Nonempty I]
    {s : Family (Finset I)} {f : Family (I → E → F)}
    (hf : ∀ i : Family I, Ev (i ∈ s) → XJet k p a (f i) x) (hs : ↑s.card ≲[sub] 1) :
    XJet k p a (fun z => ∑ i ∈ s, f i z) x :=
  of_zoom (VJet.sum
    (f := fun i z => f i (x + hh ^ p • z)) (fun i hi => (hf i hi).zoom) hs)

lemma gain (hp : Ev (0 ≤ p))
    (hv : Ev (f x = 0))
    (lo : XJet 2 0 0 f x) (hi : XJet k p (-p) f x) :
    XJet k (2*p) (2*p) f x := by
  refine ⟨hi.cd, fun i e => ?_⟩
  by_cases hz : Ev (i = 0)
  · exact .trans (.of_ev_eq (filter_all _ => by
      rw [¡hz, norm_iteratedFDeriv_zero]; exact norm_eq_zero.mpr ¡hv)) .zero
  have hn := ev_not.mpr hz
  by_cases hl : Ev (i ≤ 2)
  · refine (lo.iter hl).trans (scaleOk.rpow_le ?_)
    exact filter_all _ => by
      simp only [mul_zero, sub_zero, sub_nonpos]
      exact le_mul_of_one_le_left (mul_nonneg (by norm_num) ¡hp)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ¡hn)
  have hg := ev_not.mpr hl
  refine (hi.iter e).trans (scaleOk.rpow_le ?_)
  exact filter_all _ => by
    have h3 : (3:ℝ) ≤ i := by exact_mod_cast Nat.not_le.mp ¡hg
    linarith only [mul_le_mul_of_nonneg_right h3 ¡hp]

lemma gain_center (hp : Ev (0 ≤ p)) (lo : XJet 2 0 0 f x) (hi : XJet k p (-p) f x) :
    XJet k (2*p) (2*p) (fun z => f z - f x) x :=
  gain hp (filter_all _ => sub_self _) lo.center hi.center

omit [Fact Scale.Ok] in
lemma zero_zero :
    XJet k 0 0 f x ↔ VJet sub k 1 f x := by
  rw [zero_iff]
  simp only [Real.rpow_zero]

lemma of_zoom_unit
    (h : VJet sub k 1 (fun z => (hh ^ a)⁻¹ • f (x + hh ^ p • z)) 0) :
    XJet k p a f x := by
  apply of_zoom
  have g := h.const_smul (.refl (hh ^ a))
  simp only [mul_one] at g
  refine g.congr (filter_all _ => Filter.Eventually.of_forall fun z =>
    (smul_inv_smul₀ (¡(scaleOk.rpow_pos a)).ne' _).symm)

lemma zoom_unit (h : XJet k p a f x) :
    VJet sub k 1 (fun z => (hh ^ a)⁻¹ • f (x + hh ^ p • z)) 0 :=
  (h.zoom.const_smul .rfl).mono (.of_ev_eq
    ((scaleOk.rpow_pos a).mono fun e => inv_mul_cancel₀ e.ne'))

open Filter

omit [Scale] [Fact Scale.Ok] in
private lemma scale_fd {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) {r : ℝ} (hr : r ≠ 0) :
    fderiv ℝ (fun y => r⁻¹ • f (x + r • y)) 0 = fderiv ℝ f x := by
  let := invertibleOfNonzero (inv_ne_zero hr)
  refine (fderiv_const_smul_of_invertible (f := fun y => f (x + r • y)) r⁻¹).trans ?_
  rw [fderiv_comp_smul (f := fun z => f (x + z)) r, fderiv_comp_add_left,
    smul_zero, add_zero, inv_smul_smul₀ hr]

lemma implicit {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [∀ [UIdx], CompleteSpace E]
    {R : Family (X × E → F)} {x : Hy X} {g : Family (X → E)}
    (h : XJet k p p R (x, g x)) (hk : Ev (1 ≤ k)) (sk : Std YY k)
    (hd : VUnit sub (fderivFiber R x (g x)))
    (hc : Ev (ContinuousAt g x)) (hr : Ev (∀ᶠ z in 𝓝 x, R (z, g z) = 0)) :
    XJet k p p (fun z => g z - g x) x := by
  let r : Hy ℝ := hh ^ p
  let w : Family (X → E) := fun z => r⁻¹ • (g (x + r • z) - g x)
  let T : Family (X × E → F) := fun z => r⁻¹ • R ((x, g x) + r • z)
  have hp : Ev (0 < r) := scaleOk.rpow_pos p
  have e : Ev (w 0 = 0) := filter_all _ => by simp [w]
  have ht : VJet sub k 1 T (0, w 0) :=
    h.zoom_unit.congr_point (filter_all _ => Prod.ext rfl (¡e).symm)
  have hw : VJet sub k 1 (fun z => w z - w 0) 0 := by
    refine ht.implicit hk (sub_powers sk) (hd.congr ?_) ?_ ?_
    · exact filter_all _ => by
        rw [¡e]
        simp only [T, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, fderivFiber]
        exact (scale_fd (fun y => R (x,y)) _ (¡hp).ne').symm
    · exact filter_all _ =>
        continuousAt_const.smul (((show ContinuousAt g (x + r • (0 : X)) by
          simpa using ¡hc).comp (f := fun z => x + r • z)
            (continuousAt_const.add (continuousAt_const.smul continuousAt_id))).sub
              continuousAt_const)
    · exact filter_all _ => by
        have t : Tendsto (fun z => x + r • z) (𝓝 0) (𝓝 x) := by
          have ct : Continuous (fun z => x + r • z) :=
            continuous_const.add (continuous_const.smul continuous_id)
          simpa using ct.tendsto 0
        filter_upwards [t.eventually ¡hr] with z hz
        simp only [T, w, Prod.smul_mk, Prod.mk_add_mk, smul_inv_smul₀ (¡hp).ne',
          add_sub_cancel, hz, smul_zero]
  exact of_zoom_unit (hw.congr (filter_all _ => Eventually.of_forall fun z =>
    ((congrArg (w z - ·) ¡e).trans (sub_zero _)).symm))

end XJet

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

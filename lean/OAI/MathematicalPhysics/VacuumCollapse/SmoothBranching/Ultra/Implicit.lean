module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Implicit function estimates on a loss budget

Banach spaces. Including hypernatural jet orders with suitable budgets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology

open scoped FastInstances FastInstances.Normed

variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Invertible with inverse bounded in the budget. -/
structure UnitOn (b : Budget) (L : Hy (E →L[ℝ] F)) : Prop where
  isInvertible : Ev L.IsInvertible
  bound : ‖L.inverse‖ ≲[b] 1

variable {b : Budget}

open ContinuousLinearMap

private theorem invert_id : (ContinuousLinearMap.id ℝ E).IsInvertible :=
  ⟨ContinuousLinearEquiv.refl _ _, rfl⟩

private theorem cancel_inv {L : E →L[ℝ] F} (h : L.IsInvertible) (M : E →L[ℝ] F) :
    L ∘L L.inverse ∘L M = M := by
  ext; exact h.self_apply_inverse _

theorem JetAt.affine_of_val {k : Hy ℕ} {a : Hy ℝ} {x : Hy X}
    {L : Hy (X →L[ℝ] E)} {y : Hy E}
    (h : ‖L‖ ≲[b] a) (h' : ‖L x - y‖ ≲[b] a) :
    JetAt b k a (fun z => L z - y) x := by
  refine (of_hasFDerivAt (k := k) (const h) h' ?_).of_le (.of_forall (Nat.le_succ _))
  exact .of_forall (Eventually.of_forall fun _ => L.hasFDerivAt.sub_const y)

/-! ### Unit estimates -/

-- Some helpers, shared with flow estimates.

namespace Move.Est

variable {u v w : Hy ℝ}

theorem strict_cut (h : u ≲[b] v) (h' : v ≺[b] w) : u ≺[b] w :=
  fun g => h' (g.trans h)

omit [NormedSpace ℝ E] in
theorem major {x : Hy E} (h : Ev (‖x‖ ≤ u)) (h' : u ≲[b] v) : ‖x‖ ≲[b] v :=
  .trans (.of_le (.of_forall (norm_nonneg _)) h) h'

theorem app {L : Hy (E →L[ℝ] F)} {x : Hy E} (h : ‖L‖ ≲[b] 1) (h' : ‖x‖ ≲[b] u) :
    ‖L x‖ ≲[b] u :=
  major (.of_forall (le_opNorm ..)) (h.mul_left h')

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem pair {x x' : Hy E} {y y' : Hy F} (h : ‖x - x'‖ ≲[b] u) (h' : ‖y - y'‖ ≲[b] u) :
    ‖(x, y) - (x', y')‖ ≲[b] u :=
  h.max h'

end Move.Est

open Move.Est

namespace UnitOn

variable {L L' : Hy (E →L[ℝ] F)} {M : Hy (F →L[ℝ] G)}

theorem congr (h : UnitOn b L) (he : Ev (L = L')) : UnitOn b L' where
  isInvertible := by
    filter_upwards [h.isInvertible, he] with i hi he
    exact he ▸ hi
  bound := .trans (.of_ev_eq (he.mono fun he => by rw [he])) h.bound

theorem comp (h : UnitOn b M) (g : UnitOn b L) : UnitOn b (M ∘L L) where
  isInvertible := by
    filter_upwards [h.isInvertible, g.isInvertible] with i hi gi
    exact hi.comp gi
  bound := by
    refine major ?_ (g.bound.mul_left h.bound)
    filter_upwards [h.isInvertible] with i hi
    rw [hi.inverse_comp_of_left]
    exact opNorm_comp_le ..

private theorem scaled (h : UnitOn b L) (h' : ‖L' - L‖ ≺[b] 1) :
    Near (𝓝 (ContinuousLinearMap.id ℝ E)) (L.inverse ∘L L') := by
  have ht : ‖L.inverse ∘L L' - ContinuousLinearMap.id ℝ E‖ ≺[b] 1 := by
    refine strict_cut (major ?_ (h.bound.mul_left .rfl)) h'
    filter_upwards [h.isInvertible] with i hi
    rw [← hi.inverse_comp_self, ← comp_sub]
    exact opNorm_comp_le ..
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.strict.lt_mul hε] with i hi
  rw [dist_eq_norm]
  exact (le_abs_self _).trans_lt (by simpa only [abs_one, mul_one] using hi)

theorem of_near [CompleteSpace E] {A : E →L[ℝ] F} (hi : A.IsInvertible) (h : Near (𝓝 A) L) :
    UnitOn b L where
  isInvertible := h.ev (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  bound := (JetAt.of_near (k := 0) hi.contDiffAt_map_inverse h).val

theorem perturb [CompleteSpace E] (h : UnitOn b L) (h' : ‖L' - L‖ ≺[b] 1) :
    UnitOn b L' :=
  (h.comp (.of_near invert_id (h.scaled h'))).congr (h.isInvertible.mono (cancel_inv · _))

end UnitOn

/-! ### Moving roots -/

open Metric

omit [NormedSpace ℝ E] in
private theorem ball_bound {x y : Hy E} {r : Hy ℝ} (h : Ev (y ∈ closedBall x r)) :
    ‖y - x‖ ≲[b] r :=
  major (by simpa only [mem_closedBall, dist_eq_norm] using h) .rfl

theorem lip_of_halo_jet {f : Hy (E → F)} {x y : Hy E}
    (hj : ∀ z : Hy E, ‖z - x‖ ≺[b] 1 → JetAt b 1 1 f z)
    (hy : ‖y - x‖ ≺[b] 1) :
    ‖f y - f x‖ ≲[b] ‖y - x‖ := by
  obtain ⟨C, hc, _, h⟩ := jetAt_uniform b (· ∈ closedBall x ‖y - x‖)
    (fun _ => 1) (fun _ => 1) (fun _ => f) (fun z => z)
    fun z hz => hj z (strict_cut (ball_bound hz) hy)
  simp only [abs_one, mul_one] at h
  refine major ?_ (hc.mul_left .rfl)
  filter_upwards [h] with i hi
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1.differentiableAt (by simp))
    (fun z hz => (fderiv_le_jnorm le_rfl).trans (hi z hz).2)
    (mem_closedBall_self (norm_nonneg _))
    (mem_closedBall.mpr (dist_eq_norm ..).le)

section
variable [CompleteSpace E]

private theorem contract_zero {f : E → E} {f' : E → E →L[ℝ] E} {y : E}
    (h : ∀ z ∈ closedBall y (2 * ‖f y‖), HasFDerivAt f (f' z) z ∧
      dist (f' z) (ContinuousLinearMap.id ℝ E) ≤ 1 / 2) :
    ∃ z ∈ closedBall y (2 * ‖f y‖), f z = 0 := by
  let s := closedBall y (2 * ‖f y‖)
  let T z := z - f z
  let c : NNReal := ⟨1 / 2, by norm_num⟩
  have hy : y ∈ s := mem_closedBall_self (by positivity)
  have hl : LipschitzOnWith c T s := by
    refine (convex_closedBall ..).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz => ((hasFDerivAt_id z).sub (h z hz).1).hasFDerivWithinAt) fun z hz => ?_
    have hb := (h z hz).2
    rw [dist_comm, dist_eq_norm] at hb
    exact hb
  have hm : Set.MapsTo T s s := by
    intro z hz
    have ht : dist (T y) y = ‖f y‖ := by
      rw [dist_comm, dist_eq_norm, sub_sub_cancel]
    apply mem_closedBall.mpr
    refine (dist_triangle _ (T y) _).trans ?_
    have hd : dist (T z) (T y) ≤ 1 / 2 * dist z y := hl.dist_le_mul z hz y hy
    linarith only [ht, hd, mem_closedBall.mp hz]
  have hc : ContractingWith c (hm.restrict T s s) :=
    ⟨by change (1/2 : ℝ) < 1; norm_num, fun z w => hl z.property w.property⟩
  obtain ⟨z, hz, he, _⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc hy (edist_ne_top _ _)
  exact ⟨z, hz, sub_eq_self.mp he⟩

theorem UnitOn.solve {L : Hy (E →L[ℝ] F)} (hL : UnitOn b L)
    {f : Hy (E → F)} {f' : Hy (E → E →L[ℝ] F)} {y : Hy E} {r : Hy ℝ}
    (hv : ‖f y‖ ≲[b] r)
    (hd : ∀ z : Hy E, ‖z - y‖ ≲[b] r →
      Ev (HasFDerivAt f (f' z) z) ∧ ‖f' z - L‖ ≺[b] 1) :
    ∃ z : Hy E, Ev (f z = 0) ∧ ‖z - y‖ ≲[b] r ∧ UnitOn b (f' z) := by
  let g : Hy (E → E) := L.inverse ∘ f
  let g' : Hy (E → E →L[ℝ] E) := fun z => L.inverse ∘L f' z
  have hb : 2 * ‖g y‖ ≲[b] r :=
    (Budget.Bound.const _).mul_left (app hL.bound hv)
  have hc : Ev (∀ z ∈ closedBall y (2 * ‖g y‖), HasFDerivAt g (g' z) z ∧
      dist (g' z) (ContinuousLinearMap.id ℝ E) ≤ 1 / 2) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨ha, ht⟩ := hd z ((ball_bound hz).trans hb)
    refine Ev.and (ha.mono fun hi => L.inverse.hasFDerivAt.comp z hi) ?_
    exact (hL.scaled ht).tendsto (closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨z, hz⟩ := ev_exists.mp (hc.mono contract_zero)
  have hs := (ball_bound hz.left).trans hb
  refine ⟨z, ?_, hs, hL.perturb (hd z hs).2⟩
  filter_upwards [hz.right, hL.isInvertible] with i he hi
  rw [← hi.self_apply_inverse (f z)]
  change L (g z) = 0
  rw [he, map_zero]

/-- A root of a residual moves Lipschitzly with a parameter on the halo
(at a given loss budget) if two jets are bounded throughout the halo and
the unknown's partial differential at the root has bounded inverse. -/
theorem UnitOn.move_root
    {R : Hy (X × E → F)} {x : Hy X} {y : Hy E}
    (hd : UnitOn b (fderiv ℝ R (x, y) ∘L .inr ℝ X E))
    (hj : ∀ z : Hy (X × E), ‖z - (x, y)‖ ≺[b] 1 → JetAt b 2 1 R z)
    (hr : Ev (R (x, y) = 0))
    {x' : Hy X} (hx' : ‖x' - x‖ ≺[b] 1) :
    ∃ y' : Hy E, Ev (R (x', y') = 0) ∧ ‖y' - y‖ ≲[b] ‖x' - x‖ ∧
      UnitOn b (fderiv ℝ R (x', y') ∘L .inr ℝ X E) := by
  apply hd.solve (f := fun z => R (x', z)) (f' := fun z => fderiv ℝ R (x', z) ∘L .inr ℝ X E)
  · have hy : ‖y - y‖ ≲[b] ‖x' - x‖ := by
      simp only [sub_self, norm_zero]
      exact .zero
    have hp : ‖(x', y) - (x, y)‖ ≲[b] ‖x' - x‖ := pair .rfl hy
    have h := lip_of_halo_jet
      (fun z hz => (hj z hz).of_le (ev_const.mpr (by decide))) (strict_cut hp hx')
    exact .trans (.of_ev_eq (hr.mono fun hi => by rw [hi, sub_zero])) (h.trans hp)
  · intro z hz
    have ht : ‖(x', z) - (x, y)‖ ≺[b] 1 := strict_cut (pair .rfl hz) hx'
    refine ⟨(hj _ ht).cd.mono fun hi => ?_, ?_⟩
    · exact (hi.differentiableAt (by norm_num)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right x' z)
    · have h := lip_of_halo_jet (fun w hw => (hj w hw).fderiv) ht
      refine strict_cut (major (.of_forall ?_) (h.mul_right (.const ‖inr ℝ X E‖))) ht
      intro i
      rw [← sub_comp]
      exact opNorm_comp_le ..

end

/-! ### Implicit jets

Works for arbitrary hypernatural order k for budgets closed under the k-th power.
Avoid detailed combinatorics via a critical-scale bootstrap. For implicit function
g (centered), continuously shrink r from 1 until the k-jet of g(r² ·) is bounded
by r. The residual equation then improves the bound to O(r²): after subtraction
of the linearization the rescaled residual has jets O(r²), while inputs divided
by r cost O(1), so use jet composition. Consequently 1 = O(r); we can just
undo the rescaling.
-/

open Set

private theorem iter_dilate (g : X → E) (i : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖iteratedFDeriv ℝ i (fun z => g (r • z)) 0‖ = r ^ i * ‖iteratedFDeriv ℝ i g 0‖ := by
  let e := Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl ℝ X
  have h := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (mem_univ (e 0)) i
  rw [preimage_univ, iteratedFDerivWithin_univ, map_zero, iteratedFDerivWithin_univ] at h
  have he : iteratedFDeriv ℝ i (g ∘ e) 0 = r ^ i • iteratedFDeriv ℝ i g 0 := by
    rw [h]
    ext v
    have he' := (iteratedFDeriv ℝ i g 0).map_smul_univ (fun _ => r) v
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he'
    exact he'
  change ‖iteratedFDeriv ℝ i (g ∘ e) 0‖ = _
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]

private theorem shrink_jet (g : X → E) (k m : ℕ) (hz : ∀ i < m, ‖iteratedFDeriv ℝ i g 0‖ = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    jnorm k (fun z => g (r • z)) 0 ≤ r ^ m * jnorm k g 0 := by
  refine jnorm_le_iff.mpr fun i hi => ?_
  rw [iter_dilate _ _ hr]
  rcases lt_or_ge i m with hm | hm
  · rw [hz i hm, mul_zero]
    exact mul_nonneg (pow_nonneg hr.le _) (jnorm_nonneg ..)
  · exact mul_le_mul (pow_le_pow_of_le_one hr.le hr1 hm) (iteratedFDeriv_le_jnorm hi)
      (norm_nonneg _) (pow_nonneg hr.le _)

private theorem cont_dilate (g : X → E) (k : ℕ) :
    ContinuousOn (fun r : ℝ => jnorm k (fun z => g (r ^ 2 • z)) 0) (Ioi 0) := by
  induction k with
  | zero =>
    simp only [jnorm_zero, smul_zero]
    exact continuousOn_const
  | succ k ih =>
    simp only [jnorm_succ]
    refine ih.sup ((((continuousOn_id.pow 2).pow (k + 1)).mul continuousOn_const).congr
      (fun _ hr => iter_dilate _ _ (pow_pos hr 2)))

private theorem critical (g : X → E) (k : ℕ) (hz : g 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ jnorm k (fun z => g (r ^ 2 • z)) 0 ≤ r ∧
      r ≤ jnorm k (fun z => g (r ^ 2 • z)) 0 + r ^ 2 := by
  let J (r : ℝ) := jnorm k (fun z => g (r ^ 2 • z)) 0
  have h1 : J 1 = jnorm k g 0 := by simp only [J, one_pow, one_smul]
  rcases le_total (J 1) 1 with h | h
  · exact ⟨1, one_pos, le_rfl, h, by rw [one_pow]; exact le_add_of_nonneg_left (jnorm_nonneg ..)⟩
  let d := (J 1)⁻¹
  have hd : 0 < d := inv_pos.mpr (one_pos.trans_le h)
  have hd1 : d ≤ 1 := inv_le_one_of_one_le₀ h
  have hj : J d ≤ d := by
    refine (shrink_jet g k 1 (by simp only [Nat.lt_one_iff, forall_eq,
      norm_iteratedFDeriv_zero, hz, norm_zero]) (pow_pos hd _) (pow_le_one₀ hd.le hd1)).trans ?_
    rw [← h1, pow_one, sq, mul_assoc, inv_mul_cancel₀ (one_pos.trans_le h).ne', mul_one]
  have hc : ContinuousOn (fun r => J r - r) (Icc d 1) :=
    ((cont_dilate g k).sub continuousOn_id).mono (fun _ hr => hd.trans_le hr.1)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hd1 hc ⟨sub_nonpos.mpr hj, sub_nonneg.mpr h⟩
  exact ⟨r, hd.trans_le hr.1, hr.2, (sub_eq_zero.mp he).le,
    (sub_eq_zero.mp he).ge.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

section

variable {k : Hy ℕ}

private theorem dilation_cd {g : X → E} {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g 0)
    (r : ℝ) : ContDiffAt ℝ n (fun z => g (r • z)) 0 :=
  ContDiffAt.comp (f := fun z => r • z) _ (by simpa only [smul_zero])
    (contDiffAt_const.smul contDiffAt_id)

private theorem dilation {r a : Hy ℝ} (h : r ≲[b] a) :
    JetAt b k a (fun z : X => r • z) 0 := by
  have hj : JetAt b k 1 (fun z : X => z) 0 := .id (.const _)
  simpa only [mul_one] using hj.const_smul h

private theorem via_improvement (hp : b.PowClosed k) {g : Hy (X → E)}
    (hg : Ev (ContDiffAt ℝ k g 0)) (hz : Ev (g 0 = 0))
    (h : ∀ r : Hy ℝ, Ev (0 < r) → Ev (r ≤ 1) →
      JetAt b k r (fun z => g (r ^ 2 • z)) 0 →
      JetAt b k (r ^ 2) (fun z => g (r ^ 2 • z)) 0) : JetAt b k 1 g 0 := by
  obtain ⟨r, hr⟩ := ev_exists.mp (hz.mono (critical g k))
  have hr0 := hr.left
  have hr1 := hr.right.left
  have hb : r ≲[b] 1 := .of_le (hr0.mono le_of_lt) hr1
  have hj := h r hr0 hr1
    ⟨hg.mono (dilation_cd · _), .of_le (.of_forall (jnorm_nonneg ..)) hr.right.right.left⟩
  have hs : r ≲[b] r ^ 2 :=
    .trans (.of_le (hr0.mono le_of_lt) hr.right.right.right) (hj.bound.add .rfl)
  have hr' : r⁻¹ ≲[b] 1 := by
    refine .trans (.of_ev_eq ?_) ((hs.mul (.refl (r ^ 2)⁻¹)).trans (.of_ev_eq ?_))
    · filter_upwards [hr0] with i hi
      rw [sq, mul_inv, mul_inv_cancel_left₀ hi.ne']
    · exact hr0.mono fun hi => mul_inv_cancel₀ (pow_ne_zero 2 hi.ne')
  have hr'' : (r ^ 2)⁻¹ ≲[b] 1 := by simpa only [inv_pow, one_pow] using hr'.pow 2
  have hb' : r ^ 2 ≲[b] 1 := by simpa only [one_pow] using hb.pow 2
  apply ((dilation hr'').comp_left
    ((hj.mono hb').congr_point (.of_forall (smul_zero _).symm)) hp).congr
  filter_upwards [hr0] with i hi
  exact Eventually.of_forall fun z => congrArg g (smul_inv_smul₀ (pow_ne_zero _ hi.ne') z).symm

/-- Gain quadratic smallness composing into a map vanishing to second order. -/
private theorem quad_comp {f : Hy (E → F)} (hp : b.PowClosed k)
    (hf : JetAt b k 1 f 0)
    (hz : Ev (f 0 = 0 ∧ fderiv ℝ f 0 = 0))
    {r : Hy ℝ} (hr : Ev (0 < r)) (hr' : Ev (r ≤ 1))
    {g : Hy (X → E)} (hg : JetAt b k r g 0) (hg0 : Ev (g 0 = 0)) :
    JetAt b k (r ^ 2) (fun z => f (g z)) 0 := by
  have hfs : JetAt b k (r ^ 2) (fun y => f (r • y)) 0 := by
    refine .of_bound (.mul_right .rfl hf.bound) ?_
    filter_upwards [hf.cd, hz, hr, hr'] with i hi hz hr hr'
    refine ⟨dilation_cd hi _, shrink_jet _ _ _ ?_ hr hr'⟩
    rintro (_|_|i) h
    · rw [norm_iteratedFDeriv_zero, hz.1, norm_zero]
    · rw [norm_iteratedFDeriv_one, hz.2, norm_zero]
    · omega
  have hgs : JetAt b k 1 (fun z => r⁻¹ • g z) 0 :=
    (hg.const_smul .rfl).mono (.of_ev_eq (hr.mono fun hi => inv_mul_cancel₀ hi.ne'))
  have he : Ev ((0 : E) = r⁻¹ • g 0) := hg0.mono fun hi => by rw [hi, smul_zero]
  apply (hgs.comp_left (hfs.congr_point he) hp).congr
  filter_upwards [hr] with i hi
  exact Eventually.of_forall fun z => congrArg f (smul_inv_smul₀ hi.ne' _).symm

private theorem implicit_zero (hp : b.PowClosed k)
    {R : Hy (X × E → F)} (hj : JetAt b k 1 R 0)
    {L : Hy (X × E →L[ℝ] F)} (hd : Ev (HasFDerivAt R L 0)) (hb : ‖L‖ ≲[b] 1)
    (hi : UnitOn b (L ∘L inr ℝ X E))
    {g : Hy (X → E)} (hc : Ev (ContDiffAt ℝ k g 0)) (hz : Ev (g 0 = 0))
    (he : Ev (∀ᶠ z in 𝓝 0, R (z, g z) = 0)) :
    JetAt b k 1 g 0 := by
  let f : Hy (X × E → F) := fun y => L y - R y
  have hf : JetAt b k 1 f 0 :=
    (JetAt.of_clm hb (by simp only [map_zero, norm_zero]; exact .zero)).sub hj
  have hf0 : Ev (f 0 = 0 ∧ fderiv ℝ f 0 = 0) := by
    filter_upwards [hd, hz, he] with i hd hz he
    have he' := he.self_of_nhds
    rw [hz] at he'
    have hf' : HasFDerivAt f (L - L) 0 := L.hasFDerivAt.sub hd
    exact ⟨sub_eq_zero.mpr ((map_zero L).trans he'.symm), hf'.fderiv.trans (sub_self _)⟩
  refine via_improvement hp hc hz fun r hr hr' hg => ?_
  have hs := dilation (k := k) (X := X) (Budget.Bound.refl (b := b) (r ^ 2))
  have hrr : r ^ 2 ≲[b] r := by
    simp only [sq]
    exact .mul_left (.of_le (hr.mono le_of_lt) hr') .rfl
  have h₁ := quad_comp hp hf hf0 hr hr' ((hs.mono hrr).prodMk hg)
    (hz.mono fun hz => by rw [smul_zero, hz]; rfl)
  have h₂ := ((hs.prodMk (JetAt.zero (F := E))).clm_comp hb)
  simp only [one_mul] at h₂
  have h₃ := (h₁.sub h₂).clm_comp hi.bound
  simp only [one_mul] at h₃
  apply h₃.congr
  filter_upwards [he, hi.isInvertible] with i he hi
  have hs' : Tendsto (fun z : X => r ^ 2 • z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      ((show Continuous (fun z : X => r ^ 2 • z) from
        continuous_const.smul continuous_id').tendsto 0)
  filter_upwards [hs'.eventually he] with z he
  dsimp only [f]
  rw [he, sub_zero, ← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
  exact (hi.inverse_apply_self _).symm

end

variable [CompleteSpace X] [CompleteSpace E] [CompleteSpace F]

/-- A continuous-at-base germ of roots has bounded jets there (modulo
the constant coefficient) if the residual has bounded jets and its derivative
in the second variable is invertible with bounded inverse. -/
theorem JetAt.implicit_hyper
    {R : Hy (X × E → F)} {g : Hy (X → E)} {x : Hy X} {k : Hy ℕ}
    (h : JetAt b k 1 R (x, g x)) (hk : Ev (1 ≤ k))
    (hd : UnitOn b (fderiv ℝ R (x, g x) ∘L .inr ℝ X E))
    (hc : Ev (ContinuousAt g x)) (hr : Ev (∀ᶠ z in 𝓝 x, R (z, g z) = 0))
    (hp : b.PowClosed k) :
    JetAt b k 1 (fun z => g z - g x) x := by
  have hk' : Ev ((k : WithTop ℕ∞) ≠ 0) := hk.mono fun hi => by
    exact_mod_cast Nat.ne_zero_of_lt hi
  let p : Hy (X × E) := (x, g x)
  have hj : JetAt b k 1 (fun y => R (p + y)) 0 :=
    comp_add_left _ (h.congr_point (.of_forall (add_zero _).symm))
  have hf : JetAt b k 1 (fun z => g (x + z) - g x) 0 := by
    refine implicit_zero hp hj ?_ ?_ hd ?_ (.of_forall ?_) ?_
    · filter_upwards [hj.cd, hk'] with i hi hk
      have hv := (hi.differentiableAt hk).hasFDerivAt
      rw [fderiv_comp_add_left, add_zero] at hv
      exact hv
    · exact major (hk.mono fun hi => fderiv_le_jnorm hi) h.bound
    · filter_upwards [h.cd, hk', hd.isInvertible, hc, hr] with i hi hk hd hc hr
      have hg : ContDiffAt ℝ k g (x + 0) := by
        rw [add_zero]
        exact (implicit_reg hi hk hd hc hr).1
      exact (hg.comp (f := fun z => x + z) _ (contDiffAt_const.add contDiffAt_id)).sub
        contDiffAt_const
    · intro; rw [add_zero, sub_self]
    · filter_upwards [hr] with i hi
      have ht : Tendsto (fun z => x + z) (𝓝 0) (𝓝 x) := by
        simpa only [add_zero] using (continuous_const_add x).tendsto 0
      simpa only [p, Prod.mk_add_mk, add_sub_cancel] using ht.eventually hi
  simpa only [add_neg_cancel_left] using
    (hf.congr_point (.of_forall (neg_add_cancel x).symm)).comp_add_left (-x)

theorem JetAt.implicit
    {R : Hy (X × E → F)} {g : Hy (X → E)} {x : Hy X} {k : ℕ}
    (h : JetAt b k 1 R (x, g x)) (hk : 1 ≤ k)
    (hd : UnitOn b (fderiv ℝ R (x, g x) ∘L .inr ℝ X E))
    (hc : Ev (ContinuousAt g x)) (hr : Ev (∀ᶠ z in 𝓝 x, R (z, g z) = 0)) :
    JetAt b k 1 (fun z => g z - g x) x :=
  h.implicit_hyper (ev_const.mpr hk) hd hc hr (.const _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

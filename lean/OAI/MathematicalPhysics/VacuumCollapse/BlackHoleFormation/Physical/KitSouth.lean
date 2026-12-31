module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Low order extension through the reflected vertex
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Straight cone as a regular zero set away from the vertex
-/

@[expose] public section

open SmoothBranching.NP

namespace Disk

variable {x : V 4}

lemma time (hx : x ∈ cone) (hne : x ≠ 0) : 0 < x 0 := by
  change rad (sp x) ≤ _ at hx
  rcases ((rad_nonneg _).trans hx).eq_or_lt with h | h
  · exfalso; apply hne
    have hs := rad_eq_zero.mp (le_antisymm (hx.trans_eq h.symm) (rad_nonneg _))
    rw [← tx_sp x, ← h, hs]; simp
  · exact h

lemma time_inside (hx : x ∈ inside) : 0 < x 0 :=
  (rad_nonneg _).trans_lt hx.1

lemma open_inside : IsOpen inside :=
  (isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply _)).inter
    (isOpen_lt (continuous_apply _) continuous_const)

def gap (x : V 4) := x 0 - rad (sp x)

lemma cd {k : ℕ∞ω} (hx : x ∈ scri) (hne : x ≠ 0) : ContDiffAt ℝ k gap x :=
  (contDiff_apply ℝ ℝ _).contDiffAt.sub
    ((contDiffAt_rad (rad_pos_iff.mp (hx.1.symm ▸ (time hx.1.le hne)))).comp x contDiff_sp.contDiffAt)

lemma pd_zero (hx : x ∈ scri) (hne : x ≠ 0) : pd 0 gap x = 1 := by
  have e := hasDerivAt_tx_left (show DifferentiableAt ℝ gap (tx (x 0) (sp x)) by
    rw [tx_sp]; exact (cd hx hne).differentiableAt one_ne_zero)
  rw [tx_sp] at e
  exact e.unique (by simpa [gap] using (hasDerivAt_id' (x 0)).sub_const (rad (sp x)))

lemma submersion (hx : x ∈ scri) (hne : x ≠ 0) : fderiv ℝ gap x ≠ 0 :=
  fun h => by simpa [pd, h] using pd_zero hx hne

/-- One-sided version of quotient positivity. -/
lemma divide_pos {u v : V 4 → ℝ}
    (cu : ContDiffAt ℝ 1 u x) (cv : ContDiffAt ℝ 1 v x)
    (du : fderiv ℝ u x ≠ 0) (dv : fderiv ℝ v x ≠ 0)
    (hz : u x = 0)
    (he : ∀ᶠ y in 𝓝 x, u y = 0 → v y = 0)
    (hs : ∀ᶠ y in 𝓝 x, 0 < u y → 0 ≤ v y) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ v x = c • fderiv ℝ u x := by
  have e := Division.fderiv_eq_quot_smul cu hz du (cv.differentiableAt one_ne_zero) he
  refine ⟨_, ?_, e⟩
  by_contra! h
  rcases h.eq_or_lt with h | h
  · exact dv (by rw [e, h, zero_smul])
  · apply du; apply IsLocalMax.fderiv_eq_zero
    filter_upwards [he, hs, (Division.continuousAt_quot cu cv du he).eventually (gt_mem_nhds h)]
      with y he hs hn
    rw [hz]
    by_contra! hp
    exact (hs hp).not_gt ((Division.quot_mul he).symm.trans_lt (mul_neg_of_neg_of_pos hn hp))

lemma sign {v : V 4 → ℝ}
    (hx : x ∈ scri) (hne : x ≠ 0)
    (cv : ContDiffAt ℝ 1 v x) (dv : fderiv ℝ v x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, y ∈ scri → v y = 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ inside → 0 ≤ v y) :
    ∀ᶠ y in 𝓝 x, (0 ≤ v y ↔ y ∈ cone) ∧ (0 < v y ↔ y ∈ inside) := by
  have et : ∀ᶠ y in 𝓝 x, y 0 < topTime :=
    (continuous_apply _).continuousAt.eventually (gt_mem_nhds hx.2)
  have cu := cd (k := 1) hx hne
  have du := submersion hx hne
  have hz : gap x = 0 := sub_eq_zero.mpr hx.1.symm
  have hi : ∀ᶠ y in 𝓝 x, gap y = 0 → v y = 0 := by
    filter_upwards [et, he] with y ht he h
    exact he ⟨(sub_eq_zero.mp h).symm, ht⟩
  obtain ⟨c, hc, hd⟩ := divide_pos cu cv du dv hz hi (by
    filter_upwards [et, hs] with y ht hs h
    exact hs ⟨sub_pos.mp h, ht⟩)
  filter_upwards [et, Division.eventually_pos_mul cu cv du hz hi hc hd]
  rintro y ht ⟨_, hp, eq⟩
  rw [eq, mul_nonneg_iff_of_pos_left hp, mul_pos_iff_of_pos_left hp]
  exact ⟨sub_nonneg, sub_pos.trans (by simp [inside, ht])⟩

end Disk

end

/-!
## Finite-order pasting with angular cutoffs

A function vanishing through order k can be multiplied by a degree
zero cutoff without losing regularity. Use the characterisation by
dilations converging in C^k off the origin. For extension *through*
the origin use uniformity on compact annuli.
-/

section

open Metric

namespace Angular

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- vanishing jet (used with C^k) -/
@[expose] public def Vanishes {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (f : E → Y) : Prop :=
  match k with
  | 0 => f 0 = 0
  | k + 1 => f 0 = 0 ∧ Vanishes k (fderiv ℝ f)

@[expose] public def blow (k : ℕ) (f : E → F) (t : ℝ) (x : E) :=
  t⁻¹ ^ k • f (t • x)

variable {k : ℕ} {f : E → F}
local notation "L" => 𝓝[>] (0 : ℝ)

lemma diff {t : ℝ} (ht : t ≠ 0) {x : E} (hd : DifferentiableAt ℝ f (t • x)) :
    HasFDerivAt (blow (k + 1) f t) (blow k (fderiv ℝ f) t x) x := by
  have e := hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
  refine (e.const_smul (t⁻¹ ^ (k + 1))).congr_fderiv ?_
  ext v
  rw [blow, smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, pow_succ, mul_smul, inv_smul_smul₀ ht]

lemma shrink (x : E) : Tendsto (fun z => z.1 • z.2) (L ×ˢ 𝓝 x) (𝓝 0) := by
  simpa only [zero_smul] using
    (tendsto_fst.mono_right (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).smul
      (tendsto_snd (g := 𝓝 x))

omit [NormedSpace ℝ E] in
lemma pos (x : E) : ∀ᶠ z in L ×ˢ 𝓝 x, 0 < z.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

variable [ProperSpace E]

lemma from_d {f : ℝ → E → F} {g : ℝ → E → E →L[ℝ] F}
    (hf : ∀ x, ∀ᶠ z in L ×ˢ 𝓝 x, HasFDerivAt (f z.1) (g z.1 z.2) z.2)
    (hg : ∀ x, Tendsto (fun z => g z.1 z.2) (L ×ˢ 𝓝 x) (𝓝 0))
    (h0 : ∀ t, f t 0 = 0) (x : E) :
    Tendsto (fun z => f z.1 z.2) (L ×ˢ 𝓝 x) (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_gt ‖x‖
  have hp := (norm_nonneg x).trans_lt hR
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ev : ∀ᶠ t in L, ∀ y ∈ closedBall 0 R,
      HasFDerivAt (f t) (g t y) y ∧ ‖g t y‖ ≤ ε / R :=
    (isCompact_closedBall _ _).eventually_all fun y _ =>
      (hf y).and ((hg y).norm.eventually (ge_mem_nhds (by simpa using div_pos hε hp)))
  filter_upwards [tendsto_fst.eventually ev,
    tendsto_snd.norm.eventually (gt_mem_nhds hR)] with z hz hz'
  rw [dist_eq_norm_sub, ← h0 z.1]
  exact ((convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y hy => (hz y hy).1.hasFDerivWithinAt)
    (fun y hy => (hz y hy).2) (mem_closedBall_self hp.le) (by simpa using hz'.le)).trans_lt (by
      rw [sub_zero]
      exact (mul_lt_mul_of_pos_left hz' (div_pos hε hp)).trans_eq
        (div_mul_cancel₀ _ hp.ne'))

public lemma blows (hc : ContDiffAt ℝ k f 0) (hv : Vanishes k f) (x : E) :
    TendsCAt k L (blow k f) (fun _ => 0) x := by
  induction k generalizing F x with
  | zero =>
    have ht := ((tendsCAt_const (n := 0) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      : TendsCAt 0 L (fun t _ => t) (fun _ => 0) x)
    have h := ht.smul (contDiffAt_id.tendsCAt)
    simp only [id_eq, zero_smul] at h
    simp only [Nat.cast_zero] at hc ⊢
    rw [Vanishes] at hv
    unfold blow
    simpa only [pow_zero, one_smul, hv] using h.andThen hc.tendsCAt
  | succ k ih =>
    rw [Vanishes] at hv
    have h := ih (hc.fderiv_right (by simp : (k : ℕ∞ω) + 1 ≤ (k.succ : ℕ∞ω))) hv.2
    have d (x : E) : ∀ᶠ z in L ×ˢ 𝓝 x, HasFDerivAt (blow (k + 1) f z.1)
        (blow k (fderiv ℝ f) z.1 z.2) z.2 := by
      filter_upwards [pos x, (shrink x).eventually (hc.eventually (by simp))] with z hp hd
      exact diff hp.ne' (hd.differentiableAt (by simp))
    exact .succ_of_hasFDerivAt
      (from_d d (fun x => (h x).tendsto) (by simp [blow, hv.1]) x)
      (d x) (.of_forall fun _ => hasFDerivAt_const _ _) (h x)

/-- Test a punctured germ on unit directions, locally uniformly. -/
public lemma from_sphere {P : E → Prop}
    (h : ∀ x : E, ‖x‖ = 1 → ∀ᶠ z in L ×ˢ 𝓝 x, P (z.1 • z.2)) :
    ∀ᶠ x in 𝓝 (0 : E), x ≠ 0 → P x := by
  have hs : ∀ᶠ t in L, ∀ y ∈ sphere (0 : E) 1, P (t • y) :=
    (isCompact_sphere _ _).eventually_all fun x hx => h x (by simpa using hx)
  have ht : Tendsto (fun x : E => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0 : E))).norm.tendsto
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hs)] with x hx hn
  have hpos := norm_pos_iff.mpr hn
  have hs' : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn]
  simpa only [smul_inv_smul₀ hpos.ne'] using hx hpos _ hs'

lemma zero {X : Type*} [TopologicalSpace X] [Zero X] {g : E → X} (h0 : g 0 = 0)
    (h : ∀ x : E, x ≠ 0 → Tendsto (fun z => g (z.1 • z.2)) (L ×ˢ 𝓝 x) (𝓝 0)) :
    Tendsto g (𝓝 0) (𝓝 0) := by
  intro s hs
  have a : ∀ᶠ y in 𝓝 (0 : E), y ≠ 0 → g y ∈ s :=
    from_sphere fun x hx => h x (norm_pos_iff.mp (by rw [hx]; exact one_pos)) hs
  change ∀ᶠ y in 𝓝 (0 : E), g y ∈ s
  filter_upwards [a] with y hy
  rcases eq_or_ne y 0 with rfl | hne
  · exact h0.symm ▸ mem_of_mem_nhds hs
  exact hy hne

lemma diff_zero (h0 : f 0 = 0)
    (h : ∀ x : E, x ≠ 0 →
      Tendsto (fun z => blow (k + 1) f z.1 z.2) (L ×ˢ 𝓝 x) (𝓝 0)) :
    HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_zero, h0, zero_apply]
  refine zero (by simp) ?_
  intro x hx
  have ht : Tendsto Prod.fst (L ×ˢ 𝓝 x) (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hn := (tendsto_snd (f := L)).norm.inv₀ (norm_ne_zero_iff.mpr hx)
  have e := ((ht.pow k).mul hn).mul (h x hx).norm
  rw [norm_zero, mul_zero] at e
  refine e.congr' ?_
  filter_upwards [pos x] with z hp
  rw [blow, norm_smul, norm_smul]
  rw [norm_pow, norm_inv, Real.norm_eq_abs, abs_of_pos hp, pow_succ, mul_inv,
    inv_pow, mul_right_comm (z.1 ^ k), ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
  rw [one_mul]
  ac_rfl

public lemma recover (h0 : f 0 = 0)
    (hc : ∀ᶠ x in 𝓝 (0 : E), x ≠ 0 → ContDiffAt ℝ k f x)
    (h : ∀ x : E, x ≠ 0 → TendsCAt k L (blow k f) (fun _ => 0) x) :
    ContDiffAt ℝ k f 0 ∧ Vanishes k f := by
  induction k generalizing F with
  | zero =>
    rw [Vanishes, Nat.cast_zero, contDiffAt_zero]
    have c : ContinuousAt f 0 := by
      rw [ContinuousAt, h0]
      exact zero h0 fun x hx => by simpa [blow] using (h x hx).tendsto
    refine ⟨⟨_, hc, fun y hy => ?_⟩, h0⟩
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_ne y 0 with rfl | hne
    · exact c
    · exact (hy hne).continuousAt
  | succ k ih =>
    have df := diff_zero h0 (fun x hx => (h x hx).tendsto)
    have hd : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℝ f x := by
      filter_upwards [hc] with y hy
      rcases eq_or_ne y 0 with rfl | hne
      · exact df.differentiableAt
      · exact (hy hne).differentiableAt (by simp)
    have e (x : E) (hx : x ≠ 0) :
        TendsCAt k L (blow k (fderiv ℝ f)) (fun _ => 0) x := by
      refine ((h x hx).fderiv_right (by simp)).congr ?_ ?_
      · filter_upwards [pos x, (shrink x).eventually hd] with z hp hz
        exact (diff hp.ne' hz).fderiv
      · exact .of_forall fun _ => by simp
    obtain ⟨c, v⟩ := ih df.fderiv
      (hc.mono fun _ hx hne => (hx hne).fderiv_right (by simp)) e
    rw [Vanishes, Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨⟨_, ⟨_, hd, fun _ h => h.hasFDerivAt⟩, c⟩, h0, v⟩

/-- Pasting lemma at the corner point. The cutoff needn't have any
regularity there. -/
public lemma paste (hc : ContDiffAt ℝ k f 0) (hv : Vanishes k f)
    {χ : E → ℝ} (hχ : ∀ x, x ≠ 0 → ContDiffAt ℝ k χ x)
    (hom : ∀ t : ℝ, 0 < t → ∀ x, χ (t • x) = χ x) :
    ContDiffAt ℝ k (fun x => χ x • f x) 0 ∧ Vanishes k (fun x => χ x • f x) := by
  apply recover
  · have h0 : f 0 = 0 := by
      cases k with
      | zero => simpa only [Vanishes] using hv
      | succ _ => rw [Vanishes] at hv; exact hv.1
    rw [h0, smul_zero]
  · exact (hc.eventually (by simp)).mono fun x h hx => (hχ x hx).smul h
  · intro x hx
    refine ((hχ x hx).tendsCAt.smul (blows hc hv x)).congr ?_ ?_
    · filter_upwards [pos x] with z hz
      rw [blow, blow, hom _ hz, smul_comm]
    · exact .of_forall fun _ => smul_zero _

end Angular

end

/-!
## Reflecting a metric through first order

In normal coordinates, reflection would use F(x) = −x. For common-jet
pasting we only need that map's two-jet in our coordinates; write it
directly with the Christoffel correction.
-/

section

open SmoothBranching.Coord

namespace Mirror
variable {n : ℕ} (g : V n → Mat n n)

def christ0 : V n →L[ℝ] V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℝ (christApply g 0)
        (christApply_add_left g _) (christApply_smul_left g _)
        (christApply_add_right g _) (fun t x => christApply_smul_right g _ x t)))

def reflect (x : V n) := -x - christ0 g x x

lemma cd : ContDiff ℝ ∞ (reflect g) :=
  contDiff_id.neg.sub ((christ0 g).contDiff.clm_apply contDiff_id)

lemma zero : reflect g 0 = 0 := by simp [reflect]

local notation "I" => ContinuousLinearMap.id ℝ (V n)
variable [CurvatureAPI] {g} (hg : IsMetricAt 1 g 0)
include hg

lemma d : fderiv ℝ (reflect g) = fun x => -I - (2 : ℝ) • christ0 g x := by
  funext x
  refine ((hasFDerivAt_id (𝕜 := ℝ) x).neg.sub
    ((christ0 g).hasFDerivAt.clm_apply (hasFDerivAt_id x))).fderiv.trans ?_
  exact congrArg (-I - ·) (by
    apply ContinuousLinearMap.ext; intro v
    change christApply g 0 x v + christApply g 0 v x = (2 : ℝ) • christApply g 0 x v
    rw [two_smul, hg.christApply_symm v x])

lemma minus (v) : fderiv ℝ (reflect g) 0 v = -v := by simp [d hg]

lemma dd (u v) : fderiv ℝ (fderiv ℝ (reflect g)) 0 u v =
    -((2 : ℝ) • christApply g 0 u v) := by
  rw [d hg]
  have h := (((christ0 g).hasFDerivAt (x := 0)).const_smul (2 : ℝ)).const_sub (-I)
  exact ((DFunLike.congr_fun (DFunLike.congr_fun h.fderiv u) v))

lemma det : (jacmat (reflect g) 0).det ≠ 0 := by
  rw [← mulVec_injective_iff_det_ne]
  intro u v e
  rw [jacmat_mulVec, jacmat_mulVec, minus hg, minus hg] at e
  exact neg_injective e

lemma value : pullback (reflect g) g 0 = g 0 := by
  apply bil_ext
  intro u v
  rw [bil_pullback, jacmat_mulVec, jacmat_mulVec, minus hg, minus hg,
    zero, bil_neg_left, bil_neg_right, neg_neg]

omit [CurvatureAPI] in
lemma met' : IsMetricAt 1 g (reflect g 0) := by rwa [zero]

lemma met : IsMetricAt 1 (pullback (reflect g) g) 0 :=
  (met' hg).pullback ((cd g).contDiffAt.of_le (by decide)) (det hg)

lemma christ (u v) : christApply (pullback (reflect g) g) 0 u v = christApply g 0 u v := by
  have e := (met' hg).christApply_pullback ((cd g).contDiffAt.of_le (by decide)) (det hg) u v
  rw [jacmat_mulVec, jacmat_mulVec, jacmat_mulVec, minus hg, minus hg, minus hg, zero,
    christApply_neg_left, christApply_neg_right, neg_neg, fderiv_jacmat_mulVec,
    dd hg, two_smul, neg_add, ← add_assoc, add_neg_cancel, zero_add] at e
  exact neg_injective e

lemma deriv : fderiv ℝ (pullback (reflect g) g) 0 = fderiv ℝ g 0 :=
  ContinuousLinearMap.ext fun _ => bil_ext fun _ _ => by
    rw [(met hg).bil_fderiv, christ hg, christ hg, value hg, hg.bil_fderiv]

lemma vanish :
    Angular.Vanishes 1 (fun x => pullback (reflect g) g x - g x) := by
  rw [Angular.Vanishes, Angular.Vanishes]
  exact ⟨sub_eq_zero.mpr (value hg),
    (fderiv_fun_sub ((met hg).contDiffAt.differentiableAt one_ne_zero)
      (hg.contDiffAt.differentiableAt one_ne_zero)).trans (sub_eq_zero.mpr (deriv hg))⟩

omit [CurvatureAPI] hg in
lemma vanish_two {u v : V n → ℝ}
    (cu : ContDiffAt ℝ 2 u 0) (cv : ContDiffAt ℝ 2 v 0) :
    Angular.Vanishes 2 (fun x => u x - v x) ↔
      u 0 = v 0 ∧ fderiv ℝ u 0 = fderiv ℝ v 0 ∧
        fderiv ℝ (fderiv ℝ u) 0 = fderiv ℝ (fderiv ℝ v) 0 := by
  have e : fderiv ℝ (fun x => u x - v x) =ᶠ[𝓝 0] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [cu.eventually (by decide), cv.eventually (by decide)] with x hu hv
    exact fderiv_fun_sub (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide))
  rw [Angular.Vanishes, Angular.Vanishes, Angular.Vanishes, e.self_of_nhds, e.fderiv_eq,
    fderiv_sub ((cu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      ((cv.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero),
    Pi.sub_apply, sub_eq_zero, sub_eq_zero, sub_eq_zero]

lemma exists_map {Ω : V n → ℝ} (c : ContDiffAt ℝ 2 Ω 0)
    (hd : fderiv ℝ Ω 0 = 0) :
    ∃ F : V n → V n, ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      (∀ v, fderiv ℝ F 0 v = -v) ∧ (jacmat F 0).det ≠ 0 ∧
      Angular.Vanishes 1 (fun x => pullback F g x - g x) ∧
      Angular.Vanishes 2 (fun x => Ω (F x) - Ω x) := by
  refine ⟨_, cd g, zero g, minus hg, det hg, vanish hg, ?_⟩
  have c' : ContDiffAt ℝ 2 Ω (reflect g 0) := by rwa [zero]
  have cf := (cd g).contDiffAt (x := 0) |>.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  apply (vanish_two (c'.comp _ cf) c).mpr
  refine ⟨by simp only [Function.comp_apply, zero], ?_, ?_⟩
  · rw [fderiv_comp _ (c'.differentiableAt (by decide)) (cf.differentiableAt (by decide)),
      zero, hd]
    rfl
  · ext u v
    rw [fderiv_fderiv_comp c' cf, minus hg, minus hg, zero, hd, zero_apply, zero_add,
      map_neg, map_neg, neg_apply, neg_neg]

end Mirror

end

/-!
## Sign control from a critical Hessian

Suppose the defining function vanishes along the north cone.
Near the vertex, positivity implies either the inside, or a strictly
southern direction (`Apex.sign`). To see this uniformly even at grazing
angles, use a vertical secant between each point y and its north cone
projection q y. The doubled secant A is an exact multiplier taking
`time − radius` to (twice) the function; to leading order it's a positive
multiple of `time + radius`.

Compute its scaling limit without differentiating the projection: write
the secant via a joint C¹ difference factor S(y, q), and add the
transposed version. The leading terms therefore only use dS on diagonal
vectors, controlled directly by the Hessian.
-/

section

open SmoothBranching.NP

namespace Wedge
variable {f : V 4 → ℝ}

local notation "R" => fun x : V 4 => rad (sp x)
local notation "L" => 𝓝[>] (0 : ℝ)
local notation "d" => fderiv ℝ

public structure Apex (f : V 4 → ℝ) : Prop where
  cd : ContDiffAt ℝ 2 f 0
  zero : ∀ᶠ x in 𝓝 (0 : V 4), x ∈ scri → f x = 0
  crit : d f 0 = 0
  second : ∃ c : ℝ, c < 0 ∧ ∀ x y, d (d f) 0 x y = c * bil (eta 4) x y

lemma either {g h : V 4 → ℝ}
    (test : ∀ x : V 4, ∃ a b,
      Tendsto (fun z => z.1⁻¹ * g (z.1 • z.2)) (L ×ˢ 𝓝 x) (𝓝 a) ∧
      Tendsto (fun z => z.1⁻¹ * h (z.1 • z.2)) (L ×ˢ 𝓝 x) (𝓝 b) ∧
      (a ≤ 0 → b ≤ 0 → x = 0)) :
    ∀ᶠ y in 𝓝 (0 : V 4), y ≠ 0 → 0 < g y ∨ 0 < h y := by
  apply Angular.from_sphere
  intro x hx
  obtain ⟨a, b, p, q, h⟩ := test x
  rcases lt_or_ge 0 a with t | t
  · filter_upwards [Angular.pos x, p.eventually (lt_mem_nhds t)] with z hp hz
    exact .inl (pos_of_mul_pos_right hz (inv_pos.mpr hp).le)
  have t' : 0 < b := lt_of_not_ge fun hb => by simp [h t hb] at hx
  filter_upwards [Angular.pos x, q.eventually (lt_mem_nhds t')] with z hp hz
  exact .inr (pos_of_mul_pos_right hz (inv_pos.mpr hp).le)

def sep (x : V 4) := rad (sp x) + 2 * x 0

lemma zero (x : V 4) (t : x 0 = 0) (r : rad (sp x) = 0) : x = 0 := by
  rw [← tx_sp x, t, rad_eq_zero.mp r]
  simp

lemma sep_lim (x : V 4) :
    Tendsto (fun z => z.1⁻¹ * sep (z.1 • z.2)) (L ×ˢ 𝓝 x) (𝓝 (sep x)) := by
  have c : Continuous sep :=
    (continuous_rad.comp continuous_sp).add (continuous_const.mul (continuous_apply _))
  refine (c.continuousAt.tendsto.comp tendsto_snd).congr' ?_
  filter_upwards [Angular.pos x] with z hp
  rw [sep, sp_smul, rad_smul, abs_of_pos hp, Pi.smul_apply, smul_eq_mul,
    mul_left_comm 2, ← mul_add, inv_mul_cancel_left₀ hp.ne']
  rfl

lemma slope {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiffAt ℝ 1 g 0) (h0 : g 0 = 0)
    {x : V 4} {v : V 4 → E} (c : Continuous v) :
    Tendsto (fun z => z.1⁻¹ • g (z.1 • v z.2)) (L ×ˢ 𝓝 x) (𝓝 (d g 0 (v x))) := by
  have ht : Tendsto Prod.fst (L ×ˢ 𝓝 x) (𝓝[≠] (0 : ℝ)) :=
    tendsto_fst.mono_right (nhdsWithin_mono _ (fun y hy => (show 0 < y from hy).ne'))
  simpa only [zero_add, h0, sub_zero, Function.comp_apply] using
    hg.tendsCAt.tendsto_slope tendsto_const_nhds (c.continuousAt.tendsto.comp tendsto_snd) ht

lemma turn {F : V 4 → V 4} (hc : ContDiffAt ℝ 1 F 0)
    (h0 : F 0 = 0) (hd : ∀ x, d F 0 x = -x) :
    ∀ᶠ y in 𝓝 (0 : V 4), y ≠ 0 → 0 < sep y ∨ 0 < F y 0 := by
  refine either fun x => ⟨_, -(x 0), sep_lim x, ?_, ?_⟩
  · have h := slope hc h0 (x := x) continuous_id
    rw [hd] at h
    exact (continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp h
  · unfold sep
    intro h n
    apply zero <;> linarith only [h, n, rad_nonneg (sp x)]

def q (x : V 4) := tx (rad (sp x)) (sp x)
lemma cq : Continuous q := (continuous_rad.comp continuous_sp).tx continuous_sp

namespace Apex
variable (h : Apex f)
include h

omit h in
lemma time : ∀ᶠ y in 𝓝 (0 : V 4), y 0 < topTime :=
  (continuous_apply _).continuousAt.eventually (gt_mem_nhds (by norm_num [topTime]))

lemma gap :
    ∃ (A : V 4 → ℝ) (c : ℝ), c < 0 ∧
      (∀ᶠ y in 𝓝 0, (y 0 - R y) * A y = 2 * f y) ∧
      ∀ x : V 4, Tendsto (fun z => z.1⁻¹ * A (z.1 • z.2)) (L ×ˢ 𝓝 x) (𝓝 (c * -(x 0 + R x))) := by
  obtain ⟨K, ⟨k, kc⟩, m⟩ := (compact_basis_nhds _).mem_iff.mp (h.cd.eventually (by decide))
  obtain ⟨S, cs, eq, dia⟩ := PDE.exists_secant 1 kc (fun _ hx => m hx)
  have s0 : S 0 = 0 := (dia 0 (mem_of_mem_nhds k)).trans h.crit
  let e : V 4 := Pi.single 0 1
  let A y := (S (y, q y) + S (q y, y)) e
  obtain ⟨c, hc, he⟩ := h.second
  refine ⟨A, c, hc, ?_, fun x => ?_⟩
  · have sq : Tendsto q (𝓝 0) (𝓝 0) := by simpa [q] using cq.continuousAt.tendsto (x := 0)
    filter_upwards [k, sq.eventually ((h.zero.and time).and k)] with y ky hz
    have z := hz.1.1 ⟨by simp [q], hz.1.2⟩
    have s := eq y ky _ hz.2
    have t := eq _ hz.2 y ky
    have : y - q y = (y 0 - R y) • e := by
      funext i; induction i using Fin.cases <;> simp [q, sp, e]
    rw [z, sub_zero, this, map_smul, smul_eq_mul] at s
    rw [← neg_sub, z, sub_zero, ← neg_sub y, map_neg, this, map_smul, smul_eq_mul] at t
    unfold A
    rw [add_apply, mul_add, ← s, ← neg_injective t]
    exact (two_mul _).symm
  · have cd : ContDiffAt ℝ 1 S 0 := by simpa using cs.contDiffAt (x := 0)
    have a := (slope cd s0 (x := x) (continuous_id.prodMk cq)).add
      (slope cd s0 (cq.prodMk continuous_id))
    rw [← map_add] at a
    let v := x + q x
    have dd : d S 0 (v, v) = d (d f) 0 v := by
      have b := slope cd s0 (x := v) (continuous_id.prodMk continuous_id)
      have c := slope (h.cd.fderiv_right (by decide)) h.crit (x := v) continuous_id
      refine tendsto_nhds_unique b (c.congr' ?_)
      filter_upwards [(Angular.shrink v).eventually k] with z hz using
        congrArg (z.1⁻¹ • ·) (dia _ hz).symm
    simp only [id_eq] at a
    rw [show (x, q x) + (q x, x) = (v, v) from Prod.ext rfl (add_comm ..), dd] at a
    have b := (continuous_id.clm_apply (continuous_const (y := e))).continuousAt.tendsto.comp a
    have ht : d (d f) 0 v e = c * -(x 0 + R x) := by
      rw [he, bil_comm (isSymm_eta _), bil_eta_single_zero]
      rfl
    rw [← ht]
    refine b.congr' ?_
    filter_upwards [Angular.pos x] with z hp
    dsimp only [Function.comp_apply, id_eq, A]
    rw [← smul_add, smul_apply]
    have qs : q (z.1 • z.2) = z.1 • q z.2 := by
      unfold q; rw [sp_smul, rad_smul, abs_of_pos hp, tx_smul]
    rw [qs]; rfl

lemma sign : ∀ᶠ y in 𝓝 (0 : V 4), 0 < f y → y ∈ inside ∨ sep y < 0 := by
  obtain ⟨A, c, hc, eq, lim⟩ := h.gap
  have ev : ∀ᶠ y in 𝓝 (0 : V 4), y ≠ 0 → 0 < -sep y ∨ 0 < A y := by
    refine either fun x => ⟨-sep x, c * -(x 0 + R x), ?_, lim x, ?_⟩
    · simpa only [mul_neg] using (sep_lim x).neg
    · intro p b
      have r := le_of_not_gt (fun t : 0 < x 0 + R x =>
        b.not_gt (mul_pos_of_neg_of_neg hc (neg_neg_of_pos t)))
      unfold sep at p
      apply Wedge.zero <;> linarith only [p, r, rad_nonneg (sp x)]
  filter_upwards [ev, eq, time] with y hy e ty hp
  have p : 0 < (y 0 - R y) * A y := e.trans_gt (mul_pos (by norm_num) hp)
  have yn : y ≠ 0 := by rintro rfl; simp at p
  rcases hy yn with l | r
  · exact .inr (neg_pos.mp l)
  exact .inl ⟨sub_pos.mp ((mul_pos_iff_of_pos_right r).mp p), ty⟩

omit h in
public lemma mk_pd (cd : ContDiffAt ℝ 2 f 0)
    (zero : ∀ᶠ x in 𝓝 (0 : V 4), x ∈ scri → f x = 0)
    (crit : d f 0 = 0)
    (hs : ∃ c : ℝ, c < 0 ∧ ∀ i j : Fin 4, SmoothBranching.pd i (SmoothBranching.pd j f) 0 = c * eta 4 i j) : Apex f := by
  obtain ⟨c, hc, hess⟩ := hs
  have e : Coord.hessian (fun _ => eta 4) f 0 = c • eta 4 := by
    ext i j
    have dz : ∀ k, SmoothBranching.pd k f 0 = 0 := by simp [SmoothBranching.pd, crit]
    simp [Coord.hessian, dz, hess]
  refine ⟨cd, zero, crit, c, hc, fun x y => ?_⟩
  have eq := Coord.bil_hessian (g := fun _ => eta 4) cd x y
  rw [e, smul_bil, crit, zero_apply, sub_zero] at eq
  exact eq.symm

end Apex
end Wedge

end

/-!
## Tab fields on both temporal sides of the vertex

An angular cutoff blends to a reflected copy in the southern timelike sector.
This low-regularity construction is just to reuse gluing results which handle
every point of a tab uniformly, regardless of branch of the spacetime.
The smooth collar will use the original, unblended fields.
-/

open SmoothBranching.NP SmoothBranching.Coord

namespace South

@[expose] public section

def phys (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (x) := (Ω x)⁻¹ ^ 2 • g x

structure Vac (g : V 4 → Mat 4 4) (x : V 4) : Prop where
  met : IsMetricAt 40 g x
  ric : ricci g x = 0

structure Fit (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (x : V 4) : Prop where
  cd : ContDiffAt ℝ 1 g x
  sliced : Sliced (g x)
  factor : ContDiffAt ℝ 2 Ω x
  vac : 0 < Ω x → Vac (phys g Ω) x

end

variable {x : V 4} {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ}

public lemma Vac.congr (h : Vac g x)
    {h' : V 4 → Mat 4 4} (eq : h' =ᶠ[𝓝 x] g) : Vac h' x :=
  ⟨h.met.congr eq, (ricci_congr eq).trans h.ric⟩

public lemma Vac.smul (h : Vac g x) {r : ℝ} (hr : r ≠ 0) : Vac (r • g) x :=
  ⟨h.met.smul hr, by rw [ricci_smul hr, h.ric]⟩

public lemma phys_congr {g' : V 4 → Mat 4 4} {v : V 4 → ℝ}
    (hg : g =ᶠ[𝓝 x] g') (h : Ω =ᶠ[𝓝 x] v) :
    phys g Ω =ᶠ[𝓝 x] phys g' v := by
  filter_upwards [hg, h] with y he hv
  rw [phys, phys, he, hv]

lemma turn_vac [CurvatureAPI] {F : V 4 → V 4} (hc : ContDiff ℝ ∞ F)
    (hd : (jacmat F x).det ≠ 0) (hv : Vac (phys g Ω) (F x)) :
    Vac (phys (pullback F g) (Ω ∘ F)) x := by
  have e : phys (pullback F g) (Ω ∘ F) = pullback F (phys g Ω) :=
    funext fun _ => (smul_pull ..).symm
  rw [e]
  exact ⟨hv.met.pullback (hc.contDiffAt.of_le (by decide)) hd, by
    rw [(hv.met.of_le (by decide : (2 : ℕ∞ω) ≤ 40)).ricci_pullback
        (hc.contDiffAt.of_le (by decide)) hd, pullback, hv.ric, zero_pull]⟩

def χ (x : V 4) := Real.smoothTransition (-3 * dir x 0)

lemma χ_north (ht : 0 ≤ x 0) : χ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg (inv_nonneg.mpr (rad_nonneg _)) ht))

lemma χ_south (h : rad (sp x) < -(2 * x 0)) : χ x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have ht : x 0 < 0 := by linarith only [h, rad_nonneg (sp x)]
  have hx : x ≠ 0 := fun e => ht.ne (by rw [e]; rfl)
  have e : rad x ^ 2 = x 0 ^ 2 + rad (sp x) ^ 2 := by
    rw [rad_sq, rad_sq, dotProduct, Fin.sum_univ_succ, sq]; rfl
  change 1 ≤ -3 * ((rad x)⁻¹ * x 0)
  rw [mul_left_comm, le_inv_mul_iff₀ (rad_pos_iff.mpr hx), mul_one]
  refine le_of_sq_le_sq ?_ (by linarith only [ht])
  rw [e]
  linarith only [pow_le_pow_left₀ (rad_nonneg _) h.le 2, sq_nonneg (x 0)]

lemma χ_cd {k : ℕ} (x : V 4) (hx : x ≠ 0) : ContDiffAt ℝ (k : ℕ∞ω) χ x :=
  (Real.smoothTransition.contDiffAt (n := k)).comp _
    (contDiffAt_const.mul ((contDiff_apply ℝ ℝ _).contDiffAt.comp _ (contDiffAt_dir hx)))

lemma χ_hom (t : ℝ) (ht : 0 < t) (x : V 4) : χ (t • x) = χ x := by
  rw [χ, χ, dir_smul ht]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : V 4 → E}

def blend (u v : V 4 → E) (x : V 4) := u x + χ x • (v x - u x)

lemma blend_cd {k : ℕ} (cu : ContDiffAt ℝ (k : ℕ∞ω) u 0) (cv : ContDiffAt ℝ (k : ℕ∞ω) v 0)
    (he : Angular.Vanishes k (fun x => v x - u x)) :
    ContDiffAt ℝ (k : ℕ∞ω) (blend u v) 0 ∧ Angular.Vanishes k (fun x => blend u v x - u x) := by
  obtain ⟨c, h⟩ := Angular.paste (cv.sub cu) he χ_cd χ_hom
  exact ⟨cu.add c, by simpa only [blend, add_sub_cancel_left]⟩

lemma blend_eq (ht : 0 ≤ x 0) : blend u v x = u x := by
  rw [blend, χ_north ht, zero_smul, add_zero]

lemma blend_north (ht : 0 < x 0) : blend u v =ᶠ[𝓝 x] u := by
  filter_upwards [(continuous_apply _).continuousAt.eventually (le_mem_nhds ht)]
  exact fun _ hy => blend_eq hy

lemma blend_south (h : rad (sp x) < -(2 * x 0)) : blend u v =ᶠ[𝓝 x] v := by
  filter_upwards [((continuous_rad.comp continuous_sp).continuousAt.eventually_lt
    ((continuous_const.mul (continuous_apply _)).neg.continuousAt) h)]
    with y hy
  rw [blend, χ_south hy, one_smul, add_sub_cancel]

end

lemma apex_blend (h : Wedge.Apex Ω) {v : V 4 → ℝ} (cv : ContDiffAt ℝ 2 v 0)
    (he : Angular.Vanishes 2 (fun x => v x - Ω x)) :
    Wedge.Apex (blend Ω v) := by
  obtain ⟨cd, hv⟩ := blend_cd h.cd cv he
  obtain ⟨_, hd, hdd⟩ := (Mirror.vanish_two cd h.cd).mp hv
  exact ⟨cd,
    h.zero.mono (fun _ hy hs => (blend_eq ((rad_nonneg _).trans_eq hs.1)).trans (hy hs)),
    hd.trans h.crit, by rw [hdd]; exact h.second⟩

lemma blend_metric (m : IsMetricAt 1 g 0) (s : Sliced (g 0)) {g' : V 4 → Mat 4 4}
    (m' : IsMetricAt 1 g' 0) (he : Angular.Vanishes 1 (fun x => g' x - g x)) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 1 (blend g g') y ∧ Sliced (blend g g' y) := by
  have cd := (blend_cd m.contDiffAt m'.contDiffAt he).1
  have s' : Sliced (blend g g' 0) := by rw [blend_eq le_rfl]; exact s
  filter_upwards [cd.eventually (by decide), cd.continuousAt.eventually s'.eventually_symm,
    m.eventually_isSymm, m'.eventually_isSymm] with _ c hs h h'
  exact ⟨c, hs (h.add ((h'.sub h).smul _))⟩

/-- Complete to a two-sided weakly regular tab margin at the vertex. -/
public lemma fill [CurvatureAPI] (h : Wedge.Apex Ω)
    (m : IsMetricAt 1 g 0) (s : Sliced (g 0))
    (vac : ∀ᶠ y in 𝓝 0, y ∈ inside → Vac (phys g Ω) y) :
    ∃ g' v, (∀ x : V 4, 0 ≤ x 0 → g' x = g x ∧ v x = Ω x) ∧
      ∀ᶠ y in 𝓝 0, Fit g' v y := by
  obtain ⟨F, cd, h0, hd, det, hg, hv⟩ := Mirror.exists_map m h.cd h.crit
  have c := cd.contDiffAt (x := 0)
  have t : Tendsto F (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, h0] using c.continuousAt
  have m' : IsMetricAt 1 (pullback F g) 0 :=
    IsMetricAt.pullback (by rwa [h0]) (c.of_le (by decide)) det
  have a : Wedge.Apex (blend Ω (Ω ∘ F)) :=
    apex_blend h (ContDiffAt.comp _ (by rw [h0]; exact h.cd) (c.of_le (by decide))) hv
  refine ⟨blend g (pullback F g), _, fun _ ht => ⟨blend_eq ht, blend_eq (v := Ω ∘ F) ht⟩, ?_⟩
  filter_upwards [blend_metric m s m' hg, a.cd.eventually (by decide), a.sign, vac,
    Wedge.turn (c.of_le (by decide)) h0 hd, t.eventually h.sign, t.eventually vac,
    (c.jacmat (r := 1) (by decide)).continuousAt.matrix_det.eventually_ne det]
    with y hmet hy sign vac₁ turn s2 vac₂ hd'
  refine ⟨hmet.1, hmet.2, hy, fun hp => ?_⟩
  rcases sign hp with hi | hs
  · have ht := Disk.time_inside hi
    exact (vac₁ hi).congr (phys_congr (blend_north ht) (blend_north ht))
  · have hs' : rad (sp y) < -(2 * y 0) := by unfold Wedge.sep at hs; linarith only [hs]
    have hp' : 0 < Ω (F y) := hp.trans_eq (blend_south hs').self_of_nhds
    have ht := (turn (fun e => by simp [e] at hs')).resolve_left hs.not_gt
    have hi := (s2 hp').resolve_right (by unfold Wedge.sep; linarith only [ht, rad_nonneg (sp (F y))])
    exact (turn_vac cd hd' (vac₂ hi)).congr (phys_congr (blend_south hs') (blend_south hs'))

end South

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet

/-!
# Face Jacobians

On sharp patches, the chart Jacobian and its inverse are well controlled
in the year budget, and their spatial parts as well. We include bounds
on high jets of the absolute spatial Jacobian and estimates for pairs of
faces. Also estimates on soft charts.

This file also has some general helpers (`JetAt.det`, `JetAt.jacmat`, ...).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow
open Ultra _root_.Set _root_.Filter Topology
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

/-! ### Determinant jets -/

namespace Ultra.JetAt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {k : Hy ℕ} {a : Hy ℝ} {x : Hy E}

private lemma prod_one {ι : Type} {f : Hy (ι → E → ℝ)}
    (hf : ∀ i, JetAt b k 1 (f i) x) (hk : b.PowClosed k) (s : Finset ι) :
    JetAt b k 1 (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact JetAt.const (.const _)
  | @insert i s h ih =>
    simpa only [Finset.prod_insert h, one_mul] using (hf i).mul ih hk

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f g : Hy (E → Matrix ι ι ℝ)}

theorem det (hf : JetAt b k 1 f x) (hk : b.PowClosed k) :
    JetAt b k 1 (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  refine sum (f := fun σ y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, f y (σ i) i) (fun σ _ => ?_)
  have ht := prod_one (f := fun i y => f y (σ i) i)
    (fun i => hf.map (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap)
    hk Finset.univ
  simpa only [smul_eq_mul, one_mul] using
    ht.const_smul (.const (((Equiv.Perm.sign σ : ℤ) : ℝ)))

lemma det_sub (hd : JetAt b k a (fun y => f y - g y) x)
    (hf : JetAt b k 1 f x) (hg : JetAt b k 1 g x) (hk : b.PowClosed k) :
    JetAt b k a (fun y => (f y).det - (g y).det) x := by
  have hh (z : Hy (Matrix ι ι ℝ)) (hz : Ev (z ∈ segment ℝ (f x) (g x))) :
      JetAt b (k+1) 1 Matrix.det z := by
    have ht : Ev (‖z‖ ≤ max ‖f x‖ ‖g x‖) := by
      filter_upwards [hz] with i hz
      rw [← dist_zero_right]
      exact (convex_closedBall 0 _).segment_subset (by simp) (by simp) hz
    have hz : ‖z‖ ≲[b] 1 :=
      (b.of_bound (.of_le (.of_forall (norm_nonneg _)) ht)).trans (hf.val.max hg.val)
    exact (JetAt.id hz).det (hk.add (.const _))
  simpa only [one_mul] using hd.comp_sub hf hg hh hk

end

section
variable {f g : Hy (E → ℝ)}

lemma abs (hf : JetAt b k a f x) (hne : Ev (f x ≠ 0)) :
    JetAt b k a (fun y => |f y|) x := by
  rcases ev_or.mp (hne.mono fun h => lt_or_gt_of_ne h) with h|h
  · exact hf.neg.congr (filter_all _ =>
      (¡(hf.cd)).continuousAt.eventually (gt_mem_nhds ¡h) |>.mono fun _ => abs_of_neg)
  · exact hf.congr (filter_all _ =>
      (¡(hf.cd)).continuousAt.eventually (lt_mem_nhds ¡h) |>.mono fun _ => abs_of_pos)

lemma abs_sub (hd : JetAt b k a (fun y => f y - g y) x)
    (hf : Ev (ContinuousAt f x)) (hg : Ev (ContinuousAt g x)) (hs : Ev (0 < f x * g x)) :
    JetAt b k a (fun y => |f y| - |g y|) x := by
  rcases ev_or.mp (hs.mono fun h => mul_pos_iff.mp h) with h|h
  · apply hd.congr
    filter_upwards [hf,hg,h] with i hf hg h
    filter_upwards [hf.eventually (lt_mem_nhds h.1), hg.eventually (lt_mem_nhds h.2)]
      with y hy hz using by rw [abs_of_pos hy, abs_of_pos hz]
  · apply hd.neg.congr
    filter_upwards [hf,hg,h] with i hf hg h
    filter_upwards [hf.eventually (gt_mem_nhds h.1), hg.eventually (gt_mem_nhds h.2)]
      with y hy hz using by rw [abs_of_neg hy, abs_of_neg hz, neg_sub', sub_neg_eq_add]

end

variable {m n : ℕ} {f g : Hy (V n → V m)} {x : Hy (V n)}

protected lemma jacmat (hf : JetAt b (k+1) a f x) :
    JetAt b k a (jacmat f) x :=
  hf.fderiv.map (matCL m n).symm.toContinuousLinearMap

lemma jacmat_sub_const {c : Hy (V m)} (hf : JetAt b (k+1) a (fun y => f y - c) x) :
    JetAt b k a (jacmat f) x := by
  apply hf.jacmat.congr
  refine .of_forall (.of_forall fun y => ?_)
  apply (matCL m n).injective
  rw [matCL_jacmat, matCL_jacmat, fderiv_sub_const]

lemma jacmat_sub (hd : JetAt b (k+1) a (fun y => f y - g y) x)
    (hf : Ev (ContDiffAt ℝ 1 f x)) (hg : Ev (ContDiffAt ℝ 1 g x)) :
    JetAt b k a (fun y => jacmat f y - jacmat g y) x := by
  apply hd.jacmat.congr
  filter_upwards [hf,hg] with i hf hg
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hf hg
  apply (matCL m n).injective
  simp only [map_sub, matCL_jacmat]
  exact (fderiv_fun_sub (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)).symm

end Ultra.JetAt

/-! ### Spatial blocks -/

namespace CPU.FaceJac
variable {n : ℕ}

lemma fderiv_det_eq (f : V n → V n) (x : V n) :
    (fderiv ℝ f x).det = (jacmat f x).det := by
  rw [← matCL_jacmat]
  exact LinearMap.det_toLin' _

lemma jacmat_inverse {f g : V n → V n} {x : V n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    jacmat g (f x) * jacmat f x = 1 := by
  change g ∘ f =ᶠ[𝓝 x] id at h
  rw [← jacmat_comp hg hf, h.jacmat_eq, jacmat_id]

@[expose] def blk (A : Mat (n+1) (n+1)) : Mat n n := A.submatrix Fin.succ Fin.succ

@[expose] def Tria (A : Mat (n+1) (n+1)) : Prop :=
  ∀ j, A 0 j = if 0 = j then 1 else 0

variable {A : Mat (n+1) (n+1)}

lemma Tria.det (h : Tria A) : A.det = (blk A).det := by
  rw [Matrix.det_succ_row_zero]
  unfold Tria at h
  simp [h, blk]

lemma Tria.mul (h : Tria A) (B : Mat (n+1) (n+1)) :
    blk (B * A) = blk B * blk A := by
  ext i j
  rw [blk, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    h, ite_eq_right (Fin.succ_ne_zero _).symm, mul_zero, zero_add]
  rfl

lemma tria_of_time {f : V (n+1) → V (n+1)} {x : V (n+1)}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (ht : ∀ y, f y 0 = y 0 - c) :
    Tria (jacmat f x) := by
  intro j
  rw [jacmat_apply, ← pd_apply hf, funext ht, pd_sub_const]
  change pd j (fun y => id y 0) x = _
  rw [pd_apply (Φ := id) differentiableAt_id, pd_id, Pi.single_apply]

lemma blk_one : blk (n := n) 1 = 1 := by
  ext i j
  simp only [blk, Matrix.submatrix_apply, Matrix.one_apply, Fin.succ_inj]

lemma blk_jacmat {f : V (n+1) → V (n+1)} {x : V (n+1)}
    (hf : DifferentiableAt ℝ f x) :
    blk (jacmat f x) = jacmat (fun y => sp (f (tx (x 0) y))) (sp x) := by
  have hf' : DifferentiableAt ℝ (fun y => sp (f y)) (tx (x 0) (sp x)) := by
    rw [tx_sp]
    exact (spCLM n).differentiableAt.comp x hf
  ext i j
  rw [blk, Matrix.submatrix_apply, jacmat_apply, jacmat_apply, pd_tx_right hf',
    tx_sp, pd_sp_comp hf]
  rfl

end CPU.FaceJac

namespace CPU
open FaceJac
variable {x z : V 4}

namespace Face
variable (f : Face)

/-- Absolute spatial Jacobian. -/
@[expose] noncomputable def xjac (s : ℝ) (y : V 3) : ℝ :=
  |(jacmat (f.pos s) y).det|

lemma chart_blk (h : DifferentiableAt ℝ f.chart x) :
    blk (jacmat f.chart x) = jacmat (fun y => f.uv (tx (x 0) y)) (sp x) := by
  simpa only [sp_chart] using blk_jacmat h

lemma chart_det (h : DifferentiableAt ℝ f.chart x) :
    (jacmat f.chart x).det = (jacmat (fun y => f.uv (tx (x 0) y)) (sp x)).det := by
  rw [← f.chart_blk h]
  exact (tria_of_time h _ f.time_chart).det

lemma loc_blk (h : DifferentiableAt ℝ f.loc z) :
    blk (jacmat f.loc z) = jacmat (f.pos (z 0)) (sp z) := by
  simpa only [sp_loc, tx_zero, sp_tx] using blk_jacmat h

lemma loc_tria (h : DifferentiableAt ℝ f.loc z) : Tria (jacmat f.loc z) :=
  tria_of_time h (-f.center 0) fun _ => by rw [time_loc, sub_neg_eq_add, add_comm]

lemma loc_det (h : DifferentiableAt ℝ f.loc z) :
    (jacmat f.loc z).det = (jacmat (f.pos (z 0)) (sp z)).det := by
  rw [← f.loc_blk h]
  exact (f.loc_tria h).det

lemma chart_label (y : V 4) : f.chart y (Fin.succ 0) = f.phase y := by
  change sp (f.chart y) 0 = _
  rw [sp_chart, fst_uv]

lemma covGrad_eq (hp : DifferentiableAt ℝ f.phase x) :
    Pass.covGrad f (x 0) (sp x) = sp (grad f.phase x) := by
  have hp' : DifferentiableAt ℝ f.phase (tx (x 0) (sp x)) := by rwa [tx_sp]
  funext i
  rw [Pass.covGrad, pd_tx_right hp', tx_sp]
  rfl

lemma covGrad_blk (h : DifferentiableAt ℝ f.chart x) :
    Pass.covGrad f (x 0) (sp x) = blk (jacmat f.chart x) 0 := by
  have hp : DifferentiableAt ℝ f.phase x := by
    rw [← funext f.chart_label]
    exact differentiableAt_pi.mp h _
  rw [f.covGrad_eq hp, ← funext f.chart_label]
  funext i
  rw [blk, Matrix.submatrix_apply, jacmat_apply, ← pd_apply h]
  rfl

lemma covGrad_mul (hl : DifferentiableAt ℝ f.loc z)
    (hc : DifferentiableAt ℝ f.chart (f.loc z)) (h : ∀ᶠ w in 𝓝 z, f.chart (f.loc w) = w) :
    Pass.covGrad f ((f.loc z) 0) (sp (f.loc z)) ᵥ* jacmat (f.pos (z 0)) (sp z)
      = Pi.single 0 (1 : ℝ) := by
  rw [f.covGrad_blk hc, ← f.loc_blk hl]
  change (_ * _ : Mat 3 3) 0 = _
  rw [← (f.loc_tria hl).mul, jacmat_inverse hl hc h, blk_one]
  funext i
  simp only [Pi.single_apply, Matrix.one_apply, eq_comm]

lemma xjac_eq (h : DifferentiableAt ℝ f.loc z) :
    f.xjac (z 0) (sp z) = |(jacmat f.loc z).det| := by
  rw [xjac, f.loc_det h]

lemma xjac_germ (h : ContDiffAt ℝ 1 f.loc z) :
    (fun y : V 4 => f.xjac (y 0) (sp y)) =ᶠ[𝓝 z] (fun y => |(jacmat f.loc y).det|) :=
  (h.eventually (by simp)).mono fun _ hd => f.xjac_eq (hd.differentiableAt one_ne_zero)

end Face
end CPU

/-! ### Bounds in any budget -/

namespace CPU.FaceJac

lemma clm_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {u : Hy E} (L : E →L[ℝ] F) :
    ‖L u‖ ≲[b] ‖u‖ :=
  b.of_at (b.const _) (.of_forall (by
    intro; simp only [abs_norm]; exact L.le_opNorm _))

@[expose] noncomputable def labelRow : Mat 4 4 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => blk M 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private noncomputable def back : Mat 4 4 →L[ℝ] V 3 →L[ℝ] V 3 :=
  let L : Mat 4 4 →ₗ[ℝ] (V 3 →ₗ[ℝ] V 3) :=
    (Matrix.vecMulBilin ℝ ℝ).flip.comp ({
      toFun := blk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : Mat 4 4 →ₗ[ℝ] Mat 3 3)
  (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

variable {b : Budget}

lemma row_pair {A B : Hy (Mat 4 4)}
    (ha : ‖A‖ ≲[b] 1) (hb : ‖B‖ ≲[b] 1) (ht : Ev (Tria B)) (he : Ev (B * A = 1)) :
    ‖labelRow A‖ ≐[b] 1 := by
  refine ⟨(clm_bound labelRow).trans ha, ?_⟩
  have h : Ev (1 ≤ ‖back B‖ * ‖labelRow A‖) := by
    filter_upwards [ht, he] with i ht he
    refine le_trans ?_ ((back B).le_opNorm _)
    change 1 ≤ ‖(blk A * blk B) 0‖
    rw [← ht.mul, mul_eq_one_comm.mp he, blk_one]
    simpa only [Matrix.one_apply_eq, norm_one] using norm_le_pi_norm ((1 : Mat 3 3) 0) 0
  have hl := (clm_bound back).trans hb
  ugrow [h,hl]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma det_bound {A : Hy (Matrix ι ι ℝ)} (ha : ‖A‖ ≲[b] 1) : A.det ≲[b] 1 := by
  have h := ((JetAt.id ha).det (.const 0)).val
  change ‖A.det‖ ≲[b] 1 at h
  simp only [Real.norm_eq_abs] at h
  ugrow [h]

lemma det_sub {A B : Hy (Matrix ι ι ℝ)} {a : Hy ℝ} (hd : ‖A - B‖ ≲[b] a)
    (ha : ‖A‖ ≲[b] 1) (hb : ‖B‖ ≲[b] 1) : A.det - B.det ≲[b] a := by
  have h := (JetAt.det_sub (f := fun _ => A) (g := fun _ => B)
    (JetAt.const (E := ℝ) (x := 0) hd) (JetAt.const ha) (JetAt.const hb) (.const 0)).val
  simp only [Real.norm_eq_abs] at h
  ugrow [h]

lemma det_pair {A B : Hy (Matrix ι ι ℝ)}
    (ha : ‖A‖ ≲[b] 1) (hb : ‖B‖ ≲[b] 1) (he : Ev (B * A = 1)) :
    A.det ≐[b] 1 := by
  have ht : Ev (B.det * A.det = 1) := he.mono fun h => by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  ugrow [det_bound ha, det_bound hb, ht]

end CPU.FaceJac

/-! ### Sharp Jacobians -/

namespace CPU
open Param FaceJac FacePatch
local notation "yc" => Budget.level YY

variable {f g : Hy Face} {k : Hy ℕ}

namespace SharpFace
variable (h : SharpFace f)
include h

lemma left_germ : OnPatch YY f.center (fun x => Ev (∀ᶠ y in 𝓝 x, f.loc (f.chart y) = y)) :=
  h.left.germ (p := fun y => f.loc (f.chart y) = y)

lemma right_germ : OnPatch YY 0 (fun z : Hy (V 4) => Ev (∀ᶠ w in 𝓝 z, f.chart (f.loc w) = w)) :=
  h.right.germ (p := fun w => f.chart (f.loc w) = w)

lemma loc_cd1 : OnPatch YY 0 (fun z : Hy (V 4) => Ev (ContDiffAt ℝ 1 f.loc z)) :=
  h.loc_cd.mono fun _ hz => filter_all _ => (¡hz).of_le (by exact_mod_cast ¡(one_le_J))

lemma chart_cd1 : OnPatch YY f.center (fun x => Ev (ContDiffAt ℝ 1 f.chart x)) :=
  h.chart.mono fun _ hx => by
    simpa only [Nat.cast_one] using (hx.of_le one_le_J).cd

lemma loc_diff : OnPatch YY 0 (fun z : Hy (V 4) => Ev (DifferentiableAt ℝ f.loc z)) :=
  h.loc_cd1.mono fun _ hz => hz.mono fun hd => hd.differentiableAt one_ne_zero

lemma chart_diff : OnPatch YY f.center (fun x => Ev (DifferentiableAt ℝ f.chart x)) :=
  h.chart_cd1.mono fun _ hx => hx.mono fun hd => hd.differentiableAt one_ne_zero

lemma jac_chart (hk : Ev (k < J)) : OnPatch YY f.center
    (fun x => JetAt yc k 1 (jacmat f.chart) x) :=
  h.chart.mono fun _ hx => (hx.of_le hk).jacmat

lemma jac_loc (hk : Ev (k < J)) : OnPatch YY 0
    (fun z : Hy (V 4) => JetAt yc k 1 (jacmat f.loc) z) :=
  h.loc_centered.mono fun _ hz => (hz.of_le hk).jacmat_sub_const

lemma bound_chart : OnPatch YY f.center (fun x => ‖jacmat f.chart x‖ ≲[yc] 1) :=
  (h.jac_chart (k := 0) one_le_J).mono fun _ hx => hx.val

lemma bound_loc : OnPatch YY 0 (fun z : Hy (V 4) => ‖jacmat f.loc z‖ ≲[yc] 1) :=
  (h.jac_loc (k := 0) one_le_J).mono fun _ hz => hz.val

lemma jac_left : OnPatch YY f.center (fun x =>
    Ev (jacmat f.loc (f.chart x) * jacmat f.chart x = 1)) :=
  (h.chart_diff.and ((h.pull_chart h.loc_diff).and h.left_germ)).mono fun _ hx =>
    filter_all _ => jacmat_inverse ¡(hx.1) ¡(hx.2.1) ¡(hx.2.2)

lemma jac_right : OnPatch YY 0 (fun z : Hy (V 4) =>
    Ev (jacmat f.chart (f.loc z) * jacmat f.loc z = 1)) :=
  (h.loc_diff.and ((h.pull_loc h.chart_diff).and h.right_germ)).mono fun _ hz =>
    filter_all _ => jacmat_inverse ¡(hz.1) ¡(hz.2.1) ¡(hz.2.2)

lemma chart_det : OnPatch YY f.center (fun x => (jacmat f.chart x).det ≐[yc] 1) :=
  (h.bound_chart.and ((h.pull_chart h.bound_loc).and h.jac_left)).mono
    fun _ hx => det_pair hx.1 hx.2.1 hx.2.2

lemma loc_det : OnPatch YY 0 (fun z : Hy (V 4) => (jacmat f.loc z).det ≐[yc] 1) :=
  (h.bound_loc.and ((h.pull_loc h.bound_chart).and h.jac_right)).mono
    fun _ hz => det_pair hz.1 hz.2.1 hz.2.2

omit h in
private lemma same_congr {x y : Hy ℝ} (h : x ≐[yc] 1) (he : Ev (x = y)) : y ≐[yc] 1 :=
  by ugrow [h,he]

lemma uv_det : OnPatch YY f.center
    (fun x => (jacmat (fun y => f.uv (tx (x 0) y)) (sp x)).det ≐[yc] 1) :=
  (h.chart_det.and h.chart_diff).mono fun _ hx =>
    same_congr hx.1 (hx.2.mono fun hd => f.chart_det hd)

lemma pos_det : OnPatch YY 0
    (fun z : Hy (V 4) => (jacmat (f.pos (z 0)) (sp z)).det ≐[yc] 1) :=
  (h.loc_det.and h.loc_diff).mono fun _ hz =>
    same_congr hz.1 (hz.2.mono fun hd => f.loc_det hd)

lemma xjac_size : OnPatch YY 0
    (fun z : Hy (V 4) => f.xjac (z 0) (sp z) ≐[yc] 1) :=
  h.pos_det.mono fun _ hz => by simp only [Face.xjac]; ugrow [hz]

lemma covGrad : OnPatch YY f.center (fun x => ‖Pass.covGrad f (x 0) (sp x)‖ ≐[yc] 1) := by
  refine (h.jac_left.and (h.chart_diff.and (h.bound_chart.and
    (h.pull_chart (h.bound_loc.and h.loc_diff))))).mono ?_
  rintro x ⟨he,hf,hx,hz,hd⟩
  have ht := row_pair hx hz (hd.mono fun hd => f.loc_tria hd) he
  exact same_congr ht (hf.mono fun hf => congrArg _ (f.covGrad_blk hf).symm)

lemma covGrad_jac : OnPatch YY 0 (fun z : Hy (V 4) =>
    Ev (Pass.covGrad f (f.center 0 + z 0) (f.pos (z 0) (sp z)) ᵥ*
      jacmat (f.pos (z 0)) (sp z) = Pi.single 0 (1 : ℝ))) :=
  (h.loc_diff.and ((h.pull_loc h.chart_diff).and h.right_germ)).mono fun _ hz =>
    filter_all _ => by
      simpa only [Face.time_loc, Face.sp_loc] using f.covGrad_mul ¡(hz.1) ¡(hz.2.1) ¡(hz.2.2)

lemma xjac_k (hk : Ev (k < J)) : OnPatch YY 0 (fun z : Hy (V 4) =>
    JetAt yc k 1 (fun y => f.xjac (y 0) (sp y)) z) :=
  ((h.jac_loc hk).and (h.loc_det.and h.loc_cd1)).mono fun _ hz =>
    ((hz.1.det (J_closed.of_le (hk.mono le_of_lt))).abs
      (hz.2.1.2.nz (.of_forall one_ne_zero))).congr (hz.2.2.mono fun hd => f.xjac_germ hd)

lemma xjac : OnPatch YY 0 (fun z : Hy (V 4) =>
    JetAt yc (giant 1700) 1 (fun y => f.xjac (y 0) (sp y)) z) :=
  h.xjac_k ((std_giant (by decide)).lt_giant (by decide))

lemma covGrad_germ : OnPatch YY f.center (fun x => Ev (
    (fun y : V 4 => Pass.covGrad f (y 0) (sp y)) =ᶠ[𝓝 x]
    (fun y => labelRow (jacmat f.chart y)))) :=
  h.chart_cd1.mono fun _ hx => hx.mono fun hd =>
    (hd.eventually (by simp)).mono fun _ hd => f.covGrad_blk (hd.differentiableAt one_ne_zero)

lemma covGrad_k (hk : Ev (k < J)) : OnPatch YY f.center (fun x =>
    JetAt yc k 1 (fun y => Pass.covGrad f (y 0) (sp y)) x) :=
  ((h.jac_chart hk).and h.covGrad_germ).mono fun _ hx =>
    (hx.1.map labelRow).congr hx.2

lemma covGrad_close {x : Hy (V 4)} (hx : ‖x - f.center‖ ≺[yc] 1) :
    ‖Pass.covGrad f (x 0) (sp x) - Pass.covGrad f (f.center 0) (sp f.center)‖ ≺[yc] 1 :=
  halo_map_jet (x := f.center) (f := fun y => Pass.covGrad f (y 0) (sp y)) (fun _ =>
    (h.covGrad_k ((Std.const (k := 0) 1).lt_giant (by decide))).halo)
    (small_self _) hx

end SharpFace

/-! ### Nearby Jacobians -/

namespace NearFace
variable [Scale] {a : Hy ℝ} (h : NearFace f g a) (hf : SharpFace f) (hg : SharpFace g)
include h hf hg

lemma det_loc (hk : Ev (k < giant 1600)) : OnPatch YY 0 (fun z : Hy (V 4) =>
    JetAt sub k (hh ^ a) (fun y => (jacmat f.loc y).det - (jacmat g.loc y).det) z) := by
  have hk' : Ev (k < J) := filter_all _ => lt_trans ¡hk ¡(gap_lt_J)
  refine (h.loc.and (((hf.jac_loc hk').and hf.loc_cd1).and
    ((hg.jac_loc hk').and hg.loc_cd1))).mono ?_
  rintro z ⟨hd,⟨hj,hf⟩,hl,hg⟩
  exact ((hd.of_le hk).jacmat_sub hf hg).det_sub (hj.mono_budget level_le_sub)
    (hl.mono_budget level_le_sub) (gap_closed.of_le (hk.mono le_of_lt))

set_option backward.isDefEq.respectTransparency.types false in
lemma covGrad_k (ha : hh ^ a ≺[sub] 1) (hk : Ev (k < giant 1600)) :
    OnPatch YY f.center (fun x => JetAt sub k (hh ^ a)
      (fun y => Pass.covGrad f (y 0) (sp y) - Pass.covGrad g (y 0) (sp y)) x) := by
  refine (h.chart.and ((hf.chart_cd1.and hf.covGrad_germ).and
    ((hg.chart_cd1.and hg.covGrad_germ).of_close (h.center_small ha)))).mono ?_
  rintro x ⟨hd,⟨hf,he⟩,hg,he'⟩
  apply (((hd.of_le hk).jacmat_sub hf hg).map labelRow).congr
  simp only [map_sub]
  exact filter_all _ => (¡he).sub ¡he'

lemma xjac_k (hk : Ev (k < giant 1600)) : OnPatch YY 0 (fun z : Hy (V 4) =>
    JetAt sub k (hh ^ a) (fun y => f.xjac (y 0) (sp y) - g.xjac (y 0) (sp y)) z) := by
  by_cases ha : 1 ≲[sub] hh ^ a
  · have hk' : Ev (k < J) := filter_all _ => lt_trans ¡hk ¡(gap_lt_J)
    exact ((hf.xjac_k hk').and (hg.xjac_k hk')).mono fun _ hz =>
      ((hz.1.sub hz.2).mono_budget level_le_sub).mono ha
  refine ((h.det_loc hf hg hk).and (hf.loc_det.and (hf.loc_cd1.and hg.loc_cd1))).mono ?_
  rintro z ⟨hd,hf,hs,ht⟩
  have he := hd.val
  simp only [Real.norm_eq_abs] at he
  have hp : Ev (0 < (jacmat f.loc z).det * (jacmat g.loc z).det) := by
    ugrow [ha,hf,he,level_le_sub]
  apply (hd.abs_sub _ _ hp).congr
  · exact filter_all _ => (f.xjac_germ ¡hs).sub (g.xjac_germ ¡ht)
  · exact hs.mono fun h => (h.jacmat (r := 0) (by simp)).matrix_det.continuousAt
  · exact ht.mono fun h => (h.jacmat (r := 0) (by simp)).matrix_det.continuousAt

lemma covGrad (ha : hh ^ a ≺[sub] 1) :
    OnPatch YY f.center (fun x =>
      ‖Pass.covGrad f (x 0) (sp x) - Pass.covGrad g (x 0) (sp x)‖ ≲[sub] hh ^ a) :=
  (h.covGrad_k hf hg ha (k := 0) (.of_forall (giant_pos _))).mono fun _ hx => hx.val

lemma xjac : OnPatch YY 0 (fun z : Hy (V 4) =>
    f.xjac (z 0) (sp z) - g.xjac (z 0) (sp z) ≲[sub] hh ^ a) :=
  (h.xjac_k hf hg (k := 0) (.of_forall (giant_pos _))).mono fun _ hz => by
    have he := hz.val
    simp only [Real.norm_eq_abs] at he
    ugrow [he]

end NearFace

/-! ### Typed helpers -/

variable [Scale] [Fact Scale.Ok]

namespace Typed
variable {p q : Hy ℝ}

lemma push_center {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (E → F)} {x : Hy E}
    (hf : Typed p 0 f x) (hd : ‖fderiv ℝ f x‖ ≲[CPU.sub] 1)
    (hp : Ev (0 ≤ q)) (hq : Ev (2 * p ≤ q)) :
    Typed q q (fun y => f y - f x) x := by
  intro k hk
  have h := hf.center.jet hk
  refine ⟨h.cd, fun j hj => ?_⟩
  by_cases hj' : Ev (2 ≤ j)
  · refine (h.iter hj).trans (scaleOk.rpow_le ?_)
    filter_upwards [hj',hp,hq] with i hj hp hq
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hqp : p ≤ q := by linarith
    linarith [mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hqp)]
  rcases ev_or.mp ((ev_not.mpr hj').mono (fun h => show j = 0 ∨ j = 1 by omega)) with hj | hj
  · exact CPU.sub.of_bound (.of_abs_le (hj.mono fun h => by
      dsimp only; rw [h, norm_iteratedFDeriv_zero, sub_self, norm_zero, abs_zero]; exact abs_nonneg _))
  · refine Budget.Bound.trans (.of_ev_eq ?_) (hd.trans (.of_ev_eq ?_))
    · exact hj.mono fun h => by rw [h, norm_iteratedFDeriv_one, fderiv_sub_const]
    · exact hj.mono fun h => by rw [h, Nat.cast_one, one_mul, sub_self, Real.rpow_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E}

lemma det {ι : Type} [Fintype ι] [DecidableEq ι] {f : Hy (E → Matrix ι ι ℝ)}
    (h : Typed p 0 f x) : Typed p 0 (fun y => (f y).det) x := by
  intro k hk
  have hz := (h.jet hk).zoom
  apply Jet.of_zoom
  simp only [Real.rpow_zero] at hz ⊢
  exact hz.det (sub_powers hk)

lemma abs {a : Hy ℝ} {f : Hy (E → ℝ)}
    (h : Typed p a f x) (hne : Ev (f x ≠ 0)) : Typed p a (fun y => |f y|) x := by
  intro k hk
  exact Jet.of_zoom ((h.jet hk).zoom.abs
    (by simpa only [smul_zero, add_zero] using hne))

lemma compose_sp {n : ℕ} {a : Hy ℝ} {f : Hy (V n → E)} {x : Hy (V (n+1))}
    (h : Typed p a f (sp x)) : Typed p a (fun y => f (sp y)) x :=
  h.comp_centered (f := sp) (Typed.id_sub.map (spCLM n))

lemma make_tx {n : ℕ} {a : Hy ℝ} {f : Hy (E → ℝ)} {g : Hy (E → V n)}
    (hf : Typed p a f x) (hg : Typed p a g x) :
    Typed p a (fun y => tx (f y) (g y)) x :=
  (hf.prodMk hg).map (txCLE n).toContinuousLinearMap

lemma const_of_lim {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Hy F} (hc : ‖c‖ ≲[yc] 1) : Typed p 0 (fun _ => c) x :=
  Typed.const (by simpa only [Real.rpow_zero] using hc.mono level_le_sub)

lemma offset_of_lim {y : Hy E} (hx : ‖x - y‖ ≲[yc] 1) (hp : Ev (0 ≤ p)) :
    Typed p 0 (fun z => z - y) x := by
  simpa only [sub_add_sub_cancel] using
    (id_sub.mono_cost (x := x) hp).add (const_of_lim hx)

end Typed

namespace Face
variable {p : Hy ℝ} {x : Hy (V 4)}

lemma chart_typed (hp : Ev (0 ≤ p)) (hx : ‖x - f.center‖ ≲[yc] 1)
    (hf : Typed p 0 f.phase x) (hs : Typed p 0 f.side (sp x)) :
    Typed p 0 f.chart x :=
  ((Typed.offset_of_lim hx hp).apply 0).make_tx (hf.make_tx hs.compose_sp)

lemma pos_typed (hc : ‖sp f.center‖ ≲[yc] 1) (hs : Typed p 0 f.shift x) :
    Typed p 0 (fun y => f.pos (y 0) (sp y)) x := by
  have h : Typed p 0 (fun y => sp (f.shift y) + sp f.center) x :=
    (hs.map (spCLM 3)).add (Typed.const_of_lim hc)
  simpa only [sp_shift, sub_add_cancel] using h

omit [Scale] [Fact Scale.Ok]
variable {r : ℕ∞ω}

lemma cd_uv {x : V 4} (f : Face) (hp : ContDiffAt ℝ r f.phase x)
    (hs : ContDiffAt ℝ r f.side (sp x)) : ContDiffAt ℝ r f.uv x :=
  hp.tx (hs.comp _ contDiffAt_id.sp)

lemma cd_chart {x : V 4} (f : Face) (hp : ContDiffAt ℝ r f.phase x)
    (hs : ContDiffAt ℝ r f.side (sp x)) : ContDiffAt ℝ r f.chart x :=
  ((contDiff_apply ℝ ℝ 0).contDiffAt.sub contDiffAt_const).tx (f.cd_uv hp hs)

lemma cd_pos {x : V 4} (f : Face) (hs : ContDiffAt ℝ r f.shift x) :
    ContDiffAt ℝ r (fun z : V 4 => f.pos (z 0) (sp z)) x := by
  simpa only [sp_loc] using (f.loc_cd hs).sp

lemma cd_xjac {x : V 4} (f : Face) (hl : ContDiffAt ℝ ∞ f.loc x)
    (hne : (jacmat f.loc x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : V 4 => f.xjac (z 0) (sp z)) x := by
  have hd := (hl.jacmat (r := ∞) (by simp)).matrix_det
  refine ContDiffAt.congr_of_eventuallyEq ?_ (f.xjac_germ (hl.of_le (by simp)))
  rcases lt_or_gt_of_ne hne with h | h
  · exact hd.neg.congr_of_eventuallyEq
      ((hd.continuousAt.eventually (gt_mem_nhds h)).mono fun _ => abs_of_neg)
  · exact hd.congr_of_eventuallyEq
      ((hd.continuousAt.eventually (lt_mem_nhds h)).mono fun _ => abs_of_pos)

end Face

/-! ### Soft Jacobians -/

namespace SoftFace
variable (h : SoftFace f)
include h
local notation "p₀" => (b0 / 10)

lemma pos : OnPatch YY 0 (fun z : Hy (V 4) =>
    Ev (ContDiffAt ℝ ∞ (fun y : V 4 => f.pos (y 0) (sp y)) z) ∧
    Typed p₀ 0 (fun y => f.pos (y 0) (sp y)) z) :=
  h.shift.mono fun _ hz =>
    ⟨hz.1.mono fun hd => f.cd_pos hd, Face.pos_typed h.sharp.center hz.2⟩

lemma uv : OnPatch YY f.center
    (fun x => Ev (ContDiffAt ℝ ∞ f.uv x) ∧ Typed p₀ 0 f.uv x) :=
  (h.phase.and (h.side.pull (f := sp) fun _ => small_sp_sub)).mono fun _ hx =>
    ⟨filter_all _ => f.cd_uv ¡(hx.1.1) ¡(hx.2.1), hx.1.2.make_tx hx.2.2.compose_sp⟩

lemma chart : OnPatch YY f.center
    (fun x => Ev (ContDiffAt ℝ ∞ f.chart x) ∧ Typed p₀ 0 f.chart x) :=
  (OnPatch.lim.and (h.phase.and (h.side.pull (f := sp) fun _ => small_sp_sub))).mono
    fun _ hx => ⟨filter_all _ => f.cd_chart ¡(hx.2.1.1) ¡(hx.2.2.1),
      Face.chart_typed (.of_forall (by unfold b0; intro; positivity)) hx.1 hx.2.1.2 hx.2.2.2⟩

omit h in
private lemma center_imp {x : Hy (V 4)} {f : Hy (V 4 → V 4)}
    (hf : Typed p₀ 0 f x) (hx : JetAt yc J 1 f x) :
    Typed (2*b0) (2*b0) (fun y => f y - f x) x :=
  hf.push_center
    (((hx.of_le (j := 0 + 1) one_le_J).fderiv.val).mono level_le_sub)
    (.of_forall (by unfold b0; intro; positivity))
    (.of_forall (by intro; norm_num [b0]))

lemma chart_centered : OnPatch YY f.center (fun x =>
    Typed (2*b0) (2*b0) (fun y => f.chart y - f.chart x) x) :=
  (h.chart.and h.sharp.chart).mono fun _ hx => center_imp hx.1.2 hx.2

lemma loc_centered : OnPatch YY 0 (fun z : Hy (V 4) =>
    Typed (2*b0) (2*b0) (fun y => f.loc y - f.loc z) z) :=
  (h.shift.and h.sharp.shift).mono fun _ hz => by
    simpa only [Face.shift, sub_sub_sub_cancel_right] using center_imp hz.1.2 hz.2

omit h in
private lemma jac_imp {x : Hy (V 4)} {f : Hy (V 4 → V 4)}
    (hf : Typed (2*b0) (2*b0) (fun y => f y - f x) x) :
    Typed (2*b0) 0 (jacmat f) x := by
  simpa only [sub_self, fderiv_sub_const] using!
    hf.fderiv.map (matCL 4 4).symm.toContinuousLinearMap

lemma jac_chart : OnPatch YY f.center (fun x => Typed (2*b0) 0 (jacmat f.chart) x) :=
  h.chart_centered.mono fun _ => jac_imp

lemma jac_loc : OnPatch YY 0 (fun z : Hy (V 4) => Typed (2*b0) 0 (jacmat f.loc) z) :=
  h.loc_centered.mono fun _ => jac_imp

lemma xjac : OnPatch YY 0 (fun z : Hy (V 4) =>
    Ev (ContDiffAt ℝ ∞ (fun y : V 4 => f.xjac (y 0) (sp y)) z) ∧
    Typed (2*b0) 0 (fun y => f.xjac (y 0) (sp y)) z) := by
  refine (h.jac_loc.and (h.sharp.loc_det.and h.loc_cd)).mono ?_
  rintro z ⟨hj,hd,hc⟩
  have he := hd.2.nz (.of_forall one_ne_zero)
  exact ⟨filter_all _ => f.cd_xjac ¡hc ¡he,
    (hj.det.abs he).congr (hc.mono fun h => f.xjac_germ (h.of_le (by simp)))⟩

end SoftFace
end CPU

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

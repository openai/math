module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Coordinate covariance of CEFE

The residuals transform by plain pullback of 1-, 2- and 3-forms.
This supplies the coordinate-change part of `TransformAPI` plus a few
directly useful algebraic identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan

namespace Cov
open scoped PolyFamily VRing

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (P : Mat 4 4)

lemma lin_pull₁ : IsLinearMap ℝ (pull₁ (E := E) P) := by poly_fam
lemma lin_pull₂ : IsLinearMap ℝ (pull₂ (E := E) P) := by poly_fam
lemma lin_pull₃ : IsLinearMap ℝ (pull₃ (E := E) P) := by poly_fam
lemma lin_get (i j : Fin 4) : IsLinearMap ℝ (fun a : Two E => a.get i j) := by poly_fam

lemma pull₁_map {f : E → F} (hf : IsLinearMap ℝ f) (a : Frm E) :
    (fun i => f (pull₁ P a i)) = pull₁ P (fun i => f (a i)) := by
  funext i
  change hf.mk' _ _ = pull₁ P (fun j => hf.mk' _ (a j)) i
  simp only [pull₁, push, sum4_eq, map_sum, map_smul]

lemma pull₂_map {f : E → F} (hf : IsLinearMap ℝ f) (a : Two E) :
    map₂ f (pull₂ P a) = pull₂ P (map₂ f a) :=
  (pull₂_map₂_linear (hf.mk' _) a P).symm

lemma map₂_get {f : E → F} (hf : IsLinearMap ℝ f) (a : Two E) (i j : Fin 4) :
    (map₂ f a).get i j = f (a.get i j) :=
  get_map₂_linear (hf.mk' _) ..

lemma pull₃_map {f : E → F} (hf : IsLinearMap ℝ f) (a : Tri E) :
    (fun i => f (pull₃ P a i)) = pull₃ P (fun i => f (a i)) := by
  simpa only [pull₁, pull₃, transpose_transpose] using pull₁_map P.adjugateᵀ hf a

lemma d₂_map {f : E → F} (hf : IsLinearMap ℝ f) (a : Frm (Two E)) :
    (fun i => f (d₂ a i)) = d₂ (fun j => map₂ f (a j)) := by
  unfold d₂ cyc
  simp only [map₂_get hf, ← hf.map_add]
  funext i
  fin_cases i <;> rfl

lemma lin_map₂ {f : E → F} (hf : IsLinearMap ℝ f) : IsLinearMap ℝ (map₂ f) := by
  constructor
  · intro a b
    exact Prod.ext (funext fun _ => hf.map_add ..) (funext fun _ => hf.map_add ..)
  · intro c a
    exact Prod.ext (funext fun _ => hf.map_smul ..) (funext fun _ => hf.map_smul ..)

private lemma pull_d₂_scalar (a : Frm (Two ℝ)) :
    d₂ (fun i => pull₂ P (pull₁ P a i)) = pull₃ P (d₂ a) := by
  rw [pull₃, adj_eq]
  vring

lemma pull_d₂ (a : Frm (Two E)) :
    d₂ (fun i => pull₂ P (pull₁ P a i)) = pull₃ P (d₂ a) := by
  funext i
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro f
  rw [map_sub, sub_eq_zero]
  suffices (fun j => f (d₂ (fun k => pull₂ P (pull₁ P a k)) j)) =
      (fun j => f (pull₃ P (d₂ a) j)) from congrFun this i
  rw [d₂_map f.isLinear, pull₃_map P f.isLinear, d₂_map f.isLinear, ← pull_d₂_scalar,
    ← pull₁_map P (lin_map₂ f.isLinear) a]
  simp only [pull₂_map P f.isLinear]

lemma d₁_get (a : Frm (Frm E)) (i j : Fin 4) : (d₁ a).get i j = a i j - a j i :=
  get_two (fun _ _ => (neg_sub _ _).symm) ..

lemma pull_d₁ (a : Frm (Frm E)) :
    d₁ (fun i => pull₁ P (pull₁ P a i)) = pull₂ P (d₁ a) := by
  refine Two.ext fun i j => ?_
  simp only [d₁_get, pull₂_get, pull₁, push, sum4_eq, Finset.sum_apply, Pi.smul_apply,
    Finset.smul_sum, transpose_apply, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [smul_comm (P _ j) (P _ i)]

end

section
variable (P : Mat 4 4)

lemma par_pull (I : Tcr) (A : Frm TAlg) (dI : Frm Tcr) :
    par I (pull₁ P A) (pull₁ P dI) = pull₁ P (par I A dI) := by
  rw [par, par, (lin_pull₁ P).map_add]
  exact congrArg _ (pull₁_map P (plin% (fun a : TAlg => a.act I)) A)

lemma tSquare_pull (A : Frm TAlg) :
    tSquare (pull₁ P A) = pull₂ P (tSquare A) := by
  let B := (show IsBilinearMap ℝ TAlg.br from by poly_fam).toLinearMap
  have get (a : Frm TAlg) (i j : Fin 4) : (tSquare a).get i j = B (a i) (a j) :=
    get_two (by intros; vring) ..
  refine Two.ext fun i j => ?_
  simp only [pull₂_get, get, pull₁, push, sum4_eq, transpose_apply]
  rw [map_sum B, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, map_sum, smul_comm (P _ j) (P _ i)]

lemma resF_pull (I : Tcr) (A : Frm TAlg) (r : Two LorAlg) (dA : Two TAlg) :
    resF I (pull₁ P A) (pull₂ P r) (pull₂ P dA) = pull₂ P (resF I A r dA) := by
  rw [resF, resF, curv, curv, tSquare_pull, pull₂_map P (plin% (insertJ I)),
    (lin_pull₂ (E := TAlg) P).map_sub, (lin_pull₂ (E := TAlg) P).map_add]

lemma opWedge_eq (A : Frm TAlg) (r : Two LorAlg) :
    opWedge A r = d₂ (fun i => map₂ (A i).op r) := by
  simp only [opWedge, d₂, show ∀ a : TAlg, _ from fun a => map₂_get (plin% a.op) r]

lemma opWedge_pull (A : Frm TAlg) (r : Two LorAlg) :
    opWedge (pull₁ P A) (pull₂ P r) = pull₃ P (opWedge A r) := by
  have h (a : TAlg) := pull₂_map P (plin% a.op) r
  rw [opWedge_eq, opWedge_eq, ← pull_d₂,
    ← pull₁_map P (plin% (fun a : TAlg => map₂ a.op r)) A]
  simp only [h]

lemma resG_pull (I : Tcr) (A : Frm TAlg) (r : Two LorAlg) (dr : Tri LorAlg) (Y : Current) :
    resG I (pull₁ P A) (pull₂ P r) (pull₃ P dr) (pull₃ P Y) =
      pull₃ P (resG I A r dr Y) := by
  rw [resG, resG, opWedge_pull, (lin_pull₃ P).map_add, (lin_pull₃ P).map_add]
  exact congrArg _ (pull₃_map P (plin% (fun v => (skew I.n v).dual)) Y)

end

lemma linear_pullRes (P : Mat 4 4) : IsLinearMap ℝ (pullRes P) := by poly_fam

lemma cd_pullRes {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {k : ℕ∞ω} {x : S}
    {P : S → Mat 4 4} {r : S → Res} (hp : ContDiffAt ℝ k P x) (hr : ContDiffAt ℝ k r x) :
    ContDiffAt ℝ k (fun z => pullRes (P z) (r z)) x := by
  poly_fam <;> assumption

lemma lin_gaugeA (h : Mat 6 6) :
    IsLinearMap ℝ (fun p : Mat 6 6 × TAlg => gaugeA h p.1 p.2) := by poly_fam

lemma lin_gaugeR (h : Mat 6 6) : IsLinearMap ℝ (gaugeR h) := by poly_fam

end Cov

lemma unsplit_pullRawAt (P : Mat 4 4) (u : Raw) (dI : Frm Tcr) (dA : Two TAlg)
    (dr : Tri LorAlg) (Y : Current) :
    unsplit (pullRawAt P u) (pull₁ P dI) (pull₂ P dA) (pull₃ P dr) (pull₃ P Y) =
      pullRes P (unsplit u dI dA dr Y) :=
  Prod.ext (Cov.par_pull ..) (Prod.ext (Cov.resF_pull ..) (Prod.ext (Cov.resG_pull ..)
    (resH_pull P _ (legs u.A) u.r Y)))

lemma pullRawAt_gaugeRawAt (P : Mat 4 4) (h : Mat 6 6) (dh : Frm (Mat 6 6)) (u : Raw) :
    pullRawAt P (gaugeRawAt h dh u) =
      gaugeRawAt h (pull₁ P dh) (pullRawAt P u) :=
  Prod.ext rfl (Prod.ext (Cov.pull₁_map P (Cov.lin_gaugeA h) (fun i => (dh i, u.A i))).symm
    (Cov.pull₂_map P (Cov.lin_gaugeR h) u.r).symm)

namespace Cov
open scoped TensorRing.Gen

lemma lowerR_pull (P m : Mat 4 4) (r : Two LorAlg) :
    lowerR (m * P) (pull₂ P r) = pull4 (lowerR m r) P := by
  funext i j k l
  unfold lowerR pull4 eval4 pull
  simp only [pull₂_get, sum4_eq, show LorAlg.mat = LorAlg.matCL from rfl, map_sum, map_smul]
  simp only [Matrix.mul_apply, transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, col_apply]
  tensor_ring!

lemma pullRawAt_d (P : Mat 4 4) (a : Raw) :
    (pullRawAt P a).d = pull4 a.d P := by
  change lowerR (pullRawAt P a).cof (pull₂ P a.r) = _
  rw [pullRawAt_cof, lowerR_pull]
  rfl

/-! ## Exterior differentiation commutes with pullback -/

section
open SmoothBranching.Extensions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : V 4 → V 4} {x : V 4}

lemma parts_comp {a : V 4 → E} (ha : DifferentiableAt ℝ a (y x))
    (hy : DifferentiableAt ℝ y x) :
    parts (a ∘ y) x = pull₁ (jacmat y x) (parts a (y x)) := by
  funext i
  rw [parts, pd_comp ha hy, fderiv_apply_eq_sum_pd, pull₁, push, sum4_eq]
  rfl

variable {P : V 4 → Mat 4 4}

lemma pd_pull₁ {a : V 4 → Frm E} (ha : DifferentiableAt ℝ a x)
    (hP : DifferentiableAt ℝ P x) (i : Fin 4) :
    pd i (fun z => pull₁ (P z) (a z)) x =
      pull₁ (pd i P x) (a x) + pull₁ (P x) (pd i a x) := by
  have hs k := differentiableAt_pi.mp ha k
  have h j k := (hP.matrix_elem k j).fun_smul (hs k)
  unfold pull₁ push
  simp only [sum4_eq, transpose_apply]
  rw [pd_pi (fun j => DifferentiableAt.fun_sum fun k _ => h j k)]
  funext j
  rw [pd_fun_sum (fun k _ => h j k)]
  simp only [pd_fun_smul (hP.matrix_elem _ _) (hs _), pd_matrix_elem hP, pd_apply ha,
    Finset.sum_add_distrib, Pi.add_apply]

private lemma dJ (hy : ContDiffAt ℝ 2 y x) : DifferentiableAt ℝ (jacmat y) x :=
  (hy.jacmat (show (1:ℕ∞ω)+1 ≤ 2 by decide)).differentiableAt one_ne_zero

private lemma pd_J (hy : ContDiffAt ℝ 2 y x) (i k j : Fin 4) :
    pd i (jacmat y) x k j = pd i (pd j y) x k := by
  rw [← pd_matrix_elem (dJ hy)]
  exact pd_apply ((hy.pd j (show (1:ℕ∞ω)+1 ≤ 2 by decide)).differentiableAt one_ne_zero) _

private lemma pull₁_dJ (hy : ContDiffAt ℝ 2 y x) (a : Frm E) (i j : Fin 4) :
    pull₁ (pd i (jacmat y) x) a j = pull₁ (pd j (jacmat y) x) a i := by
  simp only [pull₁, push, transpose_apply, pd_J hy, pd_comm hy i j]

lemma d₁_pull {a : V 4 → Frm E} (ha : DifferentiableAt ℝ a (y x))
    (hy : ContDiffAt ℝ 2 y x) :
    d₁ (parts (fun z => pull₁ (jacmat y z) (a (y z))) x) =
      pull₂ (jacmat y x) (d₁ (parts a (y x))) := by
  have yd := hy.differentiableAt (by decide)
  rw [← pull_d₁, ← parts_comp ha yd]
  refine Two.ext fun i j => ?_
  simp only [d₁_get, parts]
  simp only [← Function.comp_apply (f := a) (g := y)]
  rw [pd_pull₁ (ha.comp x yd) (dJ hy), pd_pull₁ (ha.comp x yd) (dJ hy),
    Pi.add_apply, Pi.add_apply, pull₁_dJ hy _ i j, add_sub_add_left_eq_sub]

def getCL (i j : Fin 4) : Two E →L[ℝ] E where
  toLinearMap := (lin_get i j).mk' _
  cont := continuous_iff_continuousAt.mpr fun _ =>
    (slotCd_get (k := 0) contDiffAt_id i j).continuousAt

lemma diff_get {a : V 4 → Two E} (ha : DifferentiableAt ℝ a x) (i j : Fin 4) :
    DifferentiableAt ℝ (fun z => (a z).get i j) x :=
  (getCL i j).differentiableAt.comp x ha

lemma pd_get {a : V 4 → Two E} (ha : DifferentiableAt ℝ a x) (i j k : Fin 4) :
    pd i (fun z => (a z).get j k) x = (pd i a x).get j k :=
  pd_clm_comp (getCL j k) ha

lemma diff_pull₂ {a : V 4 → Two E} (ha : DifferentiableAt ℝ a x)
    (hP : DifferentiableAt ℝ P x) :
    DifferentiableAt ℝ (fun z => pull₂ (P z) (a z)) x := by
  have h : ContDiffAt ℝ 1 (fun z => pull₂ z.1 z.2) (P x, a x) :=
    slotCd_pull₂ contDiffAt_id.fst contDiffAt_id.snd
  exact (h.differentiableAt one_ne_zero).comp (f := fun z => (P z, a z)) x (hP.prodMk ha)

private def mixed (P Q : Mat 4 4) (r : Two E) (i j : Fin 4) : E :=
  ∑ l, ∑ m, P l i • Q m j • r.get l m

private lemma mixed_skew (P Q : Mat 4 4) (r : Two E) (i j : Fin 4) :
    mixed P Q r i j = -mixed Q P r j i := by
  unfold mixed
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Two.get_flip, smul_neg, smul_neg, smul_comm]

private lemma pd_pull₂_get {a : V 4 → Two E} (ha : DifferentiableAt ℝ a x)
    (hP : DifferentiableAt ℝ P x) (i j k : Fin 4) :
    (pd i (fun z => pull₂ (P z) (a z)) x).get j k =
      mixed (pd i P x) (P x) (a x) j k +
        (-mixed (pd i P x) (P x) (a x) k j + (pull₂ (P x) (pd i a x)).get j k) := by
  have h₁ l m := (hP.matrix_elem m k).fun_smul (diff_get ha l m)
  have h₂ l m := (hP.matrix_elem l j).fun_smul (h₁ l m)
  have h₃ l := DifferentiableAt.fun_sum (u := Finset.univ) (fun m _ => h₂ l m)
  rw [← pd_get (diff_pull₂ ha hP), ← mixed_skew]
  simp only [pull₂_get, sum4_eq, mixed]
  rw [pd_fun_sum (fun l _ => h₃ l)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pd_fun_sum (fun m _ => h₂ l m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pd_fun_smul (hP.matrix_elem ..) (h₁ l m),
    pd_fun_smul (hP.matrix_elem ..) (diff_get ha l m),
    pd_matrix_elem hP, pd_matrix_elem hP, pd_get ha, smul_add]

private lemma mixed_dJ (hy : ContDiffAt ℝ 2 y x) (a : Two E) (i j k : Fin 4) :
    mixed (pd i (jacmat y) x) (jacmat y x) a j k =
      mixed (pd j (jacmat y) x) (jacmat y x) a i k := by
  simp only [mixed, pd_J hy, pd_comm hy i j]

lemma d₂_pull {a : V 4 → Two E} (ha : DifferentiableAt ℝ a (y x))
    (hy : ContDiffAt ℝ 2 y x) :
    d₂ (parts (fun z => pull₂ (jacmat y z) (a (y z))) x) =
      pull₃ (jacmat y x) (d₂ (parts a (y x))) := by
  have yd := hy.differentiableAt (by decide)
  rw [← pull_d₂, ← parts_comp ha yd]
  unfold d₂ cyc
  refine congrArg tri ?_
  funext i j k
  simp only [parts, ← Function.comp_apply (f := a) (g := y),
    pd_pull₂_get (ha.comp x yd) (dJ hy)]
  rw [mixed_dJ hy _ i j, mixed_dJ hy _ j k, mixed_dJ hy _ k i]
  abel

end

lemma pullRaw_gaugeRaw (u : V 4 → Raw) {H : V 4 → Mat 6 6} {y : V 4 → V 4} {x : V 4}
    (hy : DifferentiableAt ℝ y x) (hh : DifferentiableAt ℝ H (y x)) :
    pullRaw (gaugeRaw u H) y x = gaugeRaw (pullRaw u y) (H ∘ y) x := by
  rw [pullRaw, gaugeRaw, pullRawAt_gaugeRawAt, gaugeRaw, parts_comp hh hy]
  rfl

lemma unsplit_pullRaw {u : V 4 → Raw} {y : V 4 → V 4} {x : V 4}
    (hu : DifferentiableAt ℝ u (y x)) (hy : ContDiffAt ℝ 2 y x)
    (Y : Current) :
    unsplitAt (pullRaw u y) x (pull₃ (jacmat y x) Y) =
      pullRes (jacmat y x) (unsplitAt u (y x) Y) := by
  have hI : DifferentiableAt ℝ (fun z => (u z).I) (y x) := hu.fst
  have hA : DifferentiableAt ℝ (fun z => (u z).A) (y x) := hu.snd.fst
  have hr : DifferentiableAt ℝ (fun z => (u z).r) (y x) := hu.snd.snd
  rw [unsplitAt, unsplitAt, ← unsplit_pullRawAt,
    ← parts_comp hI (hy.differentiableAt (by decide)), ← d₁_pull hA hy, ← d₂_pull hr hy]
  rfl

end Cov

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Cycle.Cycle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.InteriorNorms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Single-cycle utilities

Lemmas for the linear cycle problem, including a cutoff estimate on
the footprint, finite propagation in the presence of delayed terms,
and algebra for spatial prolongation.

## Spatial prolongation

When a system has scalar wave principal part we can differentiate it
**in space**, in order to estimate derivatives. We only require `a 0 0 ≠ 0`
for the Hessian recovery; we do not normalize to -1. The Hessian that multiplies the
differentiated coefficient is rewritten using the equation.

This gives an induction for wave energy. It is useful also to differentiate
an actual nonlinear trajectory once before applying high-frequency
suppression: the spatially differentiated system will have enough
regularity in its lower-order coefficients from the induction bound
on the original trajectory one level down.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short

set_option autoImplicit false

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Prolong

open WJ

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4

abbrev Sp (E : Type) := Fin 3 → E
abbrev Cols (E : Type) := Fin 4 → Sp E
abbrev Drift (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Jet1 E →L[ℝ] E

section Hessian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complete a symmetric Hessian except its time-time entry. -/
private def partialH : Cols E →L[ℝ] Hess E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun G i => Fin.cons ((Fin.cons 0 (G 0) : Fin 4 → E) i) (G i)
    map_add' := by
      intro G G'
      funext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    map_smul' := by
      intro c G
      funext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  }

/-- Insert a time-time entry. -/
private def time : E →L[ℝ] Hess E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun e i j => if i = 0 then (if j = 0 then e else 0) else 0
    map_add' := by
      intro x y
      funext i j
      simp only [Pi.add_apply]
      split_ifs <;> simp
    map_smul' := by
      intro c x
      funext i j
      simp only [Pi.smul_apply]
      split_ifs <;> simp
  }

private lemma box_time (a : M) (F : E) :
    boxJetL E a (time F) = a 0 0 • F := by
  rw [boxJetL_apply, boxJet]
  change ∑ i, ∑ j, a i j • (if i = 0 then (if j = 0 then F else 0) else 0) = _
  simp [smul_ite]

/-- Recover all second derivatives from spatial columns and principal part. -/
def recover (a : M) : (Cols E × E) →L[ℝ] Hess E :=
  let span := partialH.comp (ContinuousLinearMap.fst ℝ _ E)
  span + time.comp ((a 0 0)⁻¹ •
    (ContinuousLinearMap.snd ℝ _ _ - (boxJetL E a).comp span))

lemma recover_cd (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : M} (h : a 0 0 ≠ 0) : ContDiffAt ℝ ∞ (recover (E := E)) a := by
  have hen : ContDiffAt ℝ ∞ (fun y : M => (y 0 0)⁻¹) a :=
    (contDiffAt_matrix.mp contDiffAt_id 0 0).inv h
  unfold recover
  exact contDiffAt_const.add <| contDiffAt_const.clm_comp <| hen.smul <|
    contDiffAt_const.sub ((boxJetL E).contDiff.contDiffAt.clm_comp contDiffAt_const)

/-- Recovery for a symmetric array. -/
private lemma recover_array (H : Hess E) (hs : ∀ i j, H i j = H j i)
    {a : M} (ha : a 0 0 ≠ 0) :
    recover a ((fun i k => H i k.succ), boxJet a H) = H := by
  let G : Cols E := fun i k => H i k.succ
  have fill : partialH G + time (H 0 0) = H := by
    funext i j
    change (Fin.cons ((Fin.cons 0 (G 0) : Fin 4 → E) i) (G i) : Fin 4 → E) j
      + (if i = 0 then (if j = 0 then H 0 0 else 0) else 0) = _
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [G]
    apply hs
  change partialH G + time ((a 0 0)⁻¹ •
    (boxJetL E a H - boxJetL E a (partialH G))) = H
  have h := congrArg (boxJetL E a) fill
  rw [map_add, box_time] at h
  rw [← h, add_sub_cancel_left, inv_smul_smul₀ ha]
  exact fill

omit [FiniteDimensional ℝ E] in
private lemma grad_columns {u : X → E} {x} (hu : ContDiffAt ℝ 2 u x) :
    grad (gradSp u) x = fun i k => hess u x i k.succ := by
  have hr (k : Fin 3) : DifferentiableAt ℝ (pd k.succ u) x :=
    (hu.pd (m := 1) _ le_rfl).differentiableAt (by decide)
  funext i
  exact pd_pi hr

lemma recover_hess {a : M} {u : X → E} {x}
    (hu : ContDiffAt ℝ 2 u x) (ha : a 0 0 ≠ 0) :
    recover a (grad (gradSp u) x, wavePrincipal a u x) = hess u x := by
  rw [grad_columns hu]
  exact recover_array _ (pd_comm hu) ha

lemma recover_grad {a : M} {u : X → E} {x}
    (hu : ContDiffAt ℝ 2 u x) (ha : a 0 0 ≠ 0) :
    recover a (grad (gradSp u) x, wavePrincipal a u x) = grad (grad u) x :=
  (recover_hess hu ha).trans (hess_grad hu)

end Hessian

section Drift

open ContinuousLinearMap (fst snd)

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma cd_pi {ι : Type} [Fintype ι] {x : D} {f : ι → D → E →L[ℝ] F}
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun x => ContinuousLinearMap.pi (fun i => f i x)) x := by
  let L : (ι → (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] (ι → F)) :=
    LinearMap.toContinuousLinearMap {
      toFun := ContinuousLinearMap.pi
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
    }
  exact L.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr h)

/-- Extract the k-th jet. -/
private def component (k : Fin 3) : Jet1 (Sp E) →L[ℝ] Jet1 E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (v.1 k, fun i => v.2 i k)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

/-- Hessian coupling in the differentiated equation, expressed in terms of
spatial columns and principal part. -/
private def coupling (a : M) (da : Sp M) : (Cols E × E) →L[ℝ] Sp E :=
  ContinuousLinearMap.pi fun k => (boxJetL E (da k)).comp (recover a)

private lemma coupling_cd {x : D} {a : D → M} {da : D → Sp M}
    (hx : a x 0 0 ≠ 0) (ha : ContDiffAt ℝ ∞ a x) (hd : ContDiffAt ℝ ∞ da x) :
    ContDiffAt ℝ ∞ (fun y => coupling (E := E) (a y) (da y)) x :=
  cd_pi (f := fun k y => (boxJetL E (da y k)).comp (recover (a y))) fun k =>
    ((boxJetL E).contDiff.contDiffAt.comp x (contDiffAt_pi.mp hd k)).clm_comp
      ((recover_cd E hx).comp x ha)

/-- Drift of the spatially differentiated system. -/
def drift (a : M) (da : Sp M) (b : Drift E) : Drift (Sp E) :=
  ContinuousLinearMap.pi (fun k => b.comp (component k)) -
    (coupling (E := E) a da).comp ((snd ℝ (Sp E) (Cols E)).prod 0)

lemma drift_cd {x : D} {a : D → M} {da : D → Sp M} {b : D → Drift E}
    (hx : a x 0 0 ≠ 0) (ha : ContDiffAt ℝ ∞ a x) (hd : ContDiffAt ℝ ∞ da x)
    (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => drift (a y) (da y) (b y)) x :=
  (cd_pi (f := fun k y => (b y).comp (component k))
    (fun _ => hb.clm_comp contDiffAt_const)).sub <|
    (coupling_cd hx ha hd).clm_comp contDiffAt_const

/-- Principal-part entry in the Hessian coupling. -/
def viaSource (a : M) (da : Sp M) : E →L[ℝ] Sp E :=
  (coupling a da).comp (ContinuousLinearMap.inr ℝ _ _)

lemma viaSource_cd {x : D} {a : D → M} {da : D → Sp M}
    (hx : a x 0 0 ≠ 0) (ha : ContDiffAt ℝ ∞ a x) (hd : ContDiffAt ℝ ∞ da x) :
    ContDiffAt ℝ ∞ (fun y => viaSource (E := E) (a y) (da y)) x :=
  (coupling_cd hx ha hd).clm_comp contDiffAt_const

/-- The remaining local term on the right hand side for the linear problem,
besides the spatial derivative of the forcing. -/
def remainder (a : M) (da : Sp M) (b : Drift E) (db : Sp (Drift E)) :
    (Jet1 E × E) →L[ℝ] Sp E :=
  (ContinuousLinearMap.pi db).comp (fst ℝ _ _) -
    (viaSource a da).comp (b.comp (fst ℝ _ _) + snd ℝ _ _)

lemma remainder_cd {x : D} {a : D → M} {da : D → Sp M}
    {b : D → Drift E} {db : D → Sp (Drift E)}
    (hx : a x 0 0 ≠ 0) (ha : ContDiffAt ℝ ∞ a x) (hda : ContDiffAt ℝ ∞ da x)
    (hb : ContDiffAt ℝ ∞ b x) (hdb : ContDiffAt ℝ ∞ db x) :
    ContDiffAt ℝ ∞ (fun y => remainder (a y) (da y) (b y) (db y)) x :=
  ((cd_pi (contDiffAt_pi.mp hdb)).clm_comp contDiffAt_const).sub
    ((viaSource_cd hx ha hda).clm_comp ((hb.clm_comp contDiffAt_const).add contDiffAt_const))

end Drift

section Calculus
open Interior.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : X → E} {x : X}

lemma pd_grad (hu : ContDiffAt ℝ 2 u x) (i : Fin 4) :
    pd i (grad u) x = grad (pd i u) x := by
  funext j
  have h := congrFun (congrFun (hess_grad hu).symm i) j
  exact h.trans (pd_comm hu i j)

lemma pd_j1 (hu : ContDiffAt ℝ 2 u x) (i : Fin 4) :
    pd i (j1 u) x = j1 (pd i u) x := by
  have g := (hu.grad (k := 1) le_rfl).differentiableAt (by decide)
  refine (pd_prodMk (hu.differentiableAt (by decide)) g).trans ?_
  rw [pd_grad hu]
  rfl

lemma pd_hess (hu : ContDiffAt ℝ 3 u x) (i : Fin 4) :
    pd i (hess u) x = hess (pd i u) x := by
  have h : hess u =ᶠ[𝓝 x] grad (grad u) := by
    filter_upwards [hu.eventually (by decide)] with y hy
    exact hess_grad (hy.of_le (by decide))
  rw [h.pd_eq, pd_grad (hu.grad le_rfl), hess_grad (hu.pd i le_rfl)]
  apply grad_congr
  filter_upwards [hu.eventually (by decide)] with y hy
  exact pd_grad (hy.of_le (by decide)) _

private lemma principal_gradSp_apply (hu : ContDiffAt ℝ 3 u x) (a : M) (k : Fin 3) :
    wavePrincipal a (gradSp u) x k = wavePrincipal a (pd k.succ u) x :=
  (wavePrincipal_clm a (ContinuousLinearMap.proj k) (hu.gradSp le_rfl)).symm

variable [FiniteDimensional ℝ E]

private lemma component_gradSp (hu : ContDiffAt ℝ 2 u x) (k : Fin 3) :
    component k (j1 (gradSp u) x) = pd k.succ (j1 u) x := by
  rw [pd_j1 hu]
  change (gradSp u x k, fun i => grad (gradSp u) x i k) = _
  rw [grad_columns hu]
  rfl

lemma pd_principal {a : X → M} (hu : ContDiffAt ℝ 3 u x)
    (ha : DifferentiableAt ℝ a x) (i : Fin 4) :
    pd i (fun y => wavePrincipal (a y) u y) x =
      boxJetL E (pd i a x) (hess u x) + wavePrincipal (a x) (pd i u) x := by
  have h : DifferentiableAt ℝ (hess u) x :=
    (hess_cd (m := 1) hu le_rfl).differentiableAt (by decide)
  change pd i (fun y => boxJetL E (a y) (hess u y)) x = _
  rw [pd_bilinear _ ha h, pd_hess hu]
  rfl

/-- Differentiate an equation near x, given the equation for the derivative
of the right hand side.
`g` collects whatever is not absorbed in the drift term. -/
lemma spatial {a : X → M} {F : X → E} (b : Drift E) (g : Sp E)
    (hu : ContDiffAt ℝ 3 u x) (ha : DifferentiableAt ℝ a x) (hx : a x 0 0 ≠ 0)
    (he : (fun y => wavePrincipal (a y) u y) =ᶠ[𝓝 x] F)
    (hd : ∀ k : Fin 3, pd k.succ F x = b (pd k.succ (j1 u) x) + g k) :
    wavePrincipal (a x) (gradSp u) x =
      drift (a x) (gradSp a x) b (j1 (gradSp u) x) +
      (g - viaSource (a x) (gradSp a x) (F x)) := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by decide)
  let C := coupling (E := E) (a x) (gradSp a x)
  let V := grad (gradSp u) x
  have hh : recover (a x) (V, F x) = hess u x := by
    rw [← he.self_of_nhds]
    exact recover_hess hu2 hx
  funext k
  have hc : C (V, 0) k + C (0, F x) k =
      boxJetL E (pd k.succ a x) (hess u x) := by
    rw [← Pi.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add, ← hh]
    rfl
  change wavePrincipal (a x) (gradSp u) x k =
    b (component k (j1 (gradSp u) x)) - C (V, 0) k + (g k - C (0, F x) k)
  rw [principal_gradSp_apply hu, component_gradSp hu2, sub_add_sub_comm, hc, ← hd,
    ← he.pd_eq, pd_principal hu ha, add_sub_cancel_left]

/-- The forcing for the linear spatially differentiated equation is
a derivative of the original forcing, plus an explicit lower order term.
Equivalently, this is an identity among residuals; take f equal to the
residual everywhere, so it can be differentiated. -/
lemma linear {a : X → M} {b : X → Drift E} {f : X → E}
    (hu : ContDiffAt ℝ 3 u x) (ha : DifferentiableAt ℝ a x) (hx : a x 0 0 ≠ 0)
    (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f x)
    (he : (fun y => wavePrincipal (a y) u y) =ᶠ[𝓝 x] fun y => b y (j1 u y) + f y) :
    wavePrincipal (a x) (gradSp u) x =
      drift (a x) (gradSp a x) (b x) (j1 (gradSp u) x) +
      (gradSp f x + remainder (a x) (gradSp a x) (b x) (gradSp b x) (j1 u x, f x)) := by
  let g : Sp E := gradSp f x + fun k => gradSp b x k (j1 u x)
  have hj : DifferentiableAt ℝ (j1 u) x :=
    (j1_cd (m := 2) hu le_rfl).differentiableAt (by decide)
  rw [spatial (b x) g hu ha hx he]
  · unfold g
    rw [add_sub_assoc]
    rfl
  · intro k
    rw [pd_fun_add (hb.clm_apply hj) hf, pd_clm_apply hb hj]
    change _ + _ + _ = _ + (pd k.succ f x + pd k.succ b x (j1 u x))
    rw [add_comm (pd k.succ f x), ← add_assoc,
      add_comm (pd k.succ b x (j1 u x))]

end Calculus
end Prolong
end

namespace Cycle
open scoped RealArith

open PDE

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3

/-! ## Geometry -/

/-- Fixed inequalities between numerical radii. -/
lemma radii :
    (0 : ℝ) < 0.13039 ∧
    (0.13039 : ℝ) + 10 * 0.000001 ≤ 0.1304 ∧
    (0.1304 : ℝ) + 10 * 0.000001 < 0.131 ∧
    (0.131 : ℝ) < 1 / 2 ∧
    (0.5 : ℝ) = 1 / 2 := by norm_num

variable (s : Spec)

lemma Spec.open_I : IsOpen s.I :=
  isOpen_Ioo

lemma Spec.radius_cts : Continuous s.radius :=
  continuous_const.add (continuous_const.mul (continuous_id.div_const _))

variable {s}

namespace Valid

variable (v : Valid s)
include v

lemma T_pos : 0 < s.T := by rarith [v.o, v.period]

lemma Icc_sub : Icc 0 s.T ⊆ s.J :=
  Icc_subset_Icc (by rarith [v.o]) (by rarith [v.o])

lemma zero_mem_J : 0 ∈ s.J := v.Icc_sub ⟨le_rfl, v.T_pos.le⟩

lemma T_mem_J : s.T ∈ s.J := v.Icc_sub ⟨v.T_pos.le, le_rfl⟩

lemma J_sub : s.J ⊆ s.I :=
  Icc_subset_Ioo (by rarith [v.o]) (by rarith [v.o])

lemma zero_mem_I : 0 ∈ s.I := v.J_sub v.zero_mem_J
lemma T_mem_I : s.T ∈ s.I := v.J_sub v.T_mem_J

protected lemma range : Range s.I s.J :=
  ⟨s.open_I, isCompact_Icc, ⟨_, v.zero_mem_J⟩, v.J_sub⟩

lemma periodic : Reg s.χ := ⟨v.per, v.cutoff⟩

lemma radius_lo {t : ℝ} (ht : 0 ≤ t) : 0.13039 < s.radius t := by
  have h := div_nonneg ht v.T_pos.le
  unfold Spec.radius
  rarith [h * v.δ.1, v.δ.1, v.δ.2, radii]

lemma radius_hi {t : ℝ} (ht : t ≤ s.T) : s.radius t + s.δ < 0.131 := by
  have h : t / s.T ≤ 1 := (div_le_one v.T_pos).mpr ht
  unfold Spec.radius
  rarith [h * v.δ.1, v.δ.1, v.δ.2, radii]

lemma radius_bounds {t : ℝ} (ht : t ∈ Icc 0 s.T) :
    s.radius t ∈ Icc 0.13039 0.131 :=
  ⟨(v.radius_lo ht.1).le, by rarith [v.radius_hi ht.2, v.δ.1]⟩

lemma radius_zero : s.radius 0 < 0.1304 := by
  simp only [Spec.radius, zero_div]
  rarith [v.δ.1]

lemma radius_early {t : ℝ} (ht : t ≤ s.T / 8) :
    s.radius t + s.δ ≤ 0.1304 - 2 * s.δ := by
  have h : t / s.T ≤ 1 / 8 := (div_le_iff₀ v.T_pos).mpr (by rarith [ht])
  unfold Spec.radius
  rarith [h * v.δ.1]

lemma radius_T : 0.1304 + 2 * s.δ < s.radius s.T := by
  rw [Spec.radius, div_self v.T_pos.ne']
  rarith [v.δ.1]

lemma core_sub : s.core ⊆ s.foot :=
  fun _ hx => ⟨hx.1, hx.2.trans (le_add_of_nonneg_right v.δ.1.le)⟩

lemma foot_cyl : s.foot ⊆ High.cyl 0.131 0 s.T :=
  fun _ hx => ⟨hx.2.trans (v.radius_hi hx.1.2).le, hx.1⟩

lemma foot_sp {x : X} (hx : x ∈ s.foot) : ‖sp x‖ < 1 / 2 :=
  (norm_le_rad _).trans_lt ((v.foot_cyl hx).1.trans_lt radii.2.2.2.1)

lemma foot_reps : s.foot ⊆ slabReps (Icc 0 s.T) :=
  fun _ hx => ⟨hx.1, (v.foot_sp hx).le⟩

lemma foot_subset_slabReps : s.foot ⊆ slabReps s.J :=
  fun _ hx => ⟨v.Icc_sub hx.1, (v.foot_sp hx).le⟩

lemma foot_compact : IsCompact s.foot :=
  (isCompact_slabReps isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply 0)).inter <|
      isClosed_le (continuous_rad.comp continuous_sp)
        ((s.radius_cts.comp (continuous_apply 0)).add continuous_const))
    v.foot_reps

lemma core_compact : IsCompact s.core :=
  v.foot_compact.of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply 0)).inter <|
      isClosed_le (continuous_rad.comp continuous_sp)
        (s.radius_cts.comp (continuous_apply 0)))
    v.core_sub

end Valid

/-! ## Periodic cutoffs -/

private lemma lattice_same {y : Y} {n : Freq}
    (hy : ‖y‖ < 1 / 2) (h : ‖y + latt n‖ ≤ 1 / 2) : n = 0 := by
  have hh := norm_sub_le (y + latt n) y
  rw [add_sub_cancel_left] at hh
  have hn : ‖latt n‖ < 1 := by rarith [hh, h, hy]
  funext i
  have hi := (norm_le_pi_norm (latt n) i).trans_lt hn
  rw [Real.norm_eq_abs, latt] at hi
  have : |n i| < 1 := by exact_mod_cast hi
  change n i = 0
  rw [abs_lt] at this
  omega

private lemma Valid.mask_aux (v : Valid s) :
    ∃ μ : X → ℝ, Regular s.I μ ∧ EqOn μ 1 s.core ∧
      ∀ x ∈ slabReps (Icc 0 s.T), x ∉ s.foot → μ =ᶠ[𝓝 x] 0 := by
  let A := slabReps (Icc 0 s.T) ∩ {x | s.radius (x 0) + s.δ ≤ rad (sp x)}
  have hA : IsCompact A :=
    (isCompact_slabReps isCompact_Icc).inter_right <|
      isClosed_le ((s.radius_cts.comp (continuous_apply 0)).add continuous_const)
        (continuous_rad.comp continuous_sp)
  have hd : Disjoint s.core (copies4 A) := by
    refine disjoint_left.mpr ?_
    rintro x hx ⟨n, hm⟩
    have hy : ‖sp (x + latt4 n)‖ ≤ 1 / 2 := hm.1.2
    rw [sp_add_latt4] at hy
    rw [lattice_same (v.foot_sp (v.core_sub hx)) hy, latt4_zero, add_zero] at hm
    exact (lt_add_of_pos_right (s.radius (x 0)) v.δ.1).not_ge
      (le_trans hm.2 hx.2)
  obtain ⟨μ, hper, hc, _, h1, h0⟩ :=
    exists_contDiff_cutoff4_of_isCompact v.core_compact (isPeriodicSet4_copies4 A)
      (isClosed_copies4 hA) hd
  refine ⟨μ, ⟨hper.mono (subset_univ _), hc.contDiffOn⟩, ?_, ?_⟩
  · exact fun _ hx => (h1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  · intro x hx hf
    have hm : x ∈ copies4 A :=
      subset_copies4 _ ⟨hx, (not_le.mp fun hh => hf ⟨hx.1, hh⟩).le⟩
    exact h0.filter_mono (nhds_le_nhdsSet hm)

/-- A cutoff on the spatial disk extending periodically. -/
lemma cutoff_disk {r R : ℝ} (h : r < R) (hr : r < 1 / 2) :
    ∃ χ : Y → ℝ, ContDiff ℝ ∞ χ ∧ IsPeriodic χ ∧
      (∀ y, rad y ≤ r → χ y = 1) ∧
      (∀ y, ‖y‖ ≤ 1 / 2 → R ≤ rad y → χ y = 0) := by
  let A := {y : Y | rad y ≤ r}
  let B := Metric.closedBall (0 : Y) (1 / 2) ∩ {y | R ≤ rad y}
  have hB : IsCompact B :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_rad)
  have hd : Disjoint (copies A) (copies B) := by
    refine disjoint_left.mpr ?_
    rintro x ⟨m, hm⟩ hx
    obtain ⟨n, hn⟩ := (isPeriodicSet_copies B x m).mpr hx
    have hn' := mem_closedBall_zero_iff.mp hn.1
    rw [lattice_same ((norm_le_rad _).trans_lt (lt_of_le_of_lt hm hr)) hn', latt_zero,
      add_zero] at hn
    exact h.not_ge (le_trans hn.2 hm)
  obtain ⟨χ, hp, hc, _, h1, h0⟩ := exists_contDiff_cutoff _ _
    (isPeriodicSet_copies A) (isClosed_copies (isCompact_rad_le _))
    (isPeriodicSet_copies B) (isClosed_copies hB) hd
  exact ⟨χ, hc, hp, fun y hy =>
    (h1.filter_mono (nhds_le_nhdsSet (subset_copies A hy))).self_of_nhds,
    fun y hy hm => (h0.filter_mono (nhds_le_nhdsSet (subset_copies B
      ⟨mem_closedBall_zero_iff.mpr hy, hm⟩))).self_of_nhds⟩

/-! ## Local Sobolev estimates -/

open MeasureTheory

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {J J' : Set X} {k k' l : ℕ}
  {f f' : X → E} {g : X → F} {h : X → G}
  {R S a b : ℝ}

@[expose] def Sob (J : Set X) (k : ℕ) (f : X → E) (R : ℝ) : Prop :=
  Gauge.L2 (volume.restrict J) (jnorm k f) R

namespace Sob

lemma ball (hf : Sob J k f R) :
    Gauge.L2 (volume.restrict J) (jnorm k f) R := hf

lemma nonneg (hf : Sob J k f R) : 0 ≤ R :=
  hf.ball.lnonneg

lemma le (hf : Sob J k f R) : High.sob J k f ≤ R :=
  Gauge.L_valid.norm_le hf.ball

lemma mono (hf : Sob J k f R) (hle : R ≤ S) : Sob J k f S :=
  hf.ball.lmono hle

lemma subset (hf : Sob J k f R) (hJ : J' ⊆ J) : Sob J' k f R :=
  hf.ball.lsubset hJ

lemma zero : Sob J k (0 : X → E) 0 := by
  have e : jnorm k (0 : X → E) = 0 := funext fun _ => jnorm_zero_fun
  rw [Sob, e]
  exact Gauge.ball.lzero

private lemma norm_j {x : X} : ‖jnorm k f x‖ = jnorm k f x :=
  Real.norm_of_nonneg (jnorm_nonneg _ _ _)

lemma lower (hf : Sob J k f R) (hkl : k' ≤ k) : Sob J k' f R :=
  hf.ball.ldom fun _ => by rw [norm_j, norm_j]; exact jnorm_mono hkl

lemma dom (hf : Sob J k f R) (hJ : MeasurableSet J)
    (hd : ∀ x ∈ J, jnorm l g x ≤ jnorm k f x) : Sob J l g R :=
  hf.ball.ldom_ae <| (ae_restrict_mem hJ).mono fun x hx => by rw [norm_j, norm_j]; exact hd x hx

lemma congr (hf : Sob J k f R) (hJ : MeasurableSet J)
    (he : ∀ x ∈ J, f' =ᶠ[𝓝 x] f) : Sob J k f' R :=
  hf.dom hJ fun x hx => (jnorm_congr (he x hx)).le

lemma scale (hf : Sob J k f R) (hJ : MeasurableSet J) (ha : 0 ≤ a)
    (hd : ∀ x ∈ J, jnorm l g x ≤ a * jnorm k f x) : Sob J l g (a * R) :=
  hf.ball.lscale_ae ha <| (ae_restrict_mem hJ).mono fun x hx => by rw [norm_j, norm_j]; exact hd x hx

lemma pair (hf : Sob J k f R) (hg : Sob J k' g S) (hJ : MeasurableSet J)
    (hd : ∀ x ∈ J, jnorm l h x ≤ jnorm k f x + jnorm k' g x) : Sob J l h (R + S) :=
  hf.ball.lpair_ae hg.ball <| (ae_restrict_mem hJ).mono fun x hx => by
    rw [norm_j, norm_j, norm_j]
    exact hd x hx

lemma scale_pair (hf : Sob J k f R) (hg : Sob J k' g S) (hJ : MeasurableSet J)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ∀ x ∈ J, jnorm l h x ≤ a * jnorm k f x + b * jnorm k' g x) :
    Sob J l h (a * R + b * S) :=
  (hf.ball.lmul_norm ha).lpair_ae (hg.ball.lmul_norm hb) <|
    (ae_restrict_mem hJ).mono fun x hx => by
      rw [norm_j, norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        norm_norm, norm_norm, norm_j, norm_j]
      exact hd x hx

lemma extend (hf : Sob J k f R) (hJ : MeasurableSet J) (hJ' : MeasurableSet J')
    (hz : ∀ x ∈ J', x ∉ J → f =ᶠ[𝓝 x] 0) : Sob J' k f R :=
  (hf.ball.lindicator hJ).lrestrict.lcongr <| (ae_restrict_mem hJ').mono fun x hx => by
    by_cases hx' : x ∈ J
    · exact indicator_of_mem hx' _
    · rw [indicator_of_notMem hx', jnorm_congr (hz x hx hx'), jnorm_zero_fun]

lemma add (hf : Sob J k f R) (hf' : Sob J k f' S) (hJ : MeasurableSet J)
    (h : High.Nice J f) (h' : High.Nice J f') : Sob J k (f + f') (R + S) :=
  hf.pair hf' hJ fun x hx => jnorm_add ((h x hx).of_le toInfty) ((h' x hx).of_le toInfty)

lemma sub (hf : Sob J k f R) (hf' : Sob J k f' S) (hJ : MeasurableSet J)
    (h : High.Nice J f) (h' : High.Nice J f') : Sob J k (f - f') (R + S) :=
  hf.pair hf' hJ fun x hx => jnorm_sub ((h x hx).of_le toInfty) ((h' x hx).of_le toInfty)

lemma bound (hJ : IsCompact J) (ha : 0 ≤ a) (h : ∀ x ∈ J, jnorm k f x ≤ a) :
    Sob J k f (Real.sqrt (volume.real J) * a) := by
  have : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hJ.measure_lt_top⟩
  rw [← measureReal_restrict_apply_univ]
  exact Gauge.ball.lbound ha <| (ae_restrict_mem hJ.measurableSet).mono fun x hx => by
    rw [norm_j]
    exact h x hx

lemma fromNice (h : High.Nice J f) (hJ : IsCompact J) (k : ℕ) :
    Sob J k f (High.sob J k f) := by
  have hc : ContinuousOn (jnorm k f) J :=
    fun x hx => ((h x hx).of_le toInfty).continuousAt_jnorm.continuousWithinAt
  obtain ⟨a, ha⟩ := hJ.bddAbove_image hc
  have hh := bound hJ (le_max_right a 0) (fun x hx => le_max_of_le_left (ha (mem_image_of_mem _ hx)))
  exact Gauge.L_valid.self ⟨_, hh.ball⟩

lemma shift (hf : Sob J k f R) (y : X) (h : MapsTo (· + y) J' J) :
    Sob J' k (fun x => f (x + y)) R := by
  have mp := measurePreserving_add_right (volume : Measure X) y
  have emb : MeasurableEmbedding (· + y) :=
    (Homeomorph.addRight y).measurableEmbedding
  exact ((hf.ball.lmp (mp.restrict_preimage_emb emb J)).lsubset h).lcongr
    (Eventually.of_forall fun x => (jnorm_comp_add_right k f y x).symm)

lemma empty : Sob ∅ k f 0 :=
  (zero (E := E)).congr MeasurableSet.empty fun _ hx => hx.elim

lemma union (hf : Sob J k f R) (hf' : Sob J' k f S)
    (hJ : MeasurableSet J) (hJ' : MeasurableSet J') :
    Sob (J ∪ J') k f (R + S) :=
  (hf.ball.lindicator hJ).lrestrict.lpair_ae (hf'.ball.lindicator hJ').lrestrict <|
    (ae_restrict_mem (hJ.union hJ')).mono fun x hx => by
      rcases hx with hx | hx
      · rw [indicator_of_mem hx]; exact le_add_of_nonneg_right (norm_nonneg _)
      · rw [indicator_of_mem hx]; exact le_add_of_nonneg_left (norm_nonneg _)

lemma cover {ι : Type*} (t : Finset ι) (A : ι → Set X)
    (h : ∀ i ∈ t, MeasurableSet (A i) ∧ Sob (A i) k f R)
    (hc : ∀ x ∈ J, ∃ i ∈ t, x ∈ A i) :
    Sob J k f (t.card * R) := by
  classical
  suffices Sob (⋃ i ∈ t, A i) k f (t.card * R) by
    exact this.subset fun x hx => by
      obtain ⟨i, hi, hxi⟩ := hc x hx
      exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  clear hc
  induction t using Finset.induction_on with
  | empty => simpa using (empty (k := k) (f := f))
  | @insert i t hi ih =>
    have hz := h i (Finset.mem_insert_self _ _)
    have ht (j) (hj : j ∈ t) := h j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hi, Finset.set_biUnion_insert, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]
    exact hz.2.union (ih ht) hz.1 (t.measurableSet_biUnion fun j hj => (ht j hj).1)

end Sob

lemma Valid.nice (v : Valid s) (hf : Regular s.I f) : High.Nice (slab s.J) f :=
  fun _ hx => hf.cdAt s.open_I (v.range.slab hx)

lemma Valid.foot_nice (v : Valid s) (hf : Regular s.I f) : High.Nice s.foot f :=
  fun _ hx => v.nice hf _ (v.foot_subset_slabReps hx).1

lemma Valid.sob (v : Valid s) (hf : Regular s.I f) (h : J ⊆ slabReps s.J) (k : ℕ) :
    Sob J k f (Real.sqrt (volume.real s.J) * full s.J k f) := by
  have : Sob (slabReps s.J) k f (bulk s.J k f) := hf.bulk_ball v.range k
  exact (this.subset h).mono (hf.bulk_le v.range k)

/-- Cut off the forcing to a neighborhood of the domain of dependence,
so that the solution can be estimated in terms of local norms on the
footprint. We estimate here on the period itself, not beyond it. -/
lemma Valid.exists_mask (v : Valid s) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ μ : X → ℝ, Regular s.I μ ∧ EqOn μ 1 s.core ∧
    ∀ k : ℕ, ∃ C > 0, ∀ f : X → E, Regular s.I f →
      bulk (Icc 0 s.T) k (μ • f) ≤ C * High.sob s.foot k f := by
  obtain ⟨μ, hμ, he, hz⟩ := v.mask_aux
  refine ⟨μ, hμ, he, fun k => ?_⟩
  obtain ⟨B, hB, hb⟩ := outer_bound (m := k) v.foot_compact
    (fun x hx => (v.foot_nice hμ x hx).of_le toInfty)
  refine ⟨2^k * B, by positivity, fun f hf => ?_⟩
  have hm := v.foot_compact.measurableSet
  have hh : Sob s.foot k (μ • f) (2^k * B * High.sob s.foot k f) := by
    refine (Sob.fromNice (v.foot_nice hf) v.foot_compact k).scale hm (by positivity) ?_
    intro x hx
    exact (jnorm_smul ((v.foot_nice hμ x hx).of_le toInfty)
      ((v.foot_nice hf x hx).of_le toInfty)).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb x hx) (by positivity)) (jnorm_nonneg _ _ _)
  change High.sob _ _ _ ≤ _
  refine (hh.extend hm (isCompact_slabReps isCompact_Icc).measurableSet ?_).le
  intro x hx hn
  filter_upwards [hz x hx hn] with y hy
  simp [hy]

/-! ## The operator of a cycle -/

open WJ

lemma reg_app {I : Set ℝ} {A : X → E →L[ℝ] F} (ha : Regular I A) (hf : Regular I f) :
    Regular I (fun x => A x (f x)) :=
  ha.bilinear hf (.id _ _)

lemma reg_jet {I : Set ℝ} (hI : IsOpen I) (hf : Regular I f) : Regular I (j1 f) :=
  hf.prodMk (hf.grad hI)

lemma reg_principal [FiniteDimensional ℝ E] {I : Set ℝ} {a : X → Mat 4 4}
    (hI : IsOpen I) (ha : Regular I a) (hf : Regular I f) :
    Regular I (fun x => wavePrincipal (a x) f x) := by
  have hh : Regular I (hess f) :=
    Regular.pi fun i => Regular.pi fun j => (hf.pd hI j).pd hI i
  exact ha.bilinear hh (boxJetL E)

lemma jet_sub {x : X} (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f' x) :
    j1 (f - f') x = j1 f x - j1 f' x :=
  Prod.ext rfl (funext fun _ => pd_sub hf hf')

lemma jet_smul (c : ℝ) (f : X → E) (x : X) : j1 (c • f) x = c • j1 f x :=
  Prod.ext rfl (grad_const_smul c f x)

variable {m : ℕ} {P : ℝ} {L : Op E}

lemma Good.reg_apply [FiniteDimensional ℝ E] (h : Good s L m P) (hf : Regular s.I f) :
    Regular s.I (L.apply f) :=
  (reg_principal s.open_I h.reg_a hf).sub
    ((reg_app h.reg_b (reg_jet s.open_I hf)).add (h.reg hf))

lemma Op.apply_jet (L : Op E) (f : X → E) (x : X) :
    L.apply f x = wavePrincipal (L.a x) f x - (L.b x (j1 f x) + L.signal f x) := rfl

lemma Good.apply_sub (h : Good s L m P) (hf : Regular s.I f) (hf' : Regular s.I f') :
    EqOn (L.apply (f - f')) (L.apply f - L.apply f') (slab s.I) := by
  intro x hx
  have e : wavePrincipal (L.a x) (f-f') x = _ :=
    wavePrincipal_sub (L.a x)
      ((hf.cdAt s.open_I hx).of_le (by decide)) ((hf'.cdAt s.open_I hx).of_le (by decide))
  rw [Pi.sub_apply, L.apply_jet, L.apply_jet, L.apply_jet, e, h.sub hf hf' hx, Pi.sub_apply,
    jet_sub (hf.diff s.open_I hx) (hf'.diff s.open_I hx), map_sub, sub_add_sub_comm]
  exact sub_sub_sub_comm _ _ _ _

lemma Good.apply_smul (h : Good s L m P) (hf : Regular s.I f) (c : ℝ) :
    EqOn (L.apply (c • f)) (c • L.apply f) (slab s.I) := by
  intro x hx
  have e : wavePrincipal (L.a x) (c • f) x = _ := wavePrincipal_const_smul (L.a x) c f x
  rw [Pi.smul_apply, L.apply_jet, L.apply_jet, e, h.smul hf c hx, Pi.smul_apply, jet_smul,
    map_smul, ← smul_add, ← smul_sub]

/-- Congruence from equality on a nondegenerate closed interval. -/
lemma at_closed {I : Set ℝ} {a b : ℝ} (hJ : Range I (Icc a b)) (hab : a < b)
    (hf : Regular I f) (hf' : Regular I f') (he : EqOn f f' (slab (Icc a b))) (m : ℕ) :
    EqOn (atNorm m f) (atNorm m f') (Icc a b) := by
  refine EqOn.of_subset_closure (s := Ioo a b) ?_
    ((hf.continuousOn_atNorm hJ.isOpen m).mono hJ.subset)
    ((hf'.continuousOn_atNorm hJ.isOpen m).mono hJ.subset)
    Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
  intro t ht
  apply atNorm_congr
  intro y
  have h : tx t y ∈ slab (Ioo a b) := by simpa [slab] using ht
  filter_upwards [(isOpen_slab isOpen_Ioo).mem_nhds h] with x hx
  exact he (Ioo_subset_Icc_self hx)

lemma full_closed {I : Set ℝ} {a b : ℝ} (hJ : Range I (Icc a b)) (hab : a < b)
    (hf : Regular I f) (hf' : Regular I f') (he : EqOn f f' (slab (Icc a b))) (m : ℕ) :
    full (Icc a b) m f = full (Icc a b) m f' :=
  congrArg sSup (at_closed hJ hab hf hf' he m).image_eq

lemma bulk_closed {I : Set ℝ} {a b : ℝ} (hJ : Range I (Icc a b)) (hab : a < b)
    (hf : Regular I f) (hf' : Regular I f') (he : EqOn f f' (slab (Icc a b))) (m : ℕ) :
    bulk (Icc a b) m f = bulk (Icc a b) m f' := by
  have e := (at_closed hJ hab hf hf' he m).aeEq_restrict measurableSet_Icc (μ := volume)
  exact le_antisymm
    ((hf.bulk_time hJ).mp ((hf'.bulk_time_ball hJ m).lcongr e.symm))
    ((hf'.bulk_time hJ).mp ((hf.bulk_time_ball hJ m).lcongr e))

lemma Valid.J_interval (v : Valid s) : -s.o < s.T + s.o := by rarith [v.o, v.T_pos]

lemma Valid.J_nhds (v : Valid s) {x : X} (hx : x 0 ∈ Icc 0 s.T) : slab s.J ∈ 𝓝 x := by
  have : s.J ∈ 𝓝 (x 0) :=
    Icc_mem_nhds (by rarith [v.o, hx.1]) (by rarith [v.o, hx.2])
  exact (continuous_apply (0 : Fin 4)).continuousAt.preimage_mem_nhds this

lemma Hom.full_eq [FiniteDimensional ℝ E] (hf : Hom s L f)
    (v : Valid s) (h : Good s L m P) (k : ℕ) : full s.J k (L.apply f) = 0 :=
  (full_closed v.range v.J_interval (h.reg_apply hf.reg) Regular.zero hf.eqn k).trans
    (full_zero _ _)

lemma Hom.sub (hf : Hom s L f) (hf' : Hom s L f')
    (v : Valid s) (h : Good s L m P) : Hom s L (f - f') := by
  refine ⟨hf.reg.sub hf'.reg, fun x hx => ?_⟩
  rw [h.apply_sub hf.reg hf'.reg (v.range.slab hx), Pi.sub_apply, hf.eqn hx, hf'.eqn hx, sub_self]
  rfl

lemma Hom.smul (hf : Hom s L f) (v : Valid s) (h : Good s L m P) (c : ℝ) :
    Hom s L (c • f) := by
  refine ⟨hf.reg.const_smul _, fun x hx => ?_⟩
  rw [h.apply_smul hf.reg c (v.range.slab hx), Pi.smul_apply, hf.eqn hx, Pi.zero_apply, smul_zero]

lemma Spec.reset_smul (s : Spec) (c : ℝ) (f : X → E) :
    s.reset (c • f) = c • s.reset f := by
  simp only [Spec.reset, state_const_smul, cut_smul]

namespace Valid

variable (v : Valid s)
include v

lemma init (hf : Regular s.I f) : GoodState (state f 0) :=
  hf.state s.open_I v.zero_mem_I

lemma reset (hf : Regular s.I f) : GoodState (s.reset f) :=
  (hf.state s.open_I v.T_mem_I).cut v.periodic

lemma reset_sub (hf : Regular s.I f) (hf' : Regular s.I f') :
    s.reset (f - f') = s.reset f - s.reset f' := by
  simp only [Spec.reset, hf.state_sub hf' s.open_I v.T_mem_I, cut_sub]

lemma cut_bound (m : ℕ) :
    ∃ C > 0, ∀ f : X → E, Regular s.I f →
      energy m (s.reset f) ≤ C * energy m (state f s.T) := by
  obtain ⟨B, b⟩ := v.periodic.bound m
  exact ⟨2^m * max B 1, by positivity, fun f hf =>
    (hf.state s.open_I v.T_mem_I).energy_cut v.periodic (fun y => le_max_of_le_left (b y))⟩

lemma reset_bound (hm : 1 ≤ m) :
    ∃ C > 0, ∀ f : X → E, Regular s.I f → energy m (s.reset f) ≤ C * full s.J m f := by
  obtain ⟨C, hC, h⟩ := v.cut_bound (E := E) m
  refine ⟨C * 2, by positivity, fun f hf => (h f hf).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.energy_full v.range v.T_mem_J hm) hC.le

lemma gradSp_bound (hm : 1 ≤ m) :
    ∃ C > 0, ∀ f : X → E, Regular s.I f →
      energy m (gradState (s.reset f)) ≤ energy m (s.reset (gradSp f)) + C * full s.J m f := by
  obtain ⟨B, b⟩ := v.periodic.bound (m+1)
  refine ⟨2^m * max B 1 * 2, by positivity, fun f hf => ?_⟩
  refine ((v.reset hf).grad.energy_tri (v.reset (hf.gradSp s.open_I)) m).trans ?_
  gcongr
  rw [Spec.reset, Spec.reset, hf.state_gradSp s.open_I v.T_mem_I, mul_assoc _ 2]
  exact ((hf.state s.open_I v.T_mem_I).grad_cut v.periodic
    (fun y => le_max_of_le_left (b y))).trans <|
    mul_le_mul_of_nonneg_left (hf.energy_full v.range v.T_mem_J hm) (by positivity)

end Valid

local notation "M" => Mat 4 4

lemma dual_lorentz {a : M} (ha : Sliced a⁻¹) : Lorentz a :=
  lorentz_inv_iff.mp ha.toLorentz

lemma dual_neg {a : M} (ha : Sliced a⁻¹) : a 0 0 < 0 := by
  have h := ha.inv_neg
  rwa [(dual_lorentz ha).inv_inv] at h

lemma dual_nhds {a : M} (ha : Sliced a⁻¹) :
    ∀ᶠ b in 𝓝 a, b.IsSymm → Sliced b⁻¹ := by
  have c := (contDiffAt_matrix_inv (k := 0) (dual_lorentz ha).det_ne).continuousAt
  exact (c.eventually ha.eventually_symm).mono fun _ hb hs => hb hs.inv

namespace Good

lemma sliced (h : Good s L m P) (v : Valid s) {x} (hx : x ∈ slab s.J) :
    Sliced (L.a x)⁻¹ :=
  v.sliced _ (h.compact hx)

lemma g_cd (h : Good s L m P) (v : Valid s) {x} (hx : x ∈ slab s.J) :
    ContDiffAt ℝ ∞ (fun y => (L.a y)⁻¹) x :=
  (v.nice h.reg_a _ hx).matrix_inv (dual_lorentz (h.sliced v hx)).det_ne

lemma wider (h : Good s L m P) (v : Valid s) :
    ∃ I ⊆ s.I, Range I s.J ∧ ∀ x ∈ slab I, Sliced (L.a x)⁻¹ := by
  let U : Set X := {x | Sliced (L.a x)⁻¹}
  let ψ := txCLE 3
  have hU : slab s.J ⊆ interior U := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(v.nice h.reg_a _ hx).continuousAt.eventually (dual_nhds (h.sliced v hx)),
      (isOpen_slab s.open_I).mem_nhds (v.range.slab hx)] with y hh hy
    exact hh (h.symm y hy)
  have hp : s.J ×ˢ cell ⊆ ψ ⁻¹' (interior U) :=
    fun _ hx => hU hx.1
  obtain ⟨I, A, hI, _, hJ, hA, ha⟩ := generalized_tube_lemma v.range.compact compact_cell
    (isOpen_interior.preimage ψ.continuous) hp
  refine ⟨I ∩ s.I, inter_subset_right,
    ⟨hI.inter s.open_I, v.range.compact, v.range.ne, subset_inter hJ v.J_sub⟩, fun x hx => ?_⟩
  rw [← h.reg_a.per.reduce4 hx.2]
  have hy : ψ (x 0, reduce (sp x)) ∈ interior U :=
    ha ⟨hx.1, hA (norm_reduce_le _)⟩
  change ψ (x 0, reduce (sp x)) ∈ U
  exact interior_subset hy

/-! ## Domain of dependence -/

variable (ok : Good s L m P) (v : Valid s) {x : X} {t : ℝ}
include ok v

lemma signal_zero (hf : Regular s.I f) (ht : t ∈ Icc 0 s.T)
    (he : ∀ y ∈ slab (Ioo s.o t), rad (sp y) ≤ 0.13039 → f y = 0 ∧ grad f y = 0)
    (hx : x ∈ slab s.I) (htx : x 0 < t + 3 * s.o) :
    L.signal f x = 0 := by
  apply norm_le_zero_iff.mp
  have hd := ok.delay f hf t ht 0 le_rfl
  rw [mul_zero] at hd
  refine (norm_le_jnorm _ _ _).trans (hd ?_ x hx htx)
  intro y hy hb
  have hy' : y ∈ slab s.I := v.J_sub <| v.Icc_sub
    ⟨(v.o.trans hy.1).le, hy.2.le.trans ht.2⟩
  obtain ⟨h0, h1⟩ := he y hy hb
  refine (jnorm_succ_grad (m := 0) (hf.cd_succ s.open_I hy')).trans ?_
  simp [jnorm_zero, h0, h1]

lemma signal_eq (hf : Regular s.I f) (hf' : Regular s.I f') (ht : t ∈ Icc 0 s.T)
    (he : ∀ y ∈ slab (Ioo s.o t), rad (sp y) ≤ 0.13039 → j1 f y = j1 f' y)
    (hx : x ∈ slab s.I) (htx : x 0 < t + 3 * s.o) :
    L.signal f x = L.signal f' x := by
  apply sub_eq_zero.mp
  rw [← Pi.sub_apply, ← ok.sub hf hf' hx]
  refine ok.signal_zero v (hf.sub hf') ht ?_ hx htx
  intro y hy hb
  have hy' : y ∈ slab s.I := v.J_sub <| v.Icc_sub
    ⟨(v.o.trans hy.1).le, hy.2.le.trans ht.2⟩
  have hj : j1 (f - f') y = 0 := by
    rw [jet_sub (hf.diff s.open_I hy') (hf'.diff s.open_I hy'), he y hy hb, sub_self]
  exact ⟨congrArg Prod.fst hj, congrArg Prod.snd hj⟩

lemma signal_start (hf : Regular s.I f) (hx : x ∈ slab s.I) (ht : x 0 < 3 * s.o) :
    L.signal f x = 0 :=
  ok.signal_zero v hf (left_mem_Icc.mpr v.T_pos.le)
    (fun y hy => (not_lt_of_ge v.o.le (hy.1.trans hy.2)).elim)
    hx (by rwa [zero_add])

variable [FinitePropagation] [FiniteDimensional ℝ E]

private lemma dep_zero {K : Set X} (hK : K ⊆ slab s.J)
    (hd : Depends (fun y => (L.a y)⁻¹) K {x | x 0 = 0})
    (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y)
    (he : ∀ y ∈ K, wavePrincipal (L.a y) f y = L.b y (j1 f y))
    (hz : ∀ z, tx 0 z ∈ K → ∀ᶠ y in 𝓝 z, (state f 0).1 y = 0 ∧ (state f 0).2 y = 0) :
    ∀ y ∈ K, f y = 0 ∧ grad f y = 0 := by
  have hs (y) (hy : y ∈ K) := ok.sliced v (hK hy)
  have cb : ContinuousOn (fun y => ‖L.b y‖) K :=
    fun y hy => (v.nice ok.reg_b y (hK hy)).continuousAt.norm.continuousWithinAt
  refine Depends.zero hd
    (fun y hy => (ok.g_cd v (hK hy)).of_le (by decide)) hs hf cb ?_ ?_
  · intro y hy
    rw [(dual_lorentz (hs y hy)).inv_inv, he y hy]
    exact (L.b y).le_opNorm _
  · rintro y ⟨hy, hy0 : y 0 = 0⟩
    have ey : tx 0 (sp y) = y := by rw [← hy0, tx_sp]
    have hb := hz (sp y) (by rwa [ey])
    rw [← grad_const (0:E) y]
    refine eq_jet_of_slice ((hf y hy).differentiableAt (by decide))
      (differentiableAt_const _) ?_ ?_
    · rw [hy0]
      exact hb.mono fun _ h => h.1
    · have h : pd 0 f (tx 0 (sp y)) = 0 := hb.self_of_nhds.2
      rw [pd_const]
      rwa [ey] at h

private lemma dep_eq {K : Set X} (hK : K ⊆ slab s.J)
    (hd : Depends (fun y => (L.a y)⁻¹) K {x | x 0 = 0})
    (hf : ∀ y ∈ K, ContDiffAt ℝ 2 f y) (hf' : ∀ y ∈ K, ContDiffAt ℝ 2 f' y)
    (he : ∀ y ∈ K,
      wavePrincipal (L.a y) f y - L.b y (j1 f y) =
      wavePrincipal (L.a y) f' y - L.b y (j1 f' y))
    (hz : ∀ z, tx 0 z ∈ K → ∀ᶠ y in 𝓝 z,
      (state f 0).1 y = (state f' 0).1 y ∧ (state f 0).2 y = (state f' 0).2 y) :
    EqOn (j1 f) (j1 f') K := by
  have hj (y) (hy : y ∈ K) : j1 (f - f') y = j1 f y - j1 f' y :=
    jet_sub ((hf y hy).differentiableAt (by decide)) ((hf' y hy).differentiableAt (by decide))
  suffices ∀ y ∈ K, (f - f') y = 0 ∧ grad (f - f') y = 0 from fun y hy =>
    sub_eq_zero.mp ((hj y hy).symm.trans (Prod.ext (this y hy).1 (this y hy).2))
  refine ok.dep_zero v hK hd (fun y hy => (hf y hy).sub (hf' y hy)) ?_ ?_
  · intro y hy
    refine (wavePrincipal_sub _ (hf y hy) (hf' y hy)).trans ?_
    rw [hj y hy, map_sub]
    rw [← sub_eq_zero, sub_sub_sub_comm, he y hy, sub_self]
  · intro z hz'
    have hc : ContinuousAt (tx 0) z := continuousAt_const.tx continuousAt_id
    filter_upwards [hz z hz', hc.eventually ((hf _ hz').eventually (by decide)),
      hc.eventually ((hf' _ hz').eventually (by decide))] with y he hy hy'
    exact ⟨sub_eq_zero.mpr he.1,
      (pd_sub (hy.differentiableAt (by decide)) (hy'.differentiableAt (by decide))).trans
        (sub_eq_zero.mpr he.2)⟩

/-- Uniqueness for the local part on any subinterval. -/
lemma eq_slab {I : Set ℝ} (hi : I.OrdConnected) (h0 : 0 ∈ I) (hJ : I ⊆ s.J)
    (hf : Regular s.I f) (hf' : Regular s.I f')
    (he : ∀ y ∈ slab I,
      wavePrincipal (L.a y) f y - L.b y (j1 f y) =
      wavePrincipal (L.a y) f' y - L.b y (j1 f' y))
    (hz : state f 0 = state f' 0) :
    EqOn (j1 f) (j1 f') (slab I) := by
  refine ok.dep_eq v (fun _ hy => hJ hy) (Depends.slab hi h0 ?_ ?_ ?_)
    (fun y hy => (v.nice hf y (hJ hy)).of_le (by decide))
    (fun y hy => (v.nice hf' y (hJ hy)).of_le (by decide)) he ?_
  · exact fun y hy => (ok.g_cd v (hJ hy)).continuousAt.continuousWithinAt
  · exact fun y hy => ok.sliced v (hJ hy)
  · exact (ok.reg_a.per.comp (·⁻¹)).mono (hJ.trans v.J_sub)
  · rw [hz]
    exact fun _ _ => .of_forall fun _ => ⟨rfl, rfl⟩

/-- Uniqueness of germs near a seam point, for the local equation. -/
lemma eq_germ {z : Y} (hf : ContDiffAt ℝ 2 f (tx 0 z)) (hf' : ContDiffAt ℝ 2 f' (tx 0 z))
    (he : ∀ᶠ y in 𝓝 (tx 0 z),
      wavePrincipal (L.a y) f y - L.b y (j1 f y) =
      wavePrincipal (L.a y) f' y - L.b y (j1 f' y))
    (hz : ∀ᶠ y in 𝓝 z, (state f 0).1 y = (state f' 0).1 y ∧ (state f 0).2 y = (state f' 0).2 y) :
    f =ᶠ[𝓝 (tx 0 z)] f' := by
  have hx : tx 0 z ∈ slab s.J := v.zero_mem_J
  have hj : slab s.J ∈ 𝓝 (tx 0 z) := v.J_nhds ⟨le_rfl, v.T_pos.le⟩
  have hsp : Tendsto sp (𝓝 (tx 0 z)) (𝓝 z) := continuous_sp.continuousAt
  obtain ⟨K, hK, hh, hd⟩ := Depends.germ (ok.g_cd v hx).continuousAt (ok.sliced v hx)
    (inter_mem hj (((hf.eventually (by decide)).and (hf'.eventually (by decide))).and
      (he.and (hsp.eventually hz.eventually_nhds))))
  have eq := ok.dep_eq v (fun _ hy => (hh hy).1) hd (fun _ hy => (hh hy).2.1.1)
    (fun _ hy => (hh hy).2.1.2) (fun _ hy => (hh hy).2.2.1) (fun _ hy => (hh hy).2.2.2)
  filter_upwards [hK] with y hy
  exact congrArg Prod.fst (eq hy)

private lemma jet_core (out : Out s L) (hf : Regular s.I f)
    (he : EqOn (L.apply f) 0 s.core)
    (hz : ∀ y, rad y < 0.1304 → (state f 0).1 y = 0 ∧ (state f 0).2 y = 0)
    (hx : x ∈ s.core) :
    f x = 0 ∧ grad f x = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (x 0 / s.o)
  rw [div_lt_iff₀ v.o] at hn
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    exact False.elim (hn.not_ge hx.1.1)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    let t := min (n * s.o) s.T
    have ht : t ∈ Icc 0 s.T :=
      ⟨le_min (mul_nonneg (Nat.cast_nonneg _) v.o.le) v.T_pos.le, min_le_right ..⟩
    have prev (y : X) (hy : y ∈ slab (Ioo s.o t)) (hr : rad (sp y) ≤ 0.13039) :
        f y = 0 ∧ grad f y = 0 := by
      have hy' : y 0 ∈ Icc 0 s.T := ⟨(v.o.trans hy.1).le, hy.2.le.trans ht.2⟩
      exact ih ⟨hy', hr.trans (v.radius_lo hy'.1).le⟩ (hy.2.trans_le (min_le_left ..))
    let K := s.core ∩ {y | y 0 ≤ x 0}
    have hK : K ⊆ slab s.J := fun _ hy => v.Icc_sub hy.1.1
    refine ok.dep_zero v hK ?_
      (fun y hy => (v.nice hf y (hK hy)).of_le (by decide)) ?_ ?_ _ ⟨hx, le_refl (x 0)⟩
    · apply Depends.forward <| v.core_compact.inter_right
        (isClosed_le (continuous_apply 0) continuous_const)
      intro y hy
      rcases hy.1.1.1.eq_or_lt with e | e
      · exact Or.inr e.symm
      left
      refine (out y hy.1 e).inter ?_
      intro b hb _
      filter_upwards [self_mem_nhdsWithin] with a ha
      change y 0 - a * (b 0) ≤ x 0
      exact (sub_le_self _ (mul_nonneg (le_of_lt ha) hb.le)).trans hy.2
    · intro y hy
      have hy' : y 0 < t + 3 * s.o := by
        refine lt_add_of_sub_right_lt (lt_min ?_ ?_)
        · have : y 0 ≤ x 0 := hy.2
          rarith [this, hn, v.o]
        · rarith [hy.1.1.2, v.o]
      have h := he hy.1
      rwa [L.apply_jet, ok.signal_zero v hf ht prev (v.range.slab (hK hy)) hy',
        add_zero, Pi.zero_apply, sub_eq_zero] at h
    · intro z hz'
      have hr : rad z < 0.1304 := lt_of_le_of_lt hz'.1.2 v.radius_zero
      filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hr)] with y hy
      exact hz y hy

/-- Vanishing of the forcing on the core and of both pieces of the
initial state on the base disk implies the reset is zero. The core is
a domain of dependence, even including delayed terms, since the
readings too are within the core. -/
lemma core_zero (out : Out s L) (hf : Regular s.I f)
    (he : EqOn (L.apply f) 0 s.core)
    (hz : ∀ y, rad y < 0.1304 → (state f 0).1 y = 0 ∧ (state f 0).2 y = 0) :
    s.reset f = 0 := by
  have main (y) : (s.reset f).1 y = 0 ∧ (s.reset f).2 y = 0 := by
    rw [← (v.reset hf).per₁.reduce y, ← (v.reset hf).per₂.reduce y]
    let z := reduce y
    change s.χ z • f (tx s.T z) = 0 ∧ s.χ z • grad f (tx s.T z) 0 = 0
    rcases le_or_gt (0.1304 + 2 * s.δ) (rad z) with hr | hr
    · rw [v.supp z ((norm_reduce_le y).trans_eq radii.2.2.2.2.symm) hr, zero_smul, zero_smul]
      exact ⟨rfl, rfl⟩
    · have hx : tx s.T z ∈ s.core :=
        ⟨right_mem_Icc.mpr v.T_pos.le, (hr.trans v.radius_T).le⟩
      obtain ⟨h1, h2⟩ := ok.jet_core v out hf he hz hx
      simp [h1, h2]
  exact Prod.ext (funext fun y => (main y).1) (funext fun y => (main y).2)

end Good
end Cycle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short

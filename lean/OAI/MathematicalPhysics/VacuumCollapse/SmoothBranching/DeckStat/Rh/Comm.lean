module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Commuting constraint operators with smooth cutoffs (Rh)

We express the jet map's and principal constraint operator's commutators with
a cutoff via *fixed* continuous bilinear maps on finite-order jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Constraint Constraint.Change
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "S" => ℝ × V 3
local notation "M" => Mat 3 3

variable {u v : Pair} {a : V 3 → ℝ}

/-- Enough regularity to compute `L`. -/
def Reg (u : Pair) : Prop := Differentiable ℝ (jet u)

theorem Reg.diff (hu : Reg u) : Differentiable ℝ u :=
  Differentiable.fst hu

theorem Reg.of_contDiff (h : ContDiff ℝ 2 (fst u)) (k : ContDiff ℝ 1 (snd u)) :
    Reg u :=
  ((h.differentiable (by decide)).prodMk (k.differentiable (by decide))).prodMk
    (differentiable_pi.2 fun i => (h.pd i (m := 1) (by decide)).differentiable (by decide))

/-- `L` is obtained by differentiating the jet and contracting by these maps. -/
def flux (i : Fin 3) : Jet →L[ℝ] (S) :=
  LinearMap.toContinuousLinearMap {
    toFun J := (∑ j, J.2 j i j, fun r => J.1.2 r i)
    map_add' X Y := Prod.ext (by
      change _ = (∑ j, X.2 j i j) + ∑ j, Y.2 j i j
      rw [← Finset.sum_add_distrib]; rfl) rfl
    map_smul' c X := Prod.ext (by
      change _ = c • ∑ j, X.2 j i j
      rw [Finset.smul_sum]; rfl) rfl
  }

theorem Reg.L_flux (hu : Reg u) (x : V 3) :
    L u x = ∑ i, flux i (pd i (jet u) x) := by
  have h (i j : Fin 3) :
      pd i (pd j (fst u)) x = (pd i (jet u) x).2 j := by
    rw [← pd_snd (hu x)]
    exact pd_apply (hu x).snd j
  have k (i : Fin 3) :
      pd i (snd u) x = (pd i (jet u) x).1.2 := by
    rw [← pd_fst (hu x)]
    exact pd_snd (hu x).fst
  unfold L
  simp only [h, k]
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum, Finset.sum_apply]; rfl

/-! ### Linearity and locality -/

theorem jet_csmul (c : ℝ) (u : Pair) : jet (c • u) = c • jet u :=
  funext fun _ => Prod.ext rfl (funext fun _ => pd_const_smul (f := fst u) c)

theorem jet_zero : jet 0 = 0 := by
  simpa only [zero_smul] using jet_csmul 0 0

theorem jet_neg (u : Pair) : jet (-u) = -jet u := by
  simpa only [neg_one_smul] using jet_csmul (-1) u

open _root_.Filter Topology Function in
theorem jet_congr {x : V 3} (h : u =ᶠ[𝓝 x] v) : jet u x = jet v x := by
  have e : fst u =ᶠ[𝓝 x] fst v := h.fun_comp Prod.fst
  exact Prod.ext h.eq_of_nhds (funext fun _ => e.pd_eq)

open Function in
theorem jet_support (u : Pair) : support (jet u) ⊆ tsupport u := by
  intro x hx
  by_contra hn
  have e := jet_congr (notMem_tsupport_iff_eventuallyEq.mp hn)
  rw [jet_zero] at e
  exact hx e

namespace Reg

theorem zero : Reg 0 := by
  rw [Reg, jet_zero]; exact differentiable_const _

theorem neg (hu : Reg u) : Reg (-u) := by
  rw [Reg, jet_neg]; exact Differentiable.neg hu

theorem jet_add (hu : Reg u) (hv : Reg v) : jet (u + v) = jet u + jet v :=
  funext fun x => Prod.ext rfl (funext fun _ => pd_add (hu.diff x).fst (hv.diff x).fst)

theorem add (hu : Reg u) (hv : Reg v) : Reg (u + v) := by
  rw [Reg, hu.jet_add hv]; exact Differentiable.add hu hv

theorem L_add (hu : Reg u) (hv : Reg v) : L (u + v) = L u + L v := by
  funext x
  rw [Pi.add_apply, (hu.add hv).L_flux, hu.L_flux, hv.L_flux, hu.jet_add hv]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_add (hu x) (hv x)]
  exact map_add (flux i) _ _

theorem sub (hu : Reg u) (hv : Reg v) : Reg (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem jet_sub (hu : Reg u) (hv : Reg v) : jet (u - v) = jet u - jet v := by
  rw [sub_eq_add_neg, hu.jet_add hv.neg, jet_neg, sub_eq_add_neg]

theorem L_sub (hu : Reg u) (hv : Reg v) : L (u - v) = L u - L v := by
  rw [sub_eq_add_neg, hu.L_add hv.neg, L_neg, sub_eq_add_neg]

variable {ι : Type*} {s : Finset ι} {w : ι → Pair}

theorem sum (h : ∀ i ∈ s, Reg (w i)) : Reg (∑ i ∈ s, w i) :=
  Finset.sum_induction w _ (fun _ _ => add) zero h

private theorem map_sum_aux {E : Type*} [AddCommMonoid E] (f : Pair → E)
    (f0 : f 0 = 0) (fa : ∀ {u v}, Reg u → Reg v → f (u + v) = f u + f v)
    (h : ∀ i ∈ s, Reg (w i)) :
    f (∑ i ∈ s, w i) = ∑ i ∈ s, f (w i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using f0
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self ..)
    have hs : ∀ j ∈ s, Reg (w j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fa hi' (sum hs), ih hs]

theorem jet_sum (h : ∀ i ∈ s, Reg (w i)) :
    jet (∑ i ∈ s, w i) = ∑ i ∈ s, jet (w i) :=
  map_sum_aux _ jet_zero jet_add h

theorem L_sum (h : ∀ i ∈ s, Reg (w i)) :
    L (∑ i ∈ s, w i) = ∑ i ∈ s, L (w i) :=
  map_sum_aux _ L_zero L_add h

end Reg

/-! ### Product rule -/

def grad (a : V 3 → ℝ) (x : V 3) : V 3 := fun i => pd i a x

abbrev CutJet := V 3 × (Fin 3 → V 3)

/-- Gradient and Hessian of a cutoff. -/
def cutJet (a : V 3 → ℝ) (x : V 3) : CutJet :=
  (grad a x, fun i => pd i (grad a) x)

private theorem grad_diff (ha : ContDiff ℝ 2 a) : Differentiable ℝ (grad a) :=
  differentiable_pi.2 fun i => (ha.pd i (m := 1) (by decide)).differentiable (by decide)

/-- Commutator for `jet`. -/
def jcomm : V 3 →L[ℝ] M →L[ℝ] Jet :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun (p : V 3) (H : M) => ((0, fun i => p i • H) : Jet))
      (fun _ _ _ => Prod.ext (zero_add _).symm (funext fun _ => add_smul _ _ _))
      (fun c p H => Prod.ext (smul_zero _).symm (funext fun i => smul_assoc c (p i) H))
      (fun _ _ _ => Prod.ext (zero_add _).symm (funext fun _ => smul_add _ _ _))
      (fun _ _ _ => Prod.ext (smul_zero _).symm (funext fun _ => smul_comm _ _ _))))

theorem Reg.jet_mul (hu : Reg u) (ha : ContDiff ℝ 2 a) :
    jet (a • u) = a • jet u + (fun x => jcomm (grad a x) (fst u x)) := by
  funext x
  exact Prod.ext (add_zero (a x • u x)).symm (funext fun i =>
    (pd_smul (i := i) (ha.differentiable (by decide) x) (hu.diff x).fst).trans
      (add_comm ..))

theorem Reg.mul (hu : Reg u) (ha : ContDiff ℝ 2 a) : Reg (a • u) := by
  rw [Reg, hu.jet_mul ha]
  exact ((ha.differentiable (by decide)).smul hu).add
    ((jcomm.differentiable.comp (grad_diff ha)).clm_apply hu.diff.fst)

open ContinuousLinearMap (lsmul proj) in
/-- `[pd_i ∘ jet, a]`. -/
def fluxComm (i : Fin 3) : CutJet →L[ℝ] Jet →L[ℝ] Jet :=
  let da := ContinuousLinearMap.fst ℝ (V 3) (Fin 3 → V 3)
  let dda := ContinuousLinearMap.snd ℝ (V 3) (Fin 3 → V 3)
  let H : Jet →L[ℝ] M := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let dH : Jet →L[ℝ] (Fin 3 → M) := ContinuousLinearMap.snd ℝ _ _
  (lsmul ℝ ℝ).comp ((proj i).comp da) +
    (jcomm.bilinearComp ((proj i).comp dda) H + jcomm.bilinearComp da ((proj i).comp dH))

theorem fluxComm_apply (i : Fin 3) (c : CutJet) (J : Jet) :
    fluxComm i c J =
      c.1 i • J + (jcomm (c.2 i) J.1.1 + jcomm c.1 (J.2 i)) :=
  rfl

theorem Reg.pd_jet_mul (hu : Reg u) (ha : ContDiff ℝ 2 a) (i : Fin 3) (x : V 3) :
    pd i (jet (a • u)) x =
      a x • pd i (jet u) x + fluxComm i (cutJet a x) (jet u x) := by
  have da := ha.differentiable (by decide) x
  have dg := grad_diff ha
  have dh : Differentiable ℝ (fst u) := hu.diff.fst
  have d : Differentiable ℝ (fun y => jcomm (grad a y) (fst u y)) :=
    (jcomm.differentiable.comp dg).clm_apply dh
  rw [hu.jet_mul ha, fluxComm_apply]
  calc
    _ = pd i (a • jet u) x + pd i (fun y => jcomm (grad a y) (fst u y)) x :=
      pd_add (da.smul (hu x)) (d x)
    _ = _ := by
      rw [pd_smul da (hu x), pd_bilinear jcomm (dg x) (dh x)]
      rw [add_comm (pd i a x • _), add_assoc]
      rfl

/-- Commutator for `L`. -/
def lcomm : CutJet →L[ℝ] Jet →L[ℝ] (S) :=
  ∑ i, (ContinuousLinearMap.compL ℝ _ _ _ (flux i)).comp (fluxComm i)

theorem lcomm_apply (c : CutJet) (J : Jet) :
    lcomm c J = ∑ i, flux i (fluxComm i c J) := by
  rw [lcomm, sum_apply, sum_apply]
  rfl

theorem Reg.L_mul (hu : Reg u) (ha : ContDiff ℝ 2 a) :
    L (a • u) = a • L u + (fun x => lcomm (cutJet a x) (jet u x)) := by
  funext x
  change _ = a x • L u x + lcomm _ _
  rw [(hu.mul ha).L_flux, hu.L_flux, Finset.smul_sum, lcomm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu.pd_jet_mul ha, map_add, map_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

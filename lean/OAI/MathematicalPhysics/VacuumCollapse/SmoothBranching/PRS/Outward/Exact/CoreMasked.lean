module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreCompose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactCoreScribe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreIce
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Fiber

/-!
# Moving the gauge principal part

For the PRS joint correction: splitting at the principal symbol, for
the Lipschitz estimates that are given later (`Joint`). We will
need the coefficients of the mask (which gives the choice of gauge
command field) to be quite regular despite moving to match the principal
symbol, so we freeze the *derivative* slot at the background.

Notation:
* roller: coefficient of the mask; contracts a first jet.
* saw: coefficient of the cut operator; contracts a first jet.
* Their operator composition has lower terms (trim) depending on one
  derivative of roller and one of the input; front symbol (nose) equals
  `cutHigh`.

Includes `band_zero`, the specialization at zero lower jet, without
moving the symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open House
open Cyl hiding cut
open Ultra Render Micro EAlg WJ Matrix Set Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "RMat" => Jet1 G →L[ℝ] X
local notation "SMat" => Jet1 X →L[ℝ] G

/-! ## Cutting a mask -/

def valve (y : X × Jet1 G) : RMat := fderiv ℝ (gaugeFiber y.1) y.2

def roller (d : VField) (k g : Fabric) : X → RMat :=
  brew valve (fun x => (d x, g x, (rj1 k x).2))

def visor (d : VField) (k g u : Fabric) : VField :=
  fun x => roller d k g x (rj1 u x)

theorem visor_here (d : VField) (k : Fabric) : visor d k k = lin d k := by
  funext u x
  by_cases hx : x = 0
  · simp [hx, visor, roller, brew, lin]
  · rw [visor, roller, brew, puncture_eq _ hx, lin, puncture_eq _ hx, valve]
    rfl

abbrev Bunch := X × X × G × Jet1 X

def chisel (y : Bunch) : G := cutFiber y.1 y.2.1 y.2.2.1 y.2.2.2

def brace : Jet1 X →L[ℝ] Bunch :=
  (.prod 0 (.prod 0 (.prod 0 (.id ..))))

def shelf : (Bunch →L[ℝ] G) →L[ℝ] SMat :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip brace

def saw (d : VField) (g : Fabric) : X → SMat :=
  fun x => shelf (brew (fderiv ℝ chisel) (fun x => (dir x, d x, g x, 0)) x)

private theorem chisel_diff {y : Bunch} (h : (EAlg.mat y.2.2.1).det ≠ 0) :
    DifferentiableAt ℝ chisel y :=
  (cutFiber_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst
    contDiffAt_snd.snd.snd h).differentiableAt one_ne_zero

private theorem valve_diff {y : X × Jet1 G} (h : (EAlg.mat y.2.1).det ≠ 0) :
    DifferentiableAt ℝ valve y :=
  (fderiv_gaugeFiber_cd contDiffAt_fst contDiffAt_snd h).differentiableAt one_ne_zero

private theorem valve_horizontal {y : X × Jet1 G} (h : (EAlg.mat y.2.1).det ≠ 0) (z) :
    valve y (0, z) = gaugeFiber 0 (y.2.1, z) :=
  fderiv_gaugeFiber _ h _

section

variable {x : X} {g : Fabric}

private theorem slot_aux {A D E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : A → E} {g : D → A} {L : D →L[ℝ] A}
    (hg : HasFDerivAt g L 0) (hf : DifferentiableAt ℝ f (g 0))
    (hl : IsLinearMap ℝ (f ∘ g)) (z : D) :
    fderiv ℝ f (g 0) (L z) = f (g z) :=
  let M := LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ hl)
  DFunLike.congr_fun ((hf.hasFDerivAt.comp 0 hg).unique M.hasFDerivAt) z

private theorem cage (ξ d : X) (a : G) (ha : (EAlg.mat a).det ≠ 0) (z : Jet1 X) :
    fderiv ℝ chisel (ξ, d, a, 0) (brace z) = cutFiber ξ d a z :=
  have h : HasFDerivAt (fun r => (ξ, d, a, r)) brace 0 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id ..)))
  slot_aux h (chisel_diff ha) (cutFiber_linear ..) z

theorem saw_eq (d : VField) (hx : x ≠ 0) (hg : (EAlg.mat (g x)).det ≠ 0) (z : Jet1 X) :
    saw d g x z = cutFiber (dir x) (d x) (g x) z := by
  rw [saw, brew, puncture_eq _ hx]
  exact cage _ _ _ hg z

theorem cut_eq (d : VField) (hg : Good g) :
    cut d g = fun u x => saw d g x (rj1 u x) := by
  funext u x
  by_cases hx : x = 0
  · simp [hx, cut, saw, brew]
  · rw [cut, puncture_eq _ hx, saw_eq d hx (det_ne_of_good hg hx)]

end

/-! ## Pointwise split at second derivatives -/

local notation "J" => Jet1 G
local notation "JJ" => Jet1 (Jet1 G)

def tailSlot : Jet2 G →L[ℝ] JJ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => (0, fun i => (0, w.2 i))
    map_add' := by intros; simp; apply funext; intro; simp
    map_smul' := by intros; simp; apply funext; intro; simp
  }

def stock : J →L[ℝ] JJ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => (w, fun i => (w.2 i, 0))
    map_add' := by intros; simp; apply funext; intro; simp
    map_smul' := by intros; simp; apply funext; intro; simp
  }

def curl : X →L[ℝ] J →L[ℝ] JJ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun ξ w => (0, fun i => (0, ξ i • w.2)))
      (by intros; simp; apply funext; intro; simp [add_smul])
      (by intros; simp; apply funext; intro; simp [mul_smul])
      (by intros; simp; apply funext; intro; simp)
      (by intros; simp; apply funext; intro; simp; rw [smul_comm])))

def spool : Jet1 (RMat) →L[ℝ] JJ →L[ℝ] Jet1 X :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun t w => (t.1 w.1, fun i => t.2 i w.1 + t.1 (w.2 i)))
      (by intros; simp; apply funext; intro; simp; rw [add_add_add_comm])
      (by intros; simp; apply funext; intro; simp)
      (by intros; simp; apply funext; intro; simp; rw [add_add_add_comm])
      (by intros; simp; apply funext; intro; simp)))

def ridge (u : Fabric) : X → JJ := fun x =>
  stock (rj1 u x) + curl (dir x) (rj1 u x)

theorem spool_eq (t : Jet1 (RMat)) (w : JJ) :
    spool t w = (t.1 w.1, fun i => t.2 i w.1 + t.1 (w.2 i)) := rfl

theorem tail_eq (w : Jet2 G) : tailSlot w = (0, fun i => (0, w.2 i)) := rfl

private theorem ridge_eq (u : Fabric) (x : X) :
    ridge u x = (rj1 u x, fun i => ((rj1 u x).2 i, dir x i • (rj1 u x).2)) := by
  let w := rj1 u x
  change (w, fun i => (w.2 i, 0)) + (0, fun i => (0, dir x i • w.2)) =
    (w, fun i => (w.2 i, dir x i • w.2))
  simp
  apply funext
  intro; simp

section
open SmoothBranching.Extensions

variable {x : X} {u : Fabric}

theorem two_jets (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    rj1 (rj1 u) x = ridge u x + tailSlot (rj2 u x) := by
  rw [rj1_eq, ridge_eq, tail_eq]
  refine Prod.ext (add_zero _).symm (funext fun i => ?_)
  have hj : ContDiffAt ℝ 1 (rj1 u) x := rj1_cd hx hu le_rfl
  have hp (L : J →L[ℝ] G) : L (rpd i (rj1 u) x) = rpd i (fun y => L (rj1 u y)) x := by
    rw [rpd, rpd, pd_clm_comp _ (hj.differentiableAt one_ne_zero), map_smul]
  refine Prod.ext ((hp (.fst ..)).trans (add_zero _).symm) (funext fun j => ?_)
  refine (hp (.comp (.proj j) (.snd ..))).trans ?_
  change rad x • pd i ((rad : X → ℝ) • pd j u) x =
    dir x i • rad x • pd j u x + rad x ^ 2 • pd i (pd j u) x
  have hr : ContDiffAt ℝ 1 rad x := contDiffAt_rad hx
  have h : ContDiffAt ℝ 1 (pd j u) x := hu.pd _ le_rfl
  rw [pd_smul (hr.differentiableAt one_ne_zero) (h.differentiableAt one_ne_zero),
    pd_rad _ hx, smul_add, smul_comm (dir x i), sq, mul_smul]

variable {d : VField} {k g : Fabric}

def press (d : VField) (k g : Fabric) (w : X → JJ) : Fabric :=
  fun y => saw d g y (spool (rj1 (roller d k g) y) (w y))

def trim (d : VField) (k g u : Fabric) : Fabric := press d k g (ridge u)

def nose (g u : Fabric) : Fabric :=
  puncture fun y => cutHigh (g y) (rj2 u y).2

theorem bandPrin_eq (g u : Fabric) : bandPrin g u = gravPrin g u + nose g u := rfl

private theorem press_zero (d : VField) (k g : Fabric) (w : X → JJ) :
    press d k g w 0 = 0 := by simp [press, saw, brew]

theorem nose_eq (d : VField) (k : Fabric) (hg : x ≠ 0 → (EAlg.mat (g x)).det ≠ 0) (u : Fabric) :
    press d k g (fun y => tailSlot (rj2 u y)) x = nose g u x := by
  by_cases hx : x = 0
  · rw [hx, press_zero, nose, puncture_at_zero]
  rw [press, saw_eq d hx (hg hx), spool_eq, tail_eq, nose, puncture_eq _ hx]
  simp only [map_zero, zero_add, rj1_fst, roller, brew, puncture_eq _ hx,
    valve_horizontal (show (EAlg.mat (d x, g x, (rj1 k x).2).2.1).det ≠ 0 from hg hx)]
  exact cutFiber_top ..

private theorem split (hx : x ≠ 0) (hg : (EAlg.mat (g x)).det ≠ 0)
    (hr : DifferentiableAt ℝ (roller d k g) x) (hu : ContDiffAt ℝ 2 u x) :
    cut d g (visor d k g u) x = trim d k g u x + nose g u x := by
  have hj : rj1 (visor d k g u) x =
      spool (rj1 (roller d k g) x) (rj1 (rj1 u) x) := by
    rw [spool_eq]
    have hj : ContDiffAt ℝ 1 (rj1 u) x := rj1_cd hx hu le_rfl
    exact Prod.ext rfl (funext fun i => rpd_clm_apply i hr (hj.differentiableAt one_ne_zero))
  rw [cut, puncture_eq _ hx, ← saw_eq d hx hg, hj, two_jets hx hu, map_add, map_add,
    ← nose_eq d k (fun _ => hg)]
  rfl

theorem split_cut (hg : Good g) (hr : IsCd 1 (roller d k g)) (hu : IsCd 2 u) :
    cut d g (visor d k g u) = trim d k g u + nose g u := by
  funext x
  by_cases hx : x = 0
  · simp [hx, cut, trim, press_zero, nose]
  · exact split hx (det_ne_of_good hg hx) ((hr.2 hx).differentiableAt one_ne_zero) (hu.2 hx)

/-- Unmixed principal expression at a point of vanishing first jet. -/
theorem band_zero {h : Fabric}
    (hx : x ≠ 0) (hne : (EAlg.mat (g x)).det ≠ 0)
    (hd : ContDiffAt ℝ 1 d x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (hz : rj1 h x = 0) :
    band d g h x = bandPrin g h x := by
  have hr : DifferentiableAt ℝ (roller d g g) x := by
    have hj := hd.prodMk (rj1_cd hx hg le_rfl)
    refine ((valve_diff (y := (d x, rj1 g x)) hne).comp x
      (hj.differentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [roller, brew, puncture_eq _ hy]
    rfl
  have ht : trim d g g h x = 0 := by
    rw [trim, press, ridge, hz, map_zero, map_zero, add_zero, map_zero, map_zero]
  rw [House.band, Pi.add_apply, ← visor_here, split hx hne hr hh, ht, zero_add,
    bandPrin_eq, Pi.add_apply]
  refine congrArg (· + _) ?_
  have hj : rj2 h x = (0, (rj2 h x).2) := Prod.ext hz rfl
  rw [gravLin, puncture_eq _ hx, gravPrin, puncture_eq _ hx, hj]
  exact fderiv_ein_hess 0 (rj2 g x) hne (rj2 h x).2

end

theorem bandPrin_sub {g u v : Fabric} (hg : Good g)
    (hu : IsCd 2 u) (hv : IsCd 2 v) :
    bandPrin g (u-v) = bandPrin g u - bandPrin g v := by
  rw [bandPrin_eq, bandPrin_eq, bandPrin_eq, add_sub_add_comm,
    (gravPrin_linear g).sub hu hv]
  congr 1
  funext x
  have h := nose_eq 0 g (det_ne_of_good hg (x := x))
  simp only [Pi.sub_apply, ← h, press, rj2_linear.sub hu hv, map_sub]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

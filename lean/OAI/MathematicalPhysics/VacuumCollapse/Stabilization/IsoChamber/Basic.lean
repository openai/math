module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Elementary properties of chambers and the connection equation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Coord _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "M" => V 4
local notation "Jet" => M →L[ℝ] M
local notation "Met" => M → Mat 4 4

structure Geometry (m : ℕ) (P r : ℝ) (g : V 4 → Mat 4 4) : Prop where
  metric (x) : Coord.IsMetricAt m g x
  echo (x) : g (x + tx P 0) = Real.exp (2 * P) • g x
  spacelike : ∀ x ∈ rim r, ∀ v : V 4, sp x ⬝ᵥ sp v = 0 → v ≠ 0 → 0 < bil (g x) v v

structure Extends (k : ℕ) (T r : ℝ) (f : V 4 → V 4) : Prop where
  regular : ∀ x ∈ cylinder r, ContDiffAt ℝ k f x
  detects : ∀ x ∈ cylinder r, ∀ᶠ y in 𝓝 x, f y ∈ cylinder r → y ∈ cylinder r
  commutes : ∀ x ∈ cylinder r, f (x + tx T 0) = f x + tx T 0

@[expose] def inside (r : ℝ) : Set (V 4) := {x | rad (sp x) < r}

section

variable {g h : Met} {f : M → M} {s : Set M} {x : M}

private def coeff (g : Met) (x v : M) : Jet :=
  (IsLinearMap.mk' (christApply g x v) christApply_linear2).toContinuousLinearMap

/-- Connection equation: `D J v = accel g h x (f x) J v`, with `J = D f`. -/
def accel (g h : Met) (x y : M) (J : Jet) (v : M) : Jet :=
  J.comp (coeff g x v) - (coeff h y (J v)).comp J

private lemma accel_apply (g h : Met) (x y : M) (J : Jet) (v w : M) :
    accel g h x y J v w = J (christApply g x v w) - christApply h y (J v) (J w) := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem accel_cd {k m : ℕ∞ω} {a b v : E → M} {J : E → Jet}
    (hg : ∀ x, IsMetricAt m g x) (hh : ∀ x, IsMetricAt m h x) (le : k + 1 ≤ m)
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b)
    (hJ : ContDiff ℝ k J) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun p => accel g h (a p) (b p) (J p) (v p)) := by
  refine contDiff_clm_apply_iff.mpr fun w => contDiff_iff_contDiffAt.mpr fun p => ?_
  simp only [accel_apply]
  exact (hJ.contDiffAt.clm_apply ((hg _).christApply_contDiffAt le ha.contDiffAt
    hv.contDiffAt contDiffAt_const)).sub ((hh _).christApply_contDiffAt le hb.contDiffAt
    (hJ.clm_apply hv).contDiffAt (hJ.clm_apply contDiff_const).contDiffAt)

lemma D_eq {a b : M → E} (eq : EqOn a b s) (hx : x ∈ s) (un : UniqueDiffOn ℝ s)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    fderiv ℝ a x = fderiv ℝ b x :=
  (un x hx).eq ha.hasFDerivAt.hasFDerivWithinAt
    (hb.hasFDerivAt.hasFDerivWithinAt.congr eq (eq hx))

lemma jac_ne (eq : pullback f h x = g x) (nd : (g x).det ≠ 0) : (jacmat f x).det ≠ 0 := by
  intro e
  apply nd
  rw [← eq, pullback, det_pull, e, sq, zero_mul, zero_mul]

variable [CurvatureAPI]

theorem connection (eq : EqOn (pullback f h) g s) (hx : x ∈ s) (un : UniqueDiffOn ℝ s)
    (hg : IsMetricAt 1 g x) (hh : IsMetricAt 1 h (f x)) (hf : ContDiffAt ℝ 2 f x) (v : M) :
    fderiv ℝ (fderiv ℝ f) x v = accel g h x (f x) (fderiv ℝ f x) v := by
  have ne := jac_ne (eq hx) hg.det_ne
  have de := D_eq eq hx un
    ((hh.pullback hf ne).contDiffAt.differentiableAt one_ne_zero)
    (hg.contDiffAt.differentiableAt one_ne_zero)
  have ch : christApply (pullback f h) x = christApply g x := by
    unfold christApply christ pd
    rw [de, eq hx]
  refine ContinuousLinearMap.ext fun w => ?_
  have e := hh.christApply_pullback hf ne v w
  rw [ch, jacmat_mulVec, jacmat_mulVec, jacmat_mulVec, fderiv_jacmat_mulVec] at e
  rw [accel_apply, e, add_sub_cancel_left]

/-- Bootstrap regularity for a map preserving the metric on an open space. -/
theorem boot {m : ℕ} (hm : 2 ≤ m)
    (hg : ∀ x, IsMetricAt m g x) (hh : ∀ x, IsMetricAt m h x)
    (hf : ContDiff ℝ 2 f) (eq : pullback f h = g) : ContDiff ℝ (m+1 : ℕ) f := by
  have le : (1 : ℕ∞ω) ≤ m := by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) hm
  have e (x v) := connection (fun {_} _ => congrFun eq _) (mem_univ x) uniqueDiffOn_univ
    ((hg x).of_le le) ((hh _).of_le le) hf.contDiffAt v
  suffices ∀ k : ℕ, k ≤ m → ContDiff ℝ k (fderiv ℝ f) by
    rw [Nat.cast_add, Nat.cast_one]
    exact contDiff_succ_iff_fderiv.mpr ⟨hf.differentiable (by decide), by simp, this m le_rfl⟩
  intro k
  induction k with
  | zero => exact fun _ => hf.fderiv_right (by decide)
  | succ k ih =>
    intro hk
    have cd := ih (Nat.le_of_succ_le hk)
    have cf : ContDiff ℝ (k + 1) f :=
      contDiff_succ_iff_fderiv.mpr ⟨hf.differentiable (by decide), by simp, cd⟩
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_fderiv.mpr
      ⟨(hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero, by simp, ?_⟩
    refine contDiff_clm_apply_iff.mpr fun v => ?_
    simp only [e]
    exact accel_cd hg hh (by exact_mod_cast hk) contDiff_id (cf.of_le le_self_add) cd
      contDiff_const

end

variable {r : ℝ} {g h k : Met} {f f' l : M → M} {x : M}

lemma inside_sub : inside r ⊆ cylinder r := fun x hx => (show rad (sp x) < r from hx).le

lemma rim_sub : rim r ⊆ cylinder r := fun _ hx => le_of_eq hx

lemma isOpen_inside : IsOpen (inside r) :=
  isOpen_lt (continuous_rad.comp continuous_id.sp) continuous_const

private lemma radius_convex : ConvexOn ℝ univ (fun x : M => rad (sp x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  dsimp only
  rw [sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans_eq ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  rfl

lemma convex_cylinder : Convex ℝ (cylinder r) := by
  simpa only [mem_univ, true_and] using! radius_convex.convex_le r

lemma convex_inside : Convex ℝ (inside r) := by
  simpa only [mem_univ, true_and] using! radius_convex.convex_lt r

lemma zero_inside (hr : 0 < r) : 0 ∈ inside r := by
  show rad (sp (0 : M)) < r
  rwa [sp_zero, rad_zero]

lemma uniqueDiff (hr : 0 < r) : UniqueDiffOn ℝ (cylinder r) :=
  uniqueDiffOn_convex convex_cylinder ⟨0, interior_maximal inside_sub isOpen_inside (zero_inside hr)⟩

lemma dense_inside (hr : 0 < r) : cylinder r ⊆ closure (inside r) := by
  intro x hx
  have hm : MapsTo (fun t : ℝ => t • x) (Ioo 0 1) (inside r) := by
    intro t ht
    show rad (sp (t • x)) < r
    rw [sp_smul, rad_smul, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hx ht.1.le).trans_lt
      ((mul_lt_mul_of_pos_right ht.2 hr).trans_eq (one_mul r))
  have h := hm.closure (continuous_id.smul continuous_const)
  rw [closure_Ioo zero_ne_one] at h
  simpa using h (right_mem_Icc.mpr zero_le_one)

lemma pulls_iff :
    pullback f h x = g x ↔
      ∀ v w, bil (h (f x)) (fderiv ℝ f x v) (fderiv ℝ f x w) = bil (g x) v w := by
  simp only [pullback, ← jacmat_mulVec, ← bil_pull]
  exact ⟨fun e _ _ => by rw [e], bil_ext⟩

namespace Preserves

lemma diff (hf : Preserves r g h f) (hx : x ∈ cylinder r) : DifferentiableAt ℝ f x :=
  (hf.regular _ hx).differentiableAt (by decide)

lemma invariant (hf : Preserves r g h f) (hx : x ∈ cylinder r) (v w : M) :
    bil (h (f x)) (fderiv ℝ f x v) (fderiv ℝ f x w) = bil (g x) v w :=
  pulls_iff.mp (hf.pulls hx) v w

lemma identity : Preserves r g g id :=
  ⟨mapsTo_id _, mapsTo_id _, fun _ _ => contDiffAt_id,
    fun x _ => pulls_iff.mpr fun _ _ => by rw [fderiv_id]; rfl⟩

lemma comp (hl : Preserves r h k l) (hf : Preserves r g h f) :
    Preserves r g k (l ∘ f) where
  maps := hl.maps.comp hf.maps
  edge := hl.edge.comp hf.edge
  regular _ hx := (hl.regular _ (hf.maps hx)).comp _ (hf.regular _ hx)
  pulls x hx := pulls_iff.mpr fun v w => by
    rw [fderiv_comp x (hl.diff (hf.maps hx)) (hf.diff hx)]
    exact (hl.invariant (hf.maps hx) _ _).trans (hf.invariant hx v w)

lemma congr (hf : Preserves r g h f) (hr : 0 < r) (eq : EqOn f' f (cylinder r))
    (reg : ∀ x ∈ cylinder r, ContDiffAt ℝ 2 f' x) : Preserves r g h f' where
  maps x hx := (eq hx).symm ▸ hf.maps hx
  edge x hx := (eq (rim_sub hx)).symm ▸ hf.edge hx
  regular := reg
  pulls x hx := pulls_iff.mpr fun v w => by
    rw [eq hx, D_eq eq hx (uniqueDiff hr) ((reg x hx).differentiableAt (by decide)) (hf.diff hx)]
    exact hf.invariant hx v w

end Preserves

namespace Pair

lemma symm (p : Pair r g h f l) : Pair r h g l f :=
  ⟨p.bwd, p.fwd, p.roundtrip.symm⟩

lemma left (p : Pair r g h f l) (hx : x ∈ cylinder r) : l (f x) = x :=
  p.roundtrip.2 hx

lemma D_left (p : Pair r g h f l) (hr : 0 < r) (hx : x ∈ cylinder r) :
    (fderiv ℝ l (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ M := by
  rw [← fderiv_comp x (p.bwd.diff (p.fwd.maps hx)) (p.fwd.diff hx)]
  rw [D_eq (show EqOn (l ∘ f) id (cylinder r) from fun _ => p.left)
    hx (uniqueDiff hr) ((p.bwd.comp p.fwd).diff hx) differentiableAt_id, fderiv_id]

lemma detects (p : Pair r g h f l) (hr : 0 < r) (hx : x ∈ cylinder r) :
    ∀ᶠ y in 𝓝 x, f y ∈ cylinder r → y ∈ cylinder r := by
  have hd : HasFDerivAt (l ∘ f)
      (ContinuousLinearEquiv.refl ℝ M : M →L[ℝ] M) x := by
    change HasFDerivAt _ (ContinuousLinearMap.id ℝ M) x
    rw [← p.D_left hr hx]
    exact (p.bwd.diff (p.fwd.maps hx)).hasFDerivAt.comp x (p.fwd.diff hx).hasFDerivAt
  have reg := (p.bwd.comp p.fwd).regular x hx
  let e := reg.toOpenPartialHomeomorph (l ∘ f) hd (by decide)
  have mem : e.source ∈ 𝓝 x :=
    e.open_source.mem_nhds (reg.mem_toOpenPartialHomeomorph_source hd (by decide))
  have lim : Tendsto (l ∘ f) (𝓝 x) (𝓝 x) := by
    simpa only [Function.comp_apply, p.left hx] using reg.continuousAt.tendsto
  filter_upwards [mem, lim mem] with y hy hly hey
  have in_c := p.bwd.maps hey
  have fixed : l (f y) = y := e.injOn hly hy (p.left in_c)
  exact fixed ▸ in_c

end Pair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber

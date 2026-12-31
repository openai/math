module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Kirchhoff formula in normal coordinates

Used in the local endpoint estimate (see `Second.Drift.Normal`). On the
cone `x = r(1,n)` we prove the identity

    r div V = ∂ᵣ charge + angular divergence,
    charge = u(x) + r (n · (spatial V)(x) - ∂₀u(x)).

Here div is ordinary coordinate divergence (no density) and V need
only satisfy the Gauss relation `η(x,V(x)) = Du(x)x` near the cone.
We check the identity in `budget` at nonzero r: use Gauss itself
and its time derivative `gaussD`, and compute the divergence in n of
the tangential part of spatial V (`angular_eq`, `sky_d`).

Angular integration by parts and FTC now give `Kirchhoff.formula`, where
we assume vanishing data at r = R.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kirchhoff

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Filter Topology MeasureTheory

open Extensions

variable {V : X 4 → X 4} {u : X 4 → ℝ} {x : X 4} {r : ℝ} {n : X 3}

-- begin internal

private def eta : X 4 →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((-(ContinuousLinearMap.proj 0)).prod (X.tailL 3))

private lemma eta_apply (x : X 4) : eta x = X.cons (-x 0) x.tail := rfl

private def gauss (V : X 4 → X 4) (u : X 4 → ℝ) (x : X 4) : Prop :=
  (fun y => eta y ⬝ᵥ V y) =ᶠ[𝓝 x] (fun y => fderiv ℝ u y y)

private lemma gaussD (hV : CAt 1 V x) (hu : CAt 2 u x) (hg : gauss V u x) :
    eta x ⬝ᵥ pd 0 V x - V x 0 = fderiv ℝ (pd 0 u) x x + pd 0 u x := by
  have a : eta (axis _ 0) = -axis _ 0 := by
    rw [eta_apply, X.axis_zero, X.tail_cons, X.cons_zero, ← X.cons_neg, neg_zero]
  have e := DFunLike.congr_fun (EventuallyEq.fderiv_eq hg (𝕜 := ℝ)) (axis _ 0)
  rw [fderiv_dot eta.differentiableAt hV.diff1, eta.fderiv, a,
    neg_dotProduct, axis_dot,
    fderiv_eval (f := fun x => x) (hu.fderiv_c le_rfl).diff1 differentiableAt_id,
    fderiv_fun_id, hu.isSymmSndFDerivAt (by simp) (axis _ 0),
    ← fderiv_eval_const (hu.fderiv_c le_rfl).diff1] at e
  exact e

private def angular (w : X 3 → X 3) (n : X 3) : ℝ :=
  ∑ i, ∑ j, rot j i (fun a => a j * w a i) n

private lemma angular_eq (hn : n ∈ shell 3) {w : X 3 → X 3} (h : DifferentiableAt ℝ w n) :
    angular w n = -2 * (n ⬝ᵥ w n) + (∑ i, pd i w n i) - n ⬝ᵥ fderiv ℝ w n n := by
  have one (i : Fin 3) :
      (∑ j, rot j i (fun a => a j * w a i) n) =
        -2 * (n i * w n i) + (pd i w n i - n i * fderiv ℝ w n n i) := by
    have di : DifferentiableAt ℝ (fun a => w a i) n := by fun_prop
    have da (j) : DifferentiableAt ℝ (fun a => a j) n := by fun_prop
    simp only [rot_mul _ _ (da _) di, rot_coord, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    have s : (∑ j, rotVec j i n j) = -2 * n i := by
      have hv (j) : rotVec j i n j = (if j = i then n j else 0) - n i := by simp [rotVec]
      simp only [hv, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have t := sum_rot i (fun a => w a i) n n
    rw [dot_of_mem_shell hn, one_smul, pd_apply _ h, fderiv_apply h] at t
    rw [s, mul_assoc]
    exact congrArg (_ + ·) t
  simp only [angular, one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, add_sub_assoc]
  rfl

private lemma angular_int {w : X 3 → X 3} (h : COn 1 w (shell 3)) :
    HasIntegral (area 3) (angular w) 0 := by
  have e (i j : Fin 3) : COn 1 (fun a => a j * w a i) (shell 3) := by
    intro a ha
    have := h a ha
    unfold CAt at *
    fun_prop
  have s (i j) : HasIntegral (area 3) (rot j i (fun a => a j * w a i)) 0 :=
    ⟨integrable_area (((e i j).rot j i (l := 0) le_rfl).continuousOn),
     integral_rot j i (e i j)⟩
  unfold angular
  simpa only [Finset.sum_const_zero] using
    HasIntegral.sum (s := Finset.univ) fun i _ =>
      HasIntegral.sum (s := Finset.univ) fun j _ => s i j

private abbrev ray (r : ℝ) (n : X 3) : X 4 :=
  r • X.cons 1 n

private abbrev sky (V : X 4 → X 4) (r : ℝ) (n : X 3) : X 3 :=
  (V (ray r n)).tail

private lemma sky_c (hV : CAt 1 V (ray r n)) : CAt 1 (sky V r) n := by
  unfold CAt ray at hV
  unfold CAt sky ray
  fun_prop

private lemma sky_d (hV : CAt 1 V (ray r n)) (v : X 3) :
    fderiv ℝ (sky V r) n v = r • (fderiv ℝ V (ray r n) (X.cons 0 v)).tail := by
  have hd : HasDerivAt (fun t : ℝ => ray r (n + t • v)) (r • X.cons 0 v) 0 :=
    ((hasDerivAt_const ..).xcons (hasDerivAt_affine ..)).const_smul r
  rw [← X.tail_smul, ← map_smul]
  exact ((sky_c hV).diff1.along_line v).unique
    (hV.diff1.along_path hd (by simp)).xtail

private def charge (V : X 4 → X 4) (u : X 4 → ℝ) (r : ℝ) (n : X 3) : ℝ :=
  u (ray r n) + r * (n ⬝ᵥ sky V r n - pd 0 u (ray r n))

private lemma charge_c (hV : CAt 1 V (ray r n)) (hu : CAt 2 u (ray r n)) :
    CAt 1 (fun p => charge V u p.1 p.2) (r, n) := by
  have hu' : CAt 1 u (ray r n) := hu.lower (by decide)
  have hd : CAt 1 (pd 0 u) (ray r n) := hu.pd _ le_rfl
  unfold CAt charge sky ray at *
  fun_prop

private lemma charge_d (hV : CAt 1 V (ray r n)) (hu : CAt 2 u (ray r n)) :
    deriv (fun t => charge V u t n) r =
      let x := ray r n
      let e := X.cons 1 n
      fderiv ℝ u x e + (n ⬝ᵥ (V x).tail - pd 0 u x +
        r * (n ⬝ᵥ (fderiv ℝ V x e).tail - fderiv ℝ (pd 0 u) x e)) := by
  have rr : HasDerivAt (fun t => ray t n) (X.cons 1 n) r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const (X.cons 1 n)
  have dot := (hasDerivAt_const r n).dotProd (hV.diff1.along_path rr rfl).xtail
  rw [zero_dotProduct, zero_add] at dot
  have d := (((hu.diff (by decide)).along_path rr rfl).add ((hasDerivAt_id' r).mul
    (dot.sub ((hu.pd 0 le_rfl).diff1.along_path rr rfl)))).deriv
  rw [one_mul] at d
  exact d

private lemma budget (hr : r ≠ 0) (hn : n ∈ shell 3) (hV : CAt 1 V (ray r n))
    (hu : CAt 2 u (ray r n)) (hg : gauss V u (ray r n)) :
    r * ∑ i, pd i V (ray r n) i =
      deriv (fun t => charge V u t n) r + angular (sky V r) n := by
  let x := ray r n
  let e := X.cons 1 n
  have ew (w : X 4) : eta x ⬝ᵥ w = r * (-w 0 + n ⬝ᵥ w.tail) := by
    rw [show x = r • e from rfl, map_smul, smul_dotProduct, smul_eq_mul]
    rw [eta_apply, X.dot_tail]
    simp [e]
  have g : fderiv ℝ u x e = -(V x 0) + n ⬝ᵥ (V x).tail := by
    apply mul_left_cancel₀ hr
    rw [← smul_eq_mul, ← map_smul, ← ew]
    exact (EventuallyEq.eq_of_nhds hg).symm
  have gd := gaussD hV hu hg
  have d : fderiv ℝ (pd 0 u) x x = r * fderiv ℝ (pd 0 u) x e := map_smul _ r e
  rw [ew, d] at gd
  have t (i : Fin 3) : pd i (sky V r) n i = r * pd i.succ V x i.succ := by
    rw [pd, sky_d hV, ← X.axis_succ]
    rfl
  have v : fderiv ℝ V x (X.cons 0 n) = fderiv ℝ V x e - pd 0 V x := by
    unfold pd e
    rw [← map_sub, X.axis_zero, ← X.cons_sub, sub_self, sub_zero]
  rw [charge_d hV hu, angular_eq hn (sky_c hV).diff1, Fin.sum_univ_succ,
    sky_d hV, v, dotProduct_smul, smul_eq_mul, X.tail_sub, dotProduct_sub]
  simp only [t, ← Finset.mul_sum]
  unfold sky
  linear_combination -gd - g

-- end internal

/-- Kirchhoff identity with Gauss hypothesis instead of explicit metric.
For example, take `V` to be the metric gradient in normal coordinates.
Signature is −+++. -/
public theorem formula {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ r ∈ Set.Icc 0 R, ∀ n ∈ shell 3,
      let x := r • X.cons 1 n
      CAt 1 V x ∧ CAt 2 u x ∧ ∀ᶠ y in 𝓝 x,
        X.cons (-y 0) y.tail ⬝ᵥ V y = fderiv ℝ u y y)
    (hout : ∀ n ∈ shell 3, let x := R • X.cons 1 n; u x = 0 ∧ pd 0 u x = 0 ∧ V x = 0) :
    4 * Real.pi * u 0 =
      -(∫ r in Set.Ioc 0 R, ∫ n, r * (∑ i, pd i V (r • X.cons 1 n) i) ∂(area 3)) := /-impl-/ by
  let β r := ∫ n, charge V u r n ∂(area 3)
  have jet (r) (hr : r ∈ Set.Icc 0 R) : IntJet 1 (area 3) (charge V u) r :=
    intJet_area fun n hn => charge_c (h r hr n hn).1 (h r hr n hn).2.1
  have hb0 : β 0 = 4 * Real.pi * u 0 := by
    simp [β, charge, ray, integral_const, area_three_real]
  have hbR : β R = 0 := by
    refine (integral_congr_ae ((ae_area 3).mono ?_)).trans (integral_zero _ ℝ)
    intro n hn
    obtain ⟨a, b, c⟩ := hout n hn
    simp [charge, sky, ray, a, b, c]
  have reg (r) (hr : r ∈ Set.uIcc 0 R) : CAt 1 β r :=
    (jet r (by rwa [Set.uIcc_of_le hR] at hr)).reg
  have ft := intervalIntegral.integral_deriv_eq_sub' β rfl (fun r hr => (reg r hr).diff1)
    (show ContinuousOn (deriv β) (Set.uIcc 0 R) from fun r hr =>
      ((reg r hr).pd () (l := 0) le_rfl).continuousAt.continuousWithinAt)
  rw [intervalIntegral.integral_of_le hR, hbR, hb0, zero_sub] at ft
  apply neg_injective
  rw [neg_neg, ← ft]
  symm
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have hr' : r ∈ Set.Icc 0 R := ⟨hr.1.le, hr.2⟩
  have s := ((jet r hr').has_fderiv_apply le_rfl 1).add
    (angular_int (w := sky V r) (fun n hn => sky_c (h r hr' n hn).1))
  rw [add_zero] at s
  refine (integral_congr_ae ((ae_area 3).mono fun n hn => ?_)).trans s.eq
  obtain ⟨a, b, c⟩ := h r hr' n hn
  refine budget hr.1.ne' hn a b ?_
  simp only [gauss, eta_apply]
  exact c

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kirchhoff

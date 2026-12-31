module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector.SecondDetector
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHessian
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMixed

/-!
# Antenna controls

Stereographic coordinates oriented for a detector, for [V] I4.
The mixed derivative of the weighted chart then reads *exactly*
the detector, up to a smooth nonzero factor; so the signed-target
argument needn't track lower-order terms. We give also the double
testing identity, used for the kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector

set_option autoImplicit false

open Filter Topology
open scoped Accelerate FastAdditive

open StereoHess ContinuousLinearMap

variable (a : Detector)

def orient : X 3 →L[ℝ] X 3 :=
  (proj 0).smulRight a.d + (proj 1).smulRight a.b + (proj 2).smulRight a.c

lemma orient_apply (x : X 3) :
    a.orient x = x 0 • a.d + x 1 • a.b + x 2 • a.c := rfl

/-- Sky direction with two free stereo parameters. -/
def peek (u : X 2) : X 3 := a.orient (unstereo false u)

/-- Detector traveling along that family. -/
def peeks (u : X 2) : Detector :=
  (a.peek u,
    weight u • a.orient (fderiv ℝ (unstereo false) u (axis (X 2) 0)),
    weight u • a.orient (fderiv ℝ (unstereo false) u (axis (X 2) 1)))

lemma peeks_zero : a.peeks 0 = a := by
  have h₁ : ∀ (c : ℝ) (v : X 2), X.cons c v 1 = v 0 :=
    fun c v => X.cons_succ c v 0
  have h₂ : ∀ (c : ℝ) (v : X 2), X.cons c v 2 = v 1 :=
    fun c v => X.cons_succ c v 1
  norm_num [peeks, peek, weight, fderiv_unstereo, unstereo, stereoFac,
    poleSign, orient_apply, h₁, h₂, axis_pi, smul_smul]

lemma peek_zero : a.peek 0 = a.d := congrArg Detector.d a.peeks_zero

@[fun_prop] lemma peek_reg {n : WithTop ℕ∞} : ContDiff ℝ n a.peek :=
  a.orient.contDiff.comp (contDiff_unstereo _)

lemma peeks_cont : Continuous a.peeks := by
  have := weight_smooth (k := 1) (d := 2) |>.continuous
  unfold peeks
  fun_prop

namespace Good

variable {a} (ha : a.Good)
include ha

lemma dot_orient (x y : X 3) : a.orient x ⬝ᵥ a.orient y = x ⬝ᵥ y := by
  simp only [orient_apply, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ha.db, ha.dc, ha.bc,
    (dotProduct_comm a.b a.d).trans ha.db, (dotProduct_comm a.c a.d).trans ha.dc,
    (dotProduct_comm a.c a.b).trans ha.bc,
    mem_shell_iff_dot.mp ha.d, mem_shell_iff_dot.mp ha.b, mem_shell_iff_dot.mp ha.c]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

lemma peek_mem (u : X 2) : a.peek u ∈ shell 3 := by
  rw [mem_shell_iff_dot, peek, ha.dot_orient, ← mem_shell_iff_dot]
  exact (unstereo_mem ..).1

lemma peeks_good (u : X 2) : (a.peeks u).Good := by
  refine ⟨ha.peek_mem _, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [peeks, peek, Detector.d, Detector.b, Detector.c,
      mem_shell_iff_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha.dot_orient,
      fderiv_unstereo_tan, dot_fderiv_unstereo]
    simp [axis_pi] <;> linear_combination (weight u * stereoFac u + 1) * weight_mul u

lemma orient_inj : Function.Injective a.orient := by
  rw [injective_iff_map_eq_zero]
  intro x h
  have := ha.dot_orient x x
  rwa [h, zero_dotProduct, eq_comm, ← len_sq_dot, sq_eq_zero_iff, len_eq_zero] at this

lemma peek_inj : Function.Injective a.peek := by
  intro x y h
  simpa using congrArg (stereo false) (ha.orient_inj h)

lemma peek_rank (u : X 2) : Function.Injective (fderiv ℝ a.peek u) := by
  unfold peek
  rw [fderiv_fun_comp _ a.orient.differentiableAt (differentiable_unstereo false u),
    a.orient.fderiv]
  intro x y h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
  simpa only [fderiv_stereo_unstereo] using
    congrArg (fderiv ℝ (stereo false) (unstereo false u)) (ha.orient_inj h)

private lemma hess (f : X 3 → ℝ) (x v w : X 3) :
    fderiv ℝ (fderiv ℝ (f ∘ a.orient)) x v w =
      fderiv ℝ (fderiv ℝ f) (a.orient x) (a.orient v) (a.orient w) := by
  let e := (LinearEquiv.ofBijective a.orient.toLinearMap
    ⟨ha.orient_inj, LinearMap.injective_iff_surjective.mp ha.orient_inj⟩).toContinuousLinearEquiv
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (e x)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have l := iteratedFDeriv_two_apply (𝕜 := ℝ) (f ∘ e) x ![v, w]
  rw [h] at l
  exact l.symm.trans (iteratedFDeriv_two_apply f (e x) (fun i => e (![v, w] i)))

lemma peeks_test {f : X 3 → ℝ} {u : X 2} (hf : CAt 2 f (a.peek u)) :
    (a.peeks u).test f =
      weight u * pds [0, 1] (fun v => weight v * f (a.peek v)) u := by
  let x := unstereo false u
  change CAt 2 f (a.orient x) at hf
  let g := f ∘ a.orient
  have hg : CAt 2 g x := hf.comp x a.orient.contDiff.contDiffAt
  rw [test, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ f) (a.orient x)
    (weight u • a.orient _) (weight u • a.orient _) =
    weight u * pds (List.ofFn (id : Fin 2 → Fin 2)) (chart false g) u
  have ho : axis (X 2) 0 ⬝ᵥ axis (X 2) 1 = 0 := by simp [axis_pi]
  rw [map_smul, map_smul, smul_apply, ← ha.hess,
    ← iter_axis (chart_reg false hg), iteratedFDeriv_two_apply, id_eq, id_eq,
    chart_mixed false ho hg]
  rfl

end Good

variable {a} {d : Detector} {v u : X 2}

/-- Local regularity under testing in the second slot. -/
lemma test_reg {x : X 3} {f : X 3 × X 3 → ℝ} (hf : CAt 4 f (x, a.d)) :
    CAt 2 (fun y => a.test fun z => f (y, z)) x := by
  simp only [test, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (((hf.fderiv_snd (l := 3) le_rfl).fderiv_snd (l := 2) le_rfl).left.clm_apply
    contDiffAt_const).clm_apply contDiffAt_const

private lemma pds_scalar {f : X 2 → ℝ} {x} (a : ℝ) (hf : CAt 2 f x) :
    pds [0, 1] (fun u => a * f u) x = a * pds [0, 1] f x :=
  pds_clm (a • ContinuousLinearMap.id ℝ ℝ) _ hf

abbrev cuts : List (Fin 2 ⊕ Fin 2) := [.inl 0, .inl 1, .inr 0, .inr 1]

lemma cuts_eq {f : X 2 × X 2 → ℝ} (hf : CAt 4 f (v, u)) :
    pds cuts f (v, u) =
      pds [0, 1] (fun y => pds [0, 1] (fun z => f (y, z)) u) v :=
  pds_lr [0, 1] [0, 1] hf

/-- Weighted double chart. -/
def lens (a d : Detector) (f : X 3 × X 3 → ℝ) (z : X 2 × X 2) :=
  weight z.1 * weight z.2 * f (a.peek z.1, d.peek z.2)

variable {f : X 3 × X 3 → ℝ}

lemma lens_reg {k : ℕ∞} (hf : CAt k f (a.peek v, d.peek u)) :
    CAt k (lens a d f) (v, u) := by
  exact ((CAt.chain weight_smooth.contDiffAt contDiffAt_fst).mul
    (CAt.chain weight_smooth.contDiffAt contDiffAt_snd)).mul
      (hf.chain (x := (v, u)) (f := fun z : X 2 × X 2 => (a.peek z.1, d.peek z.2))
        ((CAt.chain a.peek_reg.contDiffAt contDiffAt_fst).prodMk
          (CAt.chain d.peek_reg.contDiffAt contDiffAt_snd)))

/-- Exact extraction of both detector tests. -/
lemma peeks_double (ha : a.Good) (hd : d.Good) (hf : CAt 4 f (a.peek v, d.peek u)) :
    (a.peeks v).test (fun x => (d.peeks u).test fun y => f (x, y)) =
      weight v * (weight u * pds cuts (lens a d f) (v, u)) := by
  have l := lens_reg hf
  have m := CAt.sliceR (n := 4) (m := 2) l [0, 1] le_rfl
  rw [ha.peeks_test (test_reg hf), cuts_eq l, ← pds_scalar _ m]
  apply congrArg _
  apply pds_congr
  filter_upwards [(((a.peek_reg (n := 0)).continuous.continuousAt).prodMk
    continuousAt_const).eventually (hf.ev (by decide))] with x hx
  have r := hx.right.lower (show 2 ≤ 4 by decide)
  rw [hd.peeks_test r]
  simp only [lens, mul_assoc]
  rw [pds_scalar _ (weight_smooth.contDiffAt.mul (r.chain d.peek_reg.contDiffAt))]
  exact mul_left_comm ..

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector

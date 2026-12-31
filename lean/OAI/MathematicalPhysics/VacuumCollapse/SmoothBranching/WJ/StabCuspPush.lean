module

import Mathlib.Analysis.Calculus.FDeriv.Mul
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Coordinate pushforward of a wave operator

`Jet2.comp` computes the jet of the pullback of a field; `LC.push` is the
corresponding pushforward of the operator (see `LC.resid_push`). No assumption
of symmetry or hyperbolicity. These are polynomial operations on jet data,
even for a possibly degenerate coordinate change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Matrix _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4

variable {E I K : Type*} {n : ℕ∞ω}

namespace Jet1

def jac (f : Jet1 X) : Mat 4 4 := Matrix.of fun i j => f.2 j i

@[simp] theorem jac_apply (f : Jet1 X) (i j) : f.jac i j = f.2 j i := rfl

@[simp] theorem jac_j1 (f : X → X) (x) : (j1 f x).jac = jacmat f x := rfl

def ident (x : X) : Jet1 X := (x, fun i => Pi.single i 1)

theorem ident_eq (x) : ident x = j1 id x := by
  refine Prod.ext rfl ?_
  funext i
  exact pd_id.symm

@[simp] theorem jac_ident (x) : (ident x).jac = 1 := by rw [ident_eq, jac_j1, jacmat_id]

variable [AddCommGroup E] [Module ℝ E]

def comp (u : Jet1 E) (f : Jet1 X) : Jet1 E :=
  (u.1, fun i => ∑ k, f.2 i k • u.2 k)

variable (u v : Jet1 E) (f g : Jet1 X)

theorem comp_assoc : (u.comp f).comp g = u.comp (f.comp g) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [comp, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_assoc]
  rw [Finset.sum_comm]

@[simp] theorem jac_comp : (f.comp g).jac = f.jac * g.jac := by
  ext
  simp [jac, comp, Matrix.mul_apply, mul_comm]

@[simp] theorem comp_ident (x) : u.comp (ident x) = u := by
  refine Prod.ext rfl ?_
  funext i
  simp [comp, ident, Pi.single_apply, ite_smul]

@[simp] theorem ident_comp : (ident f.1).comp f = f := by
  refine Prod.ext rfl ?_
  funext i j
  simp [comp, ident, Pi.single_apply]

@[simp] theorem add_comp : (u + v).comp f = u.comp f + v.comp f := by
  refine Prod.ext rfl ?_
  funext i
  simp [comp, smul_add, Finset.sum_add_distrib]

@[simp] theorem smul_comp (c : ℝ) : (c • u).comp f = c • u.comp f := by
  refine Prod.ext rfl ?_
  funext i
  simp [comp, Finset.smul_sum, smul_comm _ c]

end Jet1

namespace Jet2

def ident (x : X) : Jet2 X := (Jet1.ident x, 0)

theorem ident_eq (x) : ident x = j2 id x := by
  apply Prod.ext (Jet1.ident_eq x)
  funext i j
  simp [ident, j2, hess, pd_const, show pd j (id : X → X) = fun _ => Pi.single j 1 from funext fun _ => pd_id]

variable [AddCommGroup E] [Module ℝ E]

def comp (u : Jet2 E) (f : Jet2 X) : Jet2 E :=
  (u.1.comp f.1, fun i j =>
    (∑ k, ∑ l, (f.1.2 i k * f.1.2 j l) • u.2 k l) + ∑ k, f.2 i j k • u.1.2 k)

variable (u v : Jet2 E) (f g : Jet2 X)

omit [Module ℝ E] in
private theorem exchange (p : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E) :
    ∑ i, ∑ j, ∑ k, ∑ l, p i j k l = ∑ k, ∑ l, ∑ i, ∑ j, p i j k l := by
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem comp_assoc : (u.comp f).comp g = u.comp (f.comp g) := by
  apply Prod.ext (Jet1.comp_assoc ..)
  funext i j
  simp only [comp, Jet1.comp, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_smul, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_smul, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib, ← mul_smul]
  rw [add_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [exchange]
    simp [mul_left_comm, mul_comm, mul_assoc]
  · refine congrArg₂ (· + ·) ?_ ?_
    · conv => lhs; arg 2; ext; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]

@[simp] theorem comp_ident (x) : u.comp (ident x) = u := by
  apply Prod.ext (Jet1.comp_ident ..)
  funext i j
  simp [comp, ident, Jet1.ident, Pi.single_apply, mul_ite, ite_smul]

@[simp] theorem ident_comp : (ident f.1.1).comp f = f := by
  refine Prod.ext (Jet1.ident_comp f.1) ?_
  funext i j k
  simp [comp, ident, Jet1.ident, Pi.single_apply]

@[simp] theorem add_comp : (u + v).comp f = u.comp f + v.comp f := by
  refine Prod.ext (Jet1.add_comp ..) ?_
  funext i j
  simp [comp, smul_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]

@[simp] theorem smul_comp (c : ℝ) : (c • u).comp f = c • u.comp f := by
  refine Prod.ext (Jet1.smul_comp ..) ?_
  funext i j
  simp [comp, smul_add, Finset.smul_sum, smul_comm _ c]

end Jet2

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Jet1.jac_cd : ContDiff ℝ n jac :=
  let d : ContDiff ℝ n (fun z : Jet1 X => z.2) := contDiff_snd
  contDiff_matrix.mpr fun i j => contDiff_pi.mp (contDiff_pi.mp d j) i

theorem Jet1.comp_cd : ContDiff ℝ n (fun z : Jet1 E × Jet1 X => z.1.comp z.2) := by
  have d : ContDiff ℝ n (fun z : Jet1 E × Jet1 X => z) := contDiff_id
  unfold comp
  refine d.fst.fst.prodMk (contDiff_pi.mpr fun i => ContDiff.sum fun k _ => ?_)
  exact (contDiff_pi.mp (contDiff_pi.mp d.snd.snd i) k).smul (contDiff_pi.mp d.fst.snd k)

theorem Jet2.comp_cd : ContDiff ℝ n (fun z : Jet2 E × Jet2 X => z.1.comp z.2) := by
  have d : ContDiff ℝ n (fun z : Jet2 E × Jet2 X => z) := contDiff_id
  unfold comp
  have e i := contDiff_pi.mp (contDiff_pi.mp d.snd.fst.snd i)
  refine (Jet1.comp_cd.comp (d.fst.fst.prodMk d.snd.fst)).prodMk
    (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ContDiff.add ?_ ?_)
  · exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
      ((e i k).mul (e j l)).smul (contDiff_pi.mp (contDiff_pi.mp d.fst.snd k) l)
  · exact ContDiff.sum fun k _ =>
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp d.snd.snd i) j) k).smul
        (contDiff_pi.mp d.fst.fst.snd k)

variable {u : X → E} {f : X → X} {x : X}

theorem j1_comp (hu : DifferentiableAt ℝ u (f x)) (hf : DifferentiableAt ℝ f x) :
    j1 (u ∘ f) x = (j1 u (f x)).comp (j1 f x) :=
  Prod.ext rfl (funext fun _ => (pd_comp hu hf).trans (fderiv_apply_eq_sum_pd ..))

theorem j2_comp (hu : ContDiffAt ℝ 2 u (f x)) (hf : ContDiffAt ℝ 2 f x) :
    j2 (u ∘ f) x = (j2 u (f x)).comp (j2 f x) := by
  have du := hu.differentiableAt (by decide)
  have df := hf.differentiableAt (by decide)
  refine Prod.ext (j1_comp du df) ?_
  funext i j
  have eq : pd j (u ∘ f) =ᶠ[𝓝 x] fun y => ∑ k, pd j f y k • pd k u (f y) := by
    filter_upwards [hf.eventually (by decide),
      hf.continuousAt.eventually (hu.eventually (by decide))] with y a b
    exact (pd_comp (b.differentiableAt (by decide)) (a.differentiableAt (by decide))).trans
      (fderiv_apply_eq_sum_pd ..)
  have d1 := (hf.pd j (m := 1) le_rfl).differentiableAt (by decide)
  have d2 k := (hu.pd k (m := 1) le_rfl).differentiableAt (by decide)
  have d1' := differentiableAt_pi.mp d1
  have d2' k : DifferentiableAt ℝ (fun y => pd k u (f y)) x := (d2 k).comp x df
  simp only [Jet2.comp, j2, hess, j1, grad]
  rw [eq.pd_eq, pd_fun_sum]
  rotate_left; · exact fun k _ => DifferentiableAt.smul (d1' k) (d2' k)
  simp only [pd_fun_smul (d1' _) (d2' _), pd_fun_comp (d2 _) df, pd_apply d1,
    fderiv_apply_eq_sum_pd, Finset.smul_sum, Finset.sum_add_distrib, ← mul_smul]
  rw [add_comm, Finset.sum_comm]
  simp [mul_comm]

end

namespace LC
variable [Fintype I]

section
variable [Ring K] [Algebra ℝ K]

/-- Recover the lower coefficients by testing on value and first-derivative jets. -/
theorem ext_resid_a {l m : LC I K} (ha : l.a = m.a) (h : ∀ u, l.resid u = m.resid u) :
    l = m := by
  classical
  refine Prod.ext ha (Prod.ext ?_ ?_)
  · funext i
    ext j k
    have := congrFun (h ((0, Pi.single i (Pi.single k 1)), 0)) j
    simpa [resid, ha, lower, b, Pi.single_apply, apply_ite] using this
  · ext j k
    have := congrFun (h ((Pi.single k 1, 0), 0)) j
    simpa [resid, ha, lower, c] using this

theorem ext_resid [Nonempty I] [Nontrivial K] {l m : LC I K}
    (h : ∀ u, l.resid u = m.resid u) : l = m := by
  apply ext_resid_a _ h
  ext i j
  have := congrFun (h ((0, 0), Pi.single i (Pi.single j 1))) (Classical.arbitrary I)
  simpa [resid, boxJet, lower, Pi.single_apply, ite_apply, mul_ite, Algebra.smul_def] using this

variable [DecidableEq I]

/-- Coordinate pushforward of the operator by a chart with given jet. -/
def push (l : LC I K) (f : Jet2 X) : LC I K :=
  (f.1.jac * l.a * f.1.jacᵀ,
   (fun k => (∑ i, f.1.2 i k • l.b i) + boxJet l.a f.2 k • 1),
   l.c)

variable (l m : LC I K) (f g : Jet2 X)

omit [Fintype I] in
theorem a_push : (l.push f).a = f.1.jac * l.a * f.1.jacᵀ := rfl

omit [Fintype I] in
theorem b_push (k) : (l.push f).b k = (∑ i, f.1.2 i k • l.b i) + boxJet l.a f.2 k • 1 := rfl

omit [Fintype I] in
theorem c_push : (l.push f).c = l.c := rfl

theorem resid_push (u) : (l.push f).resid u = l.resid (u.comp f) := by
  simp only [resid, lower, b_push, a_push, c_push, Jet2.comp, Jet1.comp, neg_inj, ← add_assoc]
  refine congrArg (· + _) ?_
  simp only [boxJet, Matrix.mul_apply, transpose_apply, Jet1.jac_apply, add_mulVec, sum_mulVec,
    smul_mulVec, one_mulVec, mulVec_sum, mulVec_smul, Finset.sum_mul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_smul, smul_add, Finset.smul_sum, ← mul_smul,
    Finset.sum_add_distrib]
  rw [← add_assoc, add_right_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_
    · rw [Jet2.exchange, Finset.sum_comm]
      simp only [mul_assoc, mul_left_comm (f.1.2 _ _) (l.a _ _)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

theorem push_comp : l.push (f.comp g) = (l.push g).push f := by
  apply ext_resid_a
  · simp [a_push, Jet2.comp, transpose_mul, mul_assoc]
  · intro; simp [resid_push, Jet2.comp_assoc]

@[simp] theorem push_ident (x) : l.push (Jet2.ident x) = l := by
  apply ext_resid_a
  · simp [a_push, Jet2.ident]
  · intro; simp [resid_push]

@[simp] theorem add_push : (l + m).push f = l.push f + m.push f := by
  apply ext_resid_a
  · rw [a_push, show (l + m).a = l.a + m.a from rfl, mul_add, add_mul]
    rfl
  · intro; simp [add_resid, resid_push]

@[simp] theorem smul_push (c : ℝ) : (c • l).push f = c • l.push f := by
  apply ext_resid_a
  · rw [a_push, show (c • l).a = c • l.a from rfl, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  · intro; simp [smul_resid, resid_push]
end

variable [DecidableEq I] [NormedRing K] [NormedAlgebra ℝ K]

theorem push_cd : ContDiff ℝ n (fun z : LC I K × Jet2 X => z.1.push z.2) := by
  have d : ContDiff ℝ n (fun z : LC I K × Jet2 X => z) := contDiff_id
  have e := Jet1.jac_cd.comp d.snd.fst
  unfold push
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ d.fst.snd.snd)
  · exact (e.matrix_mul d.fst.fst).matrix_mul e.matrix_transpose
  · refine contDiff_pi.mpr fun k => ContDiff.add (ContDiff.sum fun i _ => ?_) ?_
    · exact (contDiff_matrix.mp e k i).smul (contDiff_pi.mp d.fst.snd.fst i)
    · have c := ((boxJetL X).contDiff.comp d.fst.fst).clm_apply d.snd.snd
      exact (contDiff_pi.mp c k).smul contDiff_const

end LC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

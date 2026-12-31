module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabCuspPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm

/-!
# Transport in other coordinates

Naturality of the transport operator under coordinate pushforward.
The operator takes as inputs phase gradient/Hessian, and amplitude and first
derivatives. These transform via `Cov.pull` and `Jet1.comp` respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Matrix ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4

variable {E I K : Type*}

/-- Gradient and Hessian of a scalar two-jet. -/
def Jet2.cov (p : Jet2 ℝ) : Cov := (p.1.2, p.2)

/-- Pull back phase data by a chart jet. -/
def Cov.pull (ξ : Cov) (f : Jet2 X) : Cov :=
  (Jet2.comp ((0, ξ.1), ξ.2) f).cov

@[simp] lemma cov_j2 (φ : X → ℝ) (x : X) : (j2 φ x).cov = jCov φ x := rfl

lemma Jet2.cov_comp (p : Jet2 ℝ) (f : Jet2 X) : (p.comp f).cov = p.cov.pull f := rfl

lemma jCov_comp {φ : X → ℝ} {χ : X → X} {x : X}
    (hφ : ContDiffAt ℝ 2 φ (χ x)) (hχ : ContDiffAt ℝ 2 χ x) :
    jCov (φ ∘ χ) x = (jCov φ (χ x)).pull (j2 χ x) :=
  congrArg Jet2.cov (j2_comp hφ hχ)

namespace Cov

variable (ξ : Cov) (f g : Jet2 X)

lemma pull_comp : ξ.pull (f.comp g) = (ξ.pull f).pull g :=
  congrArg Jet2.cov (Jet2.comp_assoc ((0, ξ.1), ξ.2) f g).symm

@[simp] lemma pull_ident (x : X) : ξ.pull (Jet2.ident x) = ξ :=
  congrArg Jet2.cov (Jet2.comp_ident ((0, ξ.1), ξ.2) x)

lemma pull_fst : (ξ.pull f).1 = f.1.jacᵀ *ᵥ ξ.1 := rfl

lemma pull_cd {n : ℕ∞ω} : ContDiff ℝ n (fun p : Cov × Jet2 X => p.1.pull p.2) := by
  have h : ContDiff ℝ n (fun p : Cov × Jet2 X => p) := contDiff_id
  have k := Jet2.comp_cd.comp ((((contDiff_const (c := (0 : ℝ))).prodMk h.fst.fst).prodMk
    h.fst.snd).prodMk h.snd)
  exact k.fst.snd.prodMk k.snd

end Cov

lemma crossJet_comp [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : Cov) (w : Jet1 E) (f : Jet2 X) :
    (crossJet ξ w).comp f = crossJet (ξ.pull f) (w.comp f.1) := by
  simp only [Jet2.comp, crossJet, Cov.pull, Jet2.cov, Jet1.comp, modGrad, smul_eq_mul]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    simp only [modGrad, Finset.sum_smul, ← mul_smul]
  · funext i j
    simp only [Finset.smul_sum]
    simp only [add_smul, smul_add, Finset.sum_smul, ← mul_smul,
      Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm, mul_left_comm, add_assoc]

lemma symb_dot_mulVec (a : Mat 4 4) (q : X) : symb a q = q ⬝ᵥ (a *ᵥ q) := by
  simp only [symb, boxJet, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  simp only [mul_left_comm]

lemma symb_push (a J : Mat 4 4) (q : X) :
    symb (J * a * Jᵀ) q = symb a (Jᵀ *ᵥ q) := by
  rw [symb_dot_mulVec, symb_dot_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

variable [NormedRing K] [NormedAlgebra ℝ K] [Fintype I] [DecidableEq I]

lemma LC.transport_push (l : LC I K) (f : Jet2 X) (ξ : Cov) (w : Jet1 (I → K)) :
    (l.push f).transport ξ w = l.transport (ξ.pull f) (w.comp f.1) := by
  rw [transport, resid_push, crossJet_comp, transport]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

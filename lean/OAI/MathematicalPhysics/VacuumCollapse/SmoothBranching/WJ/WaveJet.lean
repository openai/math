module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Local wave equations on jets

Conventions for quasilinear wave systems (Ha2.1, etc.) and their
linearizations. We normally have principal matrix `a` Lorentzian and
normalized by `a 0 0 = -1`; residuals are signed so as to have coefficient
`+1` on the second time derivative for this normalization.

Exchange parameters (including feedback variables) are treated as *frozen*
for linearization unless otherwise stated.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => Fin 4

@[expose] public section

abbrev Jet1 (E : Type*) := E × (Fin 4 → E)

abbrev Hess (E : Type*) := Fin 4 → Fin 4 → E

abbrev Jet2 (E : Type*) := Jet1 E × Hess E

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def j1 (f : V 4 → E) (x : V 4) : Jet1 E := (f x, grad f x)

def hess (f : V 4 → E) (x : V 4) : Hess E := fun i j => pd i (pd j f) x

def j2 (f : V 4 → E) (x : V 4) : Jet2 E := (j1 f x, hess f x)
end

def boxJet {E : Type*} [AddCommMonoid E] [SMul ℝ E] (a : Mat 4 4) (h : Hess E) : E :=
  ∑ i, ∑ j, a i j • h i j

def GoodA (a : Mat 4 4) : Prop := Lorentz a ∧ a 0 0 = -1

/-- Linear wave coefficient list. -/
abbrev LC (I : Type*) (K : Type*) :=
  Mat 4 4 × (Fin 4 → Matrix I I K) × Matrix I I K

variable {I K : Type*}

namespace LC

abbrev a (l : LC I K) := l.1

abbrev b (l : LC I K) := l.2.1

abbrev c (l : LC I K) := l.2.2

def good (l : LC I K) : Prop := GoodA l.a

def toComplex (l : LC I ℝ) : LC I ℂ :=
  (l.a, fun i => (l.b i).map Complex.ofReal, l.c.map Complex.ofReal)

variable [Fintype I] [Ring K]

def lower (l : LC I K) (j : Jet1 (I → K)) : I → K :=
  (∑ i, l.b i *ᵥ j.2 i) + l.c *ᵥ j.1

def resid [SMul ℝ K] (l : LC I K) (j : Jet2 (I → K)) : I → K :=
  -(boxJet l.a j.2 + l.lower j.1)

end LC

/-- Quasilinear wave coefficient functions. -/
structure Form (P : Type*) (I : Type*) where
  a : P × (I → ℝ) → Mat 4 4
  rhs : P × Jet1 (I → ℝ) → (I → ℝ)

namespace Form

variable {P : Type*}

local notation "E" => (I → ℝ)

def good (F : Form P I) (z : P × E) : Prop := GoodA (F.a z)

def resid (F : Form P I) (z : P × Jet2 E) : E :=
  -(boxJet (F.a (z.1, z.2.1.1)) z.2.2 - F.rhs (z.1, z.2.1))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]

def smoothAt (F : Form P I) (z : P × E) : Prop :=
  ContDiffAt ℝ ∞ F.a z ∧ ∀ d, ContDiffAt ℝ ∞ F.rhs (z.1, z.2, d)

open Classical in
/-- First-order matrix in the linearization. Uses no second derivatives. -/
def linB (F : Form P I) (z : P × Jet1 E) (i : T) : Matrix I I ℝ :=
  .of fun r s => -fderiv ℝ F.rhs z (0, 0, Pi.single i (Pi.single s 1)) r

open Classical in
def linC (F : Form P I) (z : P × Jet2 E) : Matrix I I ℝ :=
  .of fun r s =>
    boxJet (fderiv ℝ F.a (z.1, z.2.1.1) (0, Pi.single s 1)) z.2.2 r -
      fderiv ℝ F.rhs (z.1, z.2.1) (0, Pi.single s 1, 0) r

/-- Coefficients of the linearization (in the field, not the parameters). -/
def lin (F : Form P I) (z : P × Jet2 E) : LC I ℝ :=
  (F.a (z.1, z.2.1.1), F.linB (z.1, z.2.1), F.linC z)

end Form

end

variable {I K : Type*}

/-! ## Calculus -/

public section

open scoped FastInstances.Normed

@[expose] def bundle₂ {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E → F → G)
    (add₁ : ∀ a b x, f (a + b) x = f a x + f b x)
    (smul₁ : ∀ a (r : ℝ) x, f (r • a) x = r • f a x)
    (add₂ : ∀ a x y, f a (x + y) = f a x + f a y)
    (smul₂ : ∀ a (r : ℝ) x, f a (r • x) = r • f a x) :
    E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => LinearMap.toContinuousLinearMap {
      toFun := f a
      map_add' := add₂ a
      map_smul' := smul₂ a
    }
    map_add' := fun a b => ContinuousLinearMap.ext (add₁ a b)
    map_smul' := fun r a => ContinuousLinearMap.ext (smul₁ a r)
  }

open Filter
open scoped Topology

variable {n m : ℕ∞ω}

section
open SmoothBranching.Extensions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : V 4 → E} {x : V 4}

theorem j1_congr (h : f =ᶠ[𝓝 x] g) : j1 f x = j1 g x :=
  Prod.ext h.eq_of_nhds (grad_congr h)

theorem hess_congr (h : f =ᶠ[𝓝 x] g) : hess f x = hess g x := by
  funext i j
  have e : pd j f =ᶠ[𝓝 x] pd j g :=
    h.eventuallyEq_nhds.mono fun _ e => congrFun (grad_congr e) j
  exact congrFun (grad_congr e) i

theorem j2_congr (h : f =ᶠ[𝓝 x] g) : j2 f x = j2 g x :=
  Prod.ext (j1_congr h) (hess_congr h)

theorem j1_cd (hf : ContDiffAt ℝ n f x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (j1 f) x :=
  (hf.of_le (le_self_add.trans hm)).prodMk (hf.grad hm)

theorem hess_cd (hf : ContDiffAt ℝ n f x) (hm : m + 2 ≤ n) :
    ContDiffAt ℝ m (hess f) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (hf.pd j ((add_assoc m 1 1).trans_le hm)).pd i le_rfl

theorem hess_grad (hf : ContDiffAt ℝ 2 f x) :
    hess f x = grad (grad f) x := by
  funext i
  exact (pd_pi (i := i) (fun j =>
    (hf.pd j (show 1 + 1 ≤ (2 : ℕ∞ω) by decide)).differentiableAt (by decide))).symm

theorem j2_cd (hf : ContDiffAt ℝ n f x) (hm : m + 2 ≤ n) :
    ContDiffAt ℝ m (j2 f) x :=
  (j1_cd hf (le_trans (by gcongr; decide) hm)).prodMk (hess_cd hf hm)

variable [FiniteDimensional ℝ E]

variable (E) in
/-- Bundled principal contraction. -/
@[expose] def boxJetL : Mat 4 4 →L[ℝ] Hess E →L[ℝ] E :=
  bundle₂ boxJet
    (by simp [boxJet, add_smul, Finset.sum_add_distrib])
    (by simp [boxJet, mul_smul, Finset.smul_sum])
    (by simp [boxJet, smul_add, Finset.sum_add_distrib])
    (fun a r h => by simp [boxJet, smul_comm _ r, Finset.smul_sum])

theorem boxJetL_apply (a : Mat 4 4) (h : Hess E) :
    boxJetL E a h = boxJet a h := rfl

end

namespace LC

variable [Fintype I]

section
variable [Ring K]

theorem add_lower (l m : LC I K) (j) : (l + m).lower j = l.lower j + m.lower j := by
  simp [lower, b, c, Matrix.add_mulVec, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem lower_add (l : LC I K) (j k) : l.lower (j + k) = l.lower j + l.lower k := by
  simp [lower, Matrix.mulVec_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem smul_lower [Algebra ℝ K] (l : LC I K) (r : ℝ) (j) : (r • l).lower j = r • l.lower j := by
  simp [lower, b, c, Matrix.smul_mulVec, smul_add, Finset.smul_sum]

theorem lower_smul {R : Type*} [DistribSMul R K] [SMulCommClass R K K]
    (l : LC I K) (r : R) (j) : l.lower (r • j) = r • l.lower j := by
  simp [lower, Matrix.mulVec_smul, smul_add, Finset.smul_sum]

variable [Algebra ℝ K]

theorem add_resid (l m : LC I K) (j) : (l + m).resid j = l.resid j + m.resid j := by
  unfold resid
  rw [add_lower, ← neg_add]
  congr 1
  simp [boxJet, a, add_smul, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem resid_add (l : LC I K) (j k) : l.resid (j + k) = l.resid j + l.resid k := by
  unfold resid
  rw [Prod.fst_add, lower_add, ← neg_add]
  congr 1
  simp [boxJet, smul_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem smul_resid (l : LC I K) (r : ℝ) (j) : (r • l).resid j = r • l.resid j := by
  unfold resid
  rw [smul_lower, smul_neg, smul_add]
  simp [boxJet, a, mul_smul, Finset.smul_sum]

theorem resid_smul {R : Type*} [DistribSMul R K] [SMulCommClass R K K]
    [SMulCommClass ℝ R K] (l : LC I K) (r : R) (j) :
    l.resid (r • j) = r • l.resid j := by
  unfold resid
  rw [Prod.smul_fst, lower_smul, smul_neg, smul_add]
  simp [boxJet, smul_comm _ r, Finset.smul_sum]

end

section
variable [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]

variable (I K) in
@[expose] def residL : LC I K →L[ℝ] Jet2 (I → K) →L[ℝ] (I → K) :=
  bundle₂ resid add_resid smul_resid resid_add resid_smul

theorem residL_apply (l : LC I K) (j) : residL I K l j = l.resid j := rfl

theorem resid_cd : ContDiff ℝ n (fun z : LC I K × Jet2 (I → K) => z.1.resid z.2) :=
  ((residL I K).contDiff.comp contDiff_fst).clm_apply contDiff_snd

end

end LC

namespace Form

open ContinuousLinearMap

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
    {F : Form P I}

local notation "E" => (I → ℝ)
local notation "D" => (Fin 4 → E)
local notation "Z" => (P × Jet2 E)

variable {z : P × Jet2 (I → ℝ)}

theorem smoothAt.resid (h : F.smoothAt (z.1, z.2.1.1)) :
    ContDiffAt ℝ ∞ F.resid z := by
  have i : ContDiffAt ℝ ∞ (fun z => z) z := contDiffAt_id
  have A := h.1.fun_comp z (i.fst.prodMk i.snd.fst.fst)
  have R := (h.2 z.2.1.2).fun_comp z (i.fst.prodMk i.snd.fst)
  exact ((((boxJetL E).contDiff.contDiffAt.fun_comp z A).clm_apply i.snd.snd).sub R).neg

theorem smoothAt.linB {w : P × Jet1 E} (h : F.smoothAt (w.1, w.2.1)) :
    ContDiffAt ℝ ∞ F.linB w := by
  classical
  have hR : ContDiffAt ℝ ∞ (fderiv ℝ F.rhs) w :=
    (h.2 w.2.2).fderiv_right (by decide)
  refine contDiffAt_pi.mpr fun i => contDiffAt_matrix.mpr fun r s => ?_
  exact (contDiffAt_pi.mp (hR.clm_apply (contDiffAt_const
    (c := (0, 0, Pi.single i (Pi.single s 1))))) r).neg

theorem smoothAt.linC (h : F.smoothAt (z.1, z.2.1.1)) :
    ContDiffAt ℝ ∞ F.linC z := by
  classical
  have i : ContDiffAt ℝ ∞ (fun z => z) z := contDiffAt_id
  have A := (h.1.fderiv_right (m := ∞) (by decide)).fun_comp z
    (i.fst.prodMk i.snd.fst.fst)
  have R := ((h.2 z.2.1.2).fderiv_right (m := ∞) (by decide)).fun_comp z
    (i.fst.prodMk i.snd.fst)
  refine contDiffAt_matrix.mpr fun r s => ?_
  have a := A.clm_apply (contDiffAt_const (c := (0, Pi.single s 1)))
  have b := R.clm_apply (contDiffAt_const (c := (0, Pi.single s 1, 0)))
  have p := ((boxJetL E).contDiff.contDiffAt.fun_comp z a).clm_apply i.snd.snd
  exact contDiffAt_pi.mp (p.sub b) r

theorem smoothAt.lin (h : F.smoothAt (z.1, z.2.1.1)) :
    ContDiffAt ℝ ∞ F.lin z := by
  have i : ContDiffAt ℝ ∞ (fun z => z) z := contDiffAt_id
  have A := h.1.fun_comp z (i.fst.prodMk i.snd.fst.fst)
  have B := (h.linB (w := (z.1, z.2.1))).fun_comp z (i.fst.prodMk i.snd.fst)
  exact A.prodMk (B.prodMk h.linC)

open Classical in
private theorem action (l : E →L[ℝ] E) (x : E) :
    Matrix.of (fun r s => l (Pi.single s 1) r) *ᵥ x = l x := by
  funext r
  simp [Matrix.mulVec, dotProduct]
  calc
    _ = l (∑ i, Pi.single i (x i)) r := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, show (Pi.single i (x i) : E) = x i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
      rfl
    _ = _ := by rw [Finset.univ_sum_single]

theorem linB_mulVec (F : Form P I) (z : P × Jet1 E) (i : T) (x : E) :
    F.linB z i *ᵥ x = -fderiv ℝ F.rhs z (0, 0, Pi.single i x) := by
  let inc : E →L[ℝ] P × Jet1 E :=
    (0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] E).prod (single ℝ (fun _ => E) i))
  exact action (-((fderiv ℝ F.rhs z).comp inc)) x

theorem linC_mulVec (F : Form P I) (z : Z) (x : E) :
    F.linC z *ᵥ x =
      boxJet (fderiv ℝ F.a (z.1, z.2.1.1) (0, x)) z.2.2 -
        fderiv ℝ F.rhs (z.1, z.2.1) (0, x, 0) := by
  let A := (fderiv ℝ F.a (z.1, z.2.1.1)).comp (inr ℝ P E)
  let R := (fderiv ℝ F.rhs (z.1, z.2.1)).comp
    ((0 : E →L[ℝ] P).prod (inl ℝ E D))
  exact action (((boxJetL E).flip z.2.2).comp A - R) x

theorem linB_contract (F : Form P I) (z : P × Jet1 E) (d : D) :
    ∑ i, (F.linB z i *ᵥ d i) = -fderiv ℝ F.rhs z (0, 0, d) := by
  let l := (-fderiv ℝ F.rhs z).comp
    ((0 : D →L[ℝ] P).prod (inr ℝ E D))
  simp_rw [linB_mulVec]
  change ∑ i, l (Pi.single i (d i)) = l d
  rw [← map_sum, Finset.univ_sum_single]

theorem lin_lower (F : Form P I) (z : Z) (j : Jet1 E) :
    (F.lin z).lower j =
      boxJet (fderiv ℝ F.a (z.1, z.2.1.1) (0, j.1)) z.2.2 -
        fderiv ℝ F.rhs (z.1, z.2.1) (0, j) := by
  simp only [LC.lower, LC.b, LC.c, lin, linB_contract, linC_mulVec]
  rw [show ((0, j) : P × Jet1 E) = (0, 0, j.2) + (0, j.1, 0) by
    ext : 2 <;> simp, map_add]
  exact alg _ _ _
where
  alg (a b c : E) : -a + (b - c) = b - (a + c) := by abel

theorem smoothAt.fderiv_resid (h : F.smoothAt (z.1, z.2.1.1)) (p : P) (j : Jet2 E) :
    fderiv ℝ F.resid z (p, j) =
      -(boxJet (F.a (z.1, z.2.1.1)) j.2 +
        boxJet (fderiv ℝ F.a (z.1, z.2.1.1) (p, j.1.1)) z.2.2 -
        fderiv ℝ F.rhs (z.1, z.2.1) (p, j.1)) := by
  have i := hasFDerivAt_id (𝕜 := ℝ) z
  have A := (h.1.differentiableAt (by decide)).hasFDerivAt.comp z
    (i.fst.prodMk i.snd.fst.fst)
  have R := ((h.2 z.2.1.2).differentiableAt (by decide)).hasFDerivAt.comp z
    (i.fst.prodMk i.snd.fst)
  have d := ((boxJetL E).hasFDerivAt.comp z A).clm_apply i.snd.snd
  exact DFunLike.congr_fun ((d.sub R).neg.fderiv) (p, j)

/-- Coefficients give exactly the linearization. -/
theorem smoothAt.lin_resid (h : F.smoothAt (z.1, z.2.1.1)) (j : Jet2 E) :
    (F.lin z).resid j = fderiv ℝ F.resid z (0, j) := by
  rw [LC.resid, lin_lower, h.fderiv_resid, add_sub_assoc]
  rfl

end Form

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ

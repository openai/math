module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Elimination of duplicate slots

All algebraic, no regularity needed.

For convenience we even prove a general identity about the Taylor
coefficients: padding (adding zero columns to a coefficient) commutes
with `divide` as a total function, enabling unconditional identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf Function MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise Kronecker
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma hadamard_split [CompleteSpace F] [CompleteSpace G] (f : E → F)
    (L : F →L[ℝ] G) (R : G →L[ℝ] F) (h : LeftInverse R L) (a b : E) :
    hadamard (L ∘ f) a b = L.comp (hadamard f a b) := by
  let L' := ContinuousLinearMap.compL ℝ E _ _ L
  let R' := ContinuousLinearMap.compL ℝ E _ _ R
  have h' : LeftInverse R' L' := fun _ => ContinuousLinearMap.ext fun _ => h _
  have d (x : E) : fderiv ℝ (L ∘ f) x = L' (fderiv ℝ f x) := by
    by_cases hf : DifferentiableAt ℝ f x
    · exact (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    · have hn : ¬DifferentiableAt ℝ (L ∘ f) x := by
        intro g
        have e : R ∘ (L ∘ f) = f := funext fun _ => h _
        exact hf (e ▸ R.differentiableAt.comp x g)
      rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hf, map_zero]
  simp only [hadamard, d]
  exact L'.integral_comp_comm' (R'.lipschitzWith.to_rightInverse h') _

variable {K I J I' : Type} [Fintype K] [Fintype I] [Fintype J] [Fintype I']

private def right (J : Type) [Fintype J] (P : Matrix I I' ℂ) : Matrix J I ℂ →L[ℝ] Matrix J I' ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := (· * P)
      map_add' := fun _ _ => Matrix.add_mul ..
      map_smul' := fun _ _ => Matrix.smul_mul .. }

/-- Padding a coefficient matrix, represented here by composition with
a surjective linear map, and the resulting padding of its Taylor data. -/
public lemma divide_mul [DecidableEq I] [DecidableEq K]
    (c : (K → ℝ) → Matrix J I ℂ) (P : Matrix I I' ℂ) (Q : Matrix I' I ℂ)
    (h : P * Q = 1) (b : K → ℝ) :
    divide (fun x => c x * P) b = divide c b * ((1 : Matrix K K ℂ) ⊗ₖ P) := by
  have e := hadamard_split c (right J P) (right J Q)
    (fun M => show M * P * Q = M by rw [Matrix.mul_assoc, h, Matrix.mul_one]) 0 b
  change hadamard (fun x => c x * P) 0 b = _ at e
  ext j ⟨k,i⟩
  simp only [divide, Matrix.of_apply, e, ContinuousLinearMap.comp_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

end

@[expose] public section
open SmoothBranching

variable {I J K L : Type}

section
variable [Fintype I] [Fintype J]

lemma kronecker_outer (A : Matrix K I ℂ) (B : Matrix L J ℂ) (u : Arr I) (v : Arr J) :
    A ⊗ₖ B *ᵥ outer u v = outer (A *ᵥ u) (B *ᵥ v) := by
  funext x
  rw [outer_apply]
  simp only [Matrix.mulVec, dotProduct, outer_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_mul_mul_comm ..

end

section
variable (b : Bool) [Fintype I]

private lemma pick_sum (i : I) (u : Arr (Bool × I)) :
    ∑ k, pick b i k * u k = u (b,i) := by
  classical
  simp only [pick, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma pick_mul (A : Matrix (Bool × I) J ℂ) (i j) :
    (pick (I := I) b * A) i j = A (b,i) j :=
  pick_sum b i (fun k => A k j)

lemma pick_repeat [DecidableEq I] :
    pick b * repeatTwo = (1 : Matrix I I ℂ) := by
  ext i j
  simp [pick_mul, repeatTwo, Matrix.one_apply, eq_comm]

lemma pick_mulVec (u : Arr (Bool × I)) (i) : (pick b *ᵥ u) i = u (b,i) :=
  pick_sum ..

end

section
variable [Fintype I] (b : Bool) (A B : FOp 3 J I) (u : FSeq 3 J)

lemma tandem_read (x) : pick b *ᵥ vsynth (tandem A B u) x = vsynth ((cond b B A) u) x :=
  funext fun i => pick_mulVec _ _ i

lemma tandem_pick :
    mmulOp (fun _ => pick b) (tandem A B u) = (cond b B A) u := by
  funext k
  rw [mmulOp_eq, block_apply]
  exact pick_mulVec b (fun i => tandem A B u (k.1,i)) k.2

lemma tandem_vmul (f : V 3 → Matrix K I ℂ) :
    vmulOp (fun x => f x * pick b) (tandem A B u) = vmulOp f ((cond b B A) u) := by
  rw [← vmulOp_comp_mmulOp, LinearMap.comp_apply, tandem_pick]

end

namespace StageSetup

variable {Y : Mfd 3} [Pack Y] [Fintype I] {X : Indices} (p : StageSetup Y I X)

/-- Unweighted copy. -/
def free : Slot I X.U₀ :=
  ⟨fun t => p.u₀.unpack ∘ₗ p.base.U₀.op t, p.base.U₀.top⟩

lemma U₀_op (t) : p.sys.U₀.op t = tandem (p.base.U₀.op t) (p.free.op t) := rfl

lemma c₀ (t x b) : p.sys.c₀ t x b = p.base.c₀ t x b * pick false := rfl

lemma c₂ (t x b) : p.sys.c₂ t x b = p.base.c₂ t x b * (pick true ⊗ₖ pick false) := rfl

lemma F (t u) : p.sys.F t u =
    p.base.d t +
      p.base.V₁.op t (vanalyze (fun x =>
        p.base.c₀ t x (p.sys.b t u x) *ᵥ p.base.U₀.read t u x)) +
      p.base.V₀.op t (vanalyze (fun x =>
        p.base.c₁ t x (p.sys.b t u x) *ᵥ p.base.U₁.read t u x +
        p.base.c₂ t x (p.sys.b t u x) *ᵥ outer (p.free.read t u x) (p.base.U₀.read t u x))) := by
  simp only [Sys.F, c₀, c₂, Slot.read, U₀_op, ← Matrix.mulVec_mulVec, kronecker_outer, tandem_read]
  rfl

lemma H : p.sys.H = p.base.H := by
  funext t
  refine LinearMap.ext fun u => ?_
  simp only [Sys.H, c₀, U₀_op, LinearMap.add_apply, LinearMap.comp_apply, tandem_vmul]
  rfl

lemma q₂ (t x) : p.sys.q₂ t x = p.base.q₂ t x * (pick true ⊗ₖ pick false) := rfl

section
variable [DecidableEq X.L]
local notation "E" => (1 : Matrix X.L X.L ℂ)

lemma c₀_divide (t x b) :
    divide (p.sys.c₀ t x) b = divide (p.base.c₀ t x) b * (E ⊗ₖ pick false) := by
  classical
  exact divide_mul _ _ _ (pick_repeat _) _

lemma q₀ (t x) : p.sys.q₀ t x = p.base.q₀ t x * (E ⊗ₖ pick false) :=
  p.c₀_divide t x 0

lemma t₀ (t x) : p.sys.t₀ t x = p.base.t₀ t x * (E ⊗ₖ (E ⊗ₖ pick false)) := by
  classical
  rw [Sys.t₀, Sys.t₀, funext (p.c₀_divide t x)]
  refine divide_mul _ _ (E ⊗ₖ repeatTwo) ?_ _
  rw [← Matrix.mul_kronecker_mul, pick_repeat, Matrix.one_mul, Matrix.one_kronecker_one]

lemma t₂ (t x) : p.sys.t₂ t x = p.base.t₂ t x * (E ⊗ₖ (pick true ⊗ₖ pick false)) := by
  classical
  refine divide_mul (p.base.c₂ t x) _ (repeatTwo ⊗ₖ repeatTwo) ?_ _
  rw [← Matrix.mul_kronecker_mul, pick_repeat, pick_repeat, Matrix.one_kronecker_one]

end

lemma rawQ (t) : p.sys.rawQ t =
    atom₂ (p.sys.L.op t) (p.base.U₀.op t) (p.base.q₀ t) (p.base.V₁.op t) +
    atom₂ (p.sys.L.op t) (p.base.U₁.op t) (p.base.q₁ t) (p.base.V₀.op t) +
    atom₂ (p.free.op t) (p.base.U₀.op t) (p.base.q₂ t) (p.base.V₀.op t) := by
  classical
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  simp only [Sys.rawQ, LinearMap.add_apply, atom₂_apply, q₀, q₂, U₀_op,
    ← Matrix.mulVec_mulVec, kronecker_outer, Matrix.one_mulVec, tandem_read]
  rfl

lemma rawT (t) : p.sys.rawT t =
    atom₃ (p.sys.L.op t) (p.sys.L.op t) (p.base.U₀.op t) (p.base.t₀ t) (p.base.V₁.op t) +
    atom₃ (p.sys.L.op t) (p.sys.L.op t) (p.base.U₁.op t) (p.base.t₁ t) (p.base.V₀.op t) +
    atom₃ (p.sys.L.op t) (p.free.op t) (p.base.U₀.op t) (p.base.t₂ t) (p.base.V₀.op t) := by
  classical
  refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_
  simp only [Sys.rawT, LinearMap.add_apply, atom₃_apply, t₀, t₂, U₀_op,
    ← Matrix.mulVec_mulVec, kronecker_outer, Matrix.one_mulVec, tandem_read]
  rfl

lemma U₀_top (b t z) :
    pick (I := X.U₀) b * p.sys.U₀.top t z = p.base.U₀.top t z := by
  classical
  change pick (I := X.U₀) b * (repeatTwo * p.base.U₀.top t z) = _
  rw [← Matrix.mul_assoc, pick_repeat, Matrix.one_mul]

lemma G : p.sys.G = p.base.G := by
  funext t b z
  simp only [Sys.G, c₀, Matrix.mul_assoc]
  rw [U₀_top]
  rfl

end StageSetup
end

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

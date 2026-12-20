module
public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Quaternion RealInnerProductSpace
namespace OAI.NumberTheory.BSD.C11

/-- The real model `ℍ^a`. -/
def Multi (a : ℕ) := PiLp 2 (fun _ : Fin a => ℍ)

namespace Multi
variable {a : ℕ}

instance : NormedAddCommGroup (Multi a) := inferInstanceAs (NormedAddCommGroup (PiLp 2 _))
instance : InnerProductSpace ℝ (Multi a) := inferInstanceAs (InnerProductSpace ℝ (PiLp 2 _))
instance : FiniteDimensional ℝ (Multi a) := by
  exact inferInstanceAs (FiniteDimensional ℝ (PiLp 2 (fun _ : Fin a => ℍ)))
instance : MeasurableSpace (Multi a) := borel _
instance : BorelSpace (Multi a) := ⟨rfl⟩

theorem finrank (a : ℕ) : Module.finrank ℝ (Multi a) = 4 * a := by
  exact (WithLp.linearEquiv 2 ℝ (Fin a → ℍ)).finrank_eq.trans (by
    simp [Module.finrank_pi_fintype, Nat.mul_comm, Quaternion.finrank_eq_four])

/-- Identify with a `PiLp` for coordinates. -/
def rep : Multi a ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin a => ℍ) :=
  LinearIsometryEquiv.refl _ _

instance : CoeFun (Multi a) (fun _ => Fin a → ℍ) := ⟨fun v i => rep v i⟩
def mk (f : Fin a → ℍ) : Multi a := WithLp.toLp 2 f
@[simp] theorem mk_apply (f : Fin a → ℍ) (i) : mk f i = f i := rfl
@[ext] theorem ext {x y : Multi a} (h : ∀ i, x i = y i) : x = y :=
  rep.injective (by ext i : 1; exact h i)
@[simp] theorem zero_apply (i) : (0 : Multi a) i = 0 := rfl
@[simp] theorem add_apply (x y : Multi a) (i) : (x+y) i = x i + y i := rfl
@[simp] theorem neg_apply (x : Multi a) (i) : (-x) i = -x i := rfl
@[simp] theorem sub_apply (x y : Multi a) (i) : (x-y) i = x i - y i := rfl
@[simp] theorem smul_apply (r : ℝ) (x : Multi a) (i) : (r • x) i = r • x i := rfl
theorem inner_eq (x y : Multi a) : ⟪x,y⟫ = ∑ i, ⟪x i,y i⟫ := PiLp.inner_apply _ _

/-- The right module action. -/
def rsmul (x : Multi a) (q : ℍ) : Multi a := mk (fun i => x i * q)
end Multi

@[inherit_doc Multi.rsmul] scoped infixl:73 " ⬝ᵣ " => Multi.rsmul

namespace Multi
variable {a : ℕ}

variable (x y : Multi a) (q p : ℍ) (r : ℝ)
@[simp] theorem rsmul_apply (i) : (x ⬝ᵣ q) i = x i * q := rfl
@[simp] theorem zero_rsmul : (0 : Multi a) ⬝ᵣ q = 0 := by
  ext i : 1
  simp only [zero_apply, rsmul_apply, zero_mul]
@[simp] theorem rsmul_zero : x ⬝ᵣ 0 = 0 := by
  ext i : 1
  simp only [zero_apply, rsmul_apply, mul_zero]
@[simp] theorem rsmul_one : x ⬝ᵣ 1 = x := by
  ext i : 1
  simp only [rsmul_apply, mul_one]
theorem rsmul_rsmul : x ⬝ᵣ q ⬝ᵣ p = x ⬝ᵣ (q*p) := by
  ext i : 1
  simp only [rsmul_apply, mul_assoc]
theorem add_rsmul : (x+y) ⬝ᵣ q = x ⬝ᵣ q + y ⬝ᵣ q := by
  ext i : 1
  simp only [add_apply, rsmul_apply, add_mul]
theorem rsmul_add : x ⬝ᵣ (q+p) = x ⬝ᵣ q + x ⬝ᵣ p := by
  ext i : 1
  simp only [add_apply, rsmul_apply, mul_add]
theorem smul_rsmul : (r • x) ⬝ᵣ q = r • (x ⬝ᵣ q) := by
  ext i : 1
  simp only [smul_apply, rsmul_apply, smul_mul_assoc]
theorem rsmul_smul : x ⬝ᵣ (r • q) = r • (x ⬝ᵣ q) := by
  ext i : 1
  simp only [smul_apply, rsmul_apply, mul_smul_comm]
@[simp] theorem rsmul_real : x ⬝ᵣ (r : ℍ) = r • x := by
  simpa only [rsmul_one, show r • (1 : ℍ) = (r : ℍ) by ext <;> simp]
    using rsmul_smul x 1 r
@[simp] theorem norm_rsmul : ‖x ⬝ᵣ q‖ = ‖x‖ * ‖q‖ :=
  (norm_smul (MulOpposite.op q) (rep x)).trans (mul_comm ‖q‖ ‖x‖)
theorem inner_rsmul : ⟪x ⬝ᵣ q,y ⬝ᵣ q⟫ = ⟪x,y⟫ * ‖q‖ ^ 2 := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
    ← add_rsmul]
  simp only [norm_rsmul]
  ring

/-- Right action packaged as bilinear. -/
def action : Multi a →ₗ[ℝ] ℍ →ₗ[ℝ] Multi a :=
  LinearMap.mk₂ ℝ rsmul add_rsmul (fun r x q => smul_rsmul x q r)
    rsmul_add (fun r x q => rsmul_smul x q r)
@[simp] theorem action_apply : action x q = x ⬝ᵣ q := rfl

@[fun_prop]
theorem continuous_rsmul {X : Type*} [TopologicalSpace X]
    {f : X → Multi a} {g : X → ℍ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x ⬝ᵣ g x) := by
  change Continuous (fun x => rep.symm (MulOpposite.op (g x) • rep (f x)))
  fun_prop

end Multi

/-- Isometries respecting the right module structure. -/
structure Rot (a : ℕ) where
  iso : Multi a ≃ₗᵢ[ℝ] Multi a
  comm (x : Multi a) (q : ℍ) : iso (x ⬝ᵣ q) = iso x ⬝ᵣ q

namespace Rot
variable {a : ℕ} (r s : Rot a) (x y : Multi a)

theorem iso_injective : Function.Injective (iso (a:=a)) := by
  rintro ⟨u,h⟩ ⟨v,h⟩ e; cases e; rfl

instance : FunLike (Rot a) (Multi a) (Multi a) where
  coe r := r.iso
  coe_injective := DFunLike.coe_injective.comp iso_injective

@[ext] theorem ext {r s : Rot a} (h : ∀ x, r x = s x) : r = s := DFunLike.ext _ _ h

instance : LinearIsometryClass (Rot a) ℝ (Multi a) (Multi a) where
  map_add r := map_add r.iso
  map_smulₛₗ r := map_smulₛₗ r.iso
  norm_map r := r.iso.norm_map

@[simp] theorem iso_apply : r.iso x = r x := rfl
@[simp] theorem apply_rsmul (q : ℍ) : r (x ⬝ᵣ q) = r x ⬝ᵣ q := r.comm ..

instance : Group (Rot a) where
  one := ⟨1, fun _ _ => rfl⟩
  mul r s := ⟨r.iso * s.iso, fun x q => by
    change r (s (x ⬝ᵣ q)) = r (s x) ⬝ᵣ q
    rw [apply_rsmul, apply_rsmul]⟩
  inv r := ⟨r.iso.symm, fun x q => r.iso.injective (by
    rw [r.comm, r.iso.apply_symm_apply, r.iso.apply_symm_apply])⟩
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  mul_assoc _ _ _ := ext fun _ => rfl
  inv_mul_cancel r := ext fun x => r.iso.symm_apply_apply x

@[simp] theorem one_apply : (1 : Rot a) x = x := rfl
@[simp] theorem mul_apply : (r*s) x = r (s x) := rfl
@[simp] theorem inv_apply_apply : r⁻¹ (r x) = x := r.iso.symm_apply_apply x
@[simp] theorem apply_inv_apply : r (r⁻¹ x) = x := r.iso.apply_symm_apply x

def op : Multi a →L[ℝ] Multi a := r.iso.toLinearIsometry.toContinuousLinearMap
@[simp] theorem op_apply : r.op x = r x := rfl

theorem op_injective : Function.Injective (op (a:=a)) :=
  fun _ _ h => ext fun x => DFunLike.congr_fun h x
instance : MetricSpace (Rot a) := MetricSpace.induced op op_injective inferInstance
theorem op_isometry : Isometry (op (a:=a)) := fun _ _ => rfl
theorem dist_eq : dist r s = ‖r.op - s.op‖ := dist_eq_norm r.op s.op

theorem dist_apply_le : dist (r x) (s x) ≤ dist r s * ‖x‖ := by
  rw [dist_eq, dist_eq_norm]
  exact (r.op - s.op).le_opNorm x

theorem dist_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, dist (r x) (s x) ≤ c * ‖x‖) : dist r s ≤ c := by
  rw [dist_eq]
  exact (r.op - s.op).opNorm_le_bound hc fun x => by
    change ‖r x - s x‖ ≤ _
    rw [← dist_eq_norm]
    exact h x

instance : IsIsometricSMul (Rot a) (Rot a) := by
  have h (r s t : Rot a) : dist (r*s) (r*t) ≤ dist s t := by
    apply dist_le _ _ dist_nonneg
    intro x
    have e : dist (r (s x)) (r (t x)) = dist (s x) (t x) := r.iso.isometry.dist_eq _ _
    rw [mul_apply, mul_apply, e]
    exact dist_apply_le ..
  exact ⟨fun r => isometry_iff_dist_eq.mpr fun s t =>
    le_antisymm (h r s t) (by
      change dist s t ≤ dist (r*s) (r*t)
      simpa using h r⁻¹ (r*s) (r*t))⟩

instance : IsIsometricSMul (Rot a)ᵐᵒᵖ (Rot a) := by
  have h (r s t : Rot a) : dist (r*t) (s*t) ≤ dist r s := by
    apply dist_le _ _ dist_nonneg
    intro x
    rw [mul_apply, mul_apply]
    simpa using dist_apply_le r s (t x)
  exact ⟨fun t => isometry_iff_dist_eq.mpr fun r s =>
    le_antisymm (h r s t.unop) (by
      change dist r s ≤ dist (r*t.unop) (s*t.unop)
      simpa using h (r*t.unop) (s*t.unop) t.unop⁻¹)⟩

instance : IsTopologicalGroup (Rot a) where
  continuous_inv := isometry_inv.continuous
  continuous_mul := op_isometry.isEmbedding.continuous_iff.mpr (by
    change Continuous (fun x : Rot a × Rot a => x.1.op.comp x.2.op)
    have : Continuous (op (a:=a)) := op_isometry.continuous
    fun_prop)

theorem range_op : Set.range (op (a:=a)) = {f |
    (∀ x, ‖f x‖ = ‖x‖) ∧ (∀ x (q : ℍ), f (x ⬝ᵣ q) = f x ⬝ᵣ q)} := by
  ext f
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨fun x => r.iso.norm_map x, r.comm⟩
  · rintro ⟨h,hq⟩
    let i : Multi a →ₗᵢ[ℝ] Multi a := ⟨f.toLinearMap, h⟩
    let e : Multi a ≃ₗ[ℝ] Multi a := LinearEquiv.ofBijective i.toLinearMap
      ⟨i.injective, LinearMap.surjective_of_injective i.injective⟩
    exact ⟨⟨⟨e, h⟩, hq⟩, rfl⟩

instance : CompactSpace (Rot a) := by
  constructor
  rw [op_isometry.isEmbedding.isCompact_iff, Set.image_univ, range_op]
  apply (isCompact_closedBall (0 : Multi a →L[ℝ] Multi a) 1).of_isClosed_subset
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  · rintro f ⟨h,_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact f.opNorm_le_bound zero_le_one fun x => by rw [h, one_mul]

instance : MeasurableSpace (Rot a) := borel _
instance : BorelSpace (Rot a) := ⟨rfl⟩

instance : ContinuousEval (Rot a) (Multi a) (Multi a) where
  continuous_eval := by
    change Continuous (fun x : Rot a × Multi a => x.1.op x.2)
    exact (op_isometry.continuous.comp continuous_fst).clm_apply continuous_snd

end Rot
end OAI.NumberTheory.BSD.C11

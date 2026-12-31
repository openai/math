module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Digit.PPower
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# The integral digit module D_A
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]

/-- Extension of scalars of a digit group. -/
def DA (D : Type) [AddCommGroup D] := (AinfC p) ⊗[ℤ] D

namespace DA

variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]

instance : AddCommGroup (DA p D) := by unfold DA; infer_instance
instance : Module (AinfC p) (DA p D) := (inferInstance : Module (AinfC p) ((AinfC p) ⊗[ℤ] D))

variable (D) in
/-- Explicit equivalence to the tensor product. -/
def tensorEquiv : DA p D ≃ₗ[AinfC p] (AinfC p) ⊗[ℤ] D := LinearEquiv.refl _ _

/-- The generators. -/
def ι : D →+ DA p D :=
  (TensorProduct.mk ℤ (AinfC p) D 1).toAddMonoidHom

lemma tensorEquiv_ι (d : D) : tensorEquiv p D (ι p d) = (1 : AinfC p) ⊗ₜ[ℤ] d := rfl

/-- Extend an additive map to D_A. -/
def extend (f : D →+ M) : DA p D →ₗ[AinfC p] M :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton (AinfC p) _ f.toIntLinearMap)

@[simp]
lemma extend_ι (f : D →+ M) (d : D) : extend p f (ι p d) = f d := by
  change (1 : AinfC p) • f d = f d
  rw [one_smul]

variable {p} in
@[elab_as_elim]
lemma induction_on {motive : DA p D → Prop} (x : DA p D)
    (smul : ∀ (a : AinfC p) (d : D), motive (a • ι p d))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  suffices motive ((tensorEquiv p D).symm (tensorEquiv p D x)) by simpa
  induction tensorEquiv p D x using TensorProduct.inductionOn with
  | tmul a d =>
    have he : (tensorEquiv p D).symm (a ⊗ₜ[ℤ] d) = a • ι p d := by
      apply (tensorEquiv p D).injective
      rw [LinearEquiv.apply_symm_apply, map_smul, tensorEquiv_ι, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [he]
    exact smul a d
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

variable {p} in
lemma ext {f g : DA p D →ₗ[AinfC p] M} (h : ∀ d, f (ι p d) = g (ι p d)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using DA.induction_on with
  | smul => rw [map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Induced map. -/
def map (f : D →+ E) : DA p D →ₗ[AinfC p] DA p E :=
  extend p ((ι p).comp f)

@[simp]
lemma map_ι (f : D →+ E) (d : D) : map p f (ι p d) = ι p (f d) := extend_ι p _ _

lemma map_id : map p (AddMonoidHom.id D) = LinearMap.id :=
  ext fun d => map_ι p _ d

lemma map_comp (f : E →+ F) (g : D →+ E) : map p (f.comp g) = (map p f).comp (map p g) :=
  ext fun d => by rw [map_ι, LinearMap.comp_apply, map_ι, map_ι]; rfl

/-- Induced equivalence. -/
def equiv (e : D ≃+ E) : DA p D ≃ₗ[AinfC p] DA p E :=
  LinearEquiv.ofLinearMap (map p e) (map p e.symm)
    (ext fun d => by simp) (ext fun d => by simp)

@[simp] lemma equiv_ι (e : D ≃+ E) (d : D) :
    equiv p e (ι p d) = ι p (e d) := map_ι p (e : D →+ E) d

lemma equiv_symm (e : D ≃+ E) : (equiv p e).symm = equiv p e.symm := rfl

lemma span_range_ι : Submodule.span (AinfC p) (Set.range (ι p : D →+ DA p D)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  induction x using DA.induction_on with
  | smul a d => exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self d))
  | add x y hx hy => exact Submodule.add_mem _ hx hy

instance [Finite D] : Module.Finite (AinfC p) (DA p D) := by
  constructor
  exact Submodule.fg_def.mpr ⟨_, Set.finite_range _, span_range_ι p⟩

lemma nsmul_eq_zero {n : ℕ} (h : ∀ d : D, n • d = 0) (x : DA p D) : n • x = 0 := by
  induction x using DA.induction_on with
  | smul a d => rw [smul_comm, ← map_nsmul, h, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

instance [PPower p D] : PPower p (DA p D) := by
  obtain ⟨n, h⟩ := PPower.exists_kill (p := p) (D := D)
  exact ⟨n, nsmul_eq_zero p h⟩

end DA

end OAI.NumberTheory.Langlands.Digit

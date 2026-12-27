module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Smooth

/-! # Involutions, smooth vectors and traces -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation TensorProduct

variable {G : Type} [Group G]

/-- Symmetric or alternating. -/
inductive Mode | sym | alt

def sign (s : Mode) : ℚ :=
  match s with
  | .sym => 1
  | .alt => -1

def split (s : Mode) (x y : ℂ) : ℂ := (x + sign s * y) / 2

lemma split_sub (x y : ℂ) : split .sym x y - split .alt x y = y := by
  simp [split,sign]
  ring

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

lemma trace_half (s : Mode) (V : Rho G) (g : G)
    (R T : Module.End ℂ E) (i : V →ₗ[ℂ] E) (p : E →ₗ[ℂ] V)
    (hpi : ∀ x, p (i x) = x) (hc : ∀ x, p (R x) = V.ρ g (p x))
    (he : ∀ x, i (p x) = (2 : ℂ)⁻¹ • (x + (sign s : ℂ) • T x)) :
    V.char g = split s (LinearMap.trace ℂ _ R) (LinearMap.trace ℂ _ (T * R)) := by
  have e₁ : (p ∘ₗ R) ∘ₗ i = V.ρ g := by
    ext x; rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, hpi]
  have e₂ : i ∘ₗ p ∘ₗ R = (2 : ℂ)⁻¹ • (R + (sign s : ℂ) • (T * R)) :=
    LinearMap.ext fun _ => he _
  change LinearMap.trace ℂ _ (V.ρ g) = _
  rw [← e₁, LinearMap.trace_comp_comm', e₂, map_smul, map_add, map_smul, split,
    div_eq_inv_mul]
  rfl

end

def Slice (s : Mode) (V W : Rho G) (T : Module.End ℂ W) : Prop :=
  ∃ (i : V.ρ →ᵣ W.ρ) (p : W.ρ →ᵣ V.ρ),
    (∀ x, p (i x) = x) ∧
    (∀ x, i (p x) = (2 : ℂ)⁻¹ • (x + (sign s : ℂ) • T x))

namespace Slice

variable {s : Mode} {V W : Rho G} {T : Module.End ℂ W} (h : Slice s V W T)
include h

lemma dim_le : V.dim ≤ W.dim := by
  obtain ⟨i,p,hip,_⟩ := h
  exact i.toLinearMap.finrank_le_finrank_of_injective (Function.LeftInverse.injective hip)

lemma char (g : G) : V.char g = split s (W.char g) (LinearMap.trace ℂ _ (T * W.ρ g)) := by
  obtain ⟨i,p,hip,he⟩ := h
  exact trace_half s V g (W.ρ g) T i.toLinearMap p.toLinearMap hip (p.comm g) he

lemma twist (χ : G →* ℂ) : Slice s (V.twist χ) (W.twist χ) T := by
  obtain ⟨i,p,hip,he⟩ := h
  refine ⟨.ofLinearMap i.toLinearMap ?_, .ofLinearMap p.toLinearMap ?_, hip, he⟩
  · intro g x
    change i (χ g • V.ρ g x) = χ g • W.ρ g (i x)
    rw [map_smul,i.comm]
  · intro g x
    change p (χ g • W.ρ g x) = χ g • V.ρ g (p x)
    rw [map_smul,p.comm]

variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma silk_trace {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (g : G) (R U : Module.End ℂ E) (e : E ≃ₗ[ℂ] silk W)
    (hc : ∀ x, e (R x) = (silk W).ρ g (e x))
    (ht : ∀ x, (e (U x)).1 = T (e x).1) :
    (silk V).char g = split s (LinearMap.trace ℂ _ R) (LinearMap.trace ℂ _ (U * R)) := by
  obtain ⟨i,p,hip,he⟩ := h
  refine trace_half _ _ _ _ _
    (e.symm.toLinearMap ∘ₗ (silk_map i).toLinearMap)
    ((silk_map p).toLinearMap ∘ₗ e.toLinearMap) ?_ ?_ ?_
  · intro x
    change silk_map p (e (e.symm (silk_map i x))) = x
    rw [e.apply_symm_apply]
    exact Subtype.ext (hip x.1)
  · intro x
    change silk_map p (e (R x)) = _
    rw [hc,(silk_map p).comm]
    rfl
  · intro x
    apply e.injective
    change e (e.symm (silk_map i (silk_map p (e x)))) = _
    rw [e.apply_symm_apply,map_smul,map_add,map_smul]
    apply Subtype.ext
    change i (p (e x).1) = _ • (_ + _ • (e (U x)).1)
    rw [he,ht]

end Slice


variable (W : Rho G)

abbrev swap : Module.End ℂ (W.tprod W) := (TensorProduct.comm ℂ W W).toLinearMap

lemma swap_comm (g : G) (x : W ⊗[ℂ] W) :
    swap W ((W.tprod W).ρ g x) = (W.tprod W).ρ g (swap W x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, h₁,h₂]
  | tmul x y => rfl

variable (s : Mode)

def halfSub : Subrepresentation (W.tprod W).ρ where
  toSubmodule := {
    carrier := {x | swap W x = (sign s : ℂ) • x}
    zero_mem' := (map_zero _).trans (smul_zero _).symm
    add_mem' := fun hx hy => by
      simp only [_root_.Set.mem_ofPred] at *
      rw [map_add,hx,hy,smul_add]
    smul_mem' := fun c _ h => by
      simp only [_root_.Set.mem_ofPred] at *
      rw [map_smul,h,smul_comm] }
  apply_mem_toSubmodule := fun g x hx => by
    change swap W _ = (sign s : ℂ) • _
    rw [swap_comm,show swap W x = _ from hx,map_smul]

/-- Symmetric or alternating square. -/
def half := (W.tprod W).sub (halfSub W s)


lemma half_slice : Slice s (half W s) (W.tprod W) (swap W) := by
  have sqs : (sign s : ℂ) * (sign s : ℂ) = 1 := by cases s <;> simp [sign]
  let P := (2 : ℂ)⁻¹ • (1 + (sign s : ℂ) • swap W)
  have hp (x) : P x = (2 : ℂ)⁻¹ • (x + (sign s : ℂ) • swap W x) := rfl
  have mem (x) : P x ∈ (halfSub W s).toSubmodule := by
    change swap W (P x) = _
    have sq : swap W (swap W x) = x := TensorProduct.comm_comm ℂ W W x
    rw [hp,map_smul,map_add,map_smul,sq, smul_comm (sign s : ℂ) (2 : ℂ)⁻¹,
      smul_add (sign s : ℂ),smul_smul,sqs,one_smul,add_comm]
  refine ⟨(halfSub W s).subtype,
    .ofLinearMap (P.codRestrict _ mem) ?_, ?_, hp⟩
  · intro g x
    apply Subtype.ext
    change P ((W.tprod W).ρ g x) = (W.tprod W).ρ g (P x)
    rw [hp,hp,map_smul,map_add,map_smul,swap_comm]

  · intro x
    apply Subtype.ext
    change P x.1 = x.1
    rw [hp,show swap W x.1 = _ from x.2,smul_smul,sqs,one_smul,
      ← two_smul ℂ,smul_smul,inv_mul_cancel₀ (by simp),one_smul]

lemma swap_trace (g : G) :
    LinearMap.trace ℂ _ (swap W * (W.tprod W).ρ g) = W.char (g^2) := by
  let b := Module.finBasis ℂ W
  change LinearMap.trace ℂ (W ⊗[ℂ] W) _ = LinearMap.trace ℂ _ (W.ρ (g^2))
  rw [sq, map_mul W.ρ, LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct b),
    LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul b]
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, LinearMap.toMatrix_apply,
    Module.Basis.tensorProduct_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (swap W * (W.tprod W).ρ g) (b i ⊗ₜ[ℂ] b j) =
      W.ρ g (b j) ⊗ₜ[ℂ] W.ρ g (b i) := rfl
  rw [e,Module.Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm]

lemma half_char (g : G) :
    (half W s).char g = split s (W.char g * W.char g) (W.char (g^2)) := by
  rw [(half_slice W s).char,Rho.char_tprod,swap_trace]

lemma half_dim : (half W s).dim ≤ W.dim * W.dim := by
  simpa using (half_slice W s).dim_le

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

module

import OAI.NumberTheory.Transcendence.Groups.VecDescent
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.SeedBound

/-!
# Transversality survives field motion

Extracting covariant derivatives along linear functionals; compare e.g.
OAI.NumberTheory.Transcendence.Schanuel.JetBound.Flutter `nabla_mem_vecSpanJet`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

section

variable {F K n i : Type} [Field F] [Field K] [Fintype n] [Fintype i]

lemma all_columns [Algebra F K] (S : Submodule F (n → F)) (x : n → K)
    (h : ∀ l : K →ₗ[F] F, l ∘ x ∈ S) :
    x ∈ vecSpan (algebraMap F K) S := by
  rw [← dotPerp_dotPerp S,vecSpan_dotPerp]
  suffices g : vecSpan (algebraMap F K) (dotPerp S) ≤ dotPerp (Submodule.span K {x}) from
    mem_dotPerp.mpr fun y hy => (dotProduct_comm ..).trans
      (mem_dotPerp.mp (g hy) x (Submodule.subset_span rfl))
  rw [vecSpan_le_iff]
  intro y hy
  have : (algebraMap F K ∘ y) ⬝ᵥ x = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff F _).mp fun l => ?_
    simpa [dotProduct, ← Algebra.smul_def] using mem_dotPerp.mp hy _ (h l)
  rw [mem_dotPerp]
  intro z hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact (dotProduct_smul _ _ _).trans ((congrArg (a • ·) this).trans (smul_zero _))

variable [CharZero F] [CharZero K]

lemma extract [Algebra F K] (l : K →ₗ[F] F) (D : Derivation ℚ K K)
    (x : i → F) (ω : i → Matrix n n F) (v : n → F) :
    l ∘ covK (withForm (algebraMap F K ∘ x)
      (fun j => (ω j).map (algebraMap F K))) D (algebraMap F K ∘ v) =
    covK (withForm x ω) (l.compDer (D.compAlgebraMap F)) v := by
  ext
  simp only [covK,cov_apply,mulVec,dotProduct,withForm,Matrix.sum_apply,Pi.add_apply,
    Matrix.smul_apply, Function.comp_apply, Matrix.map_apply, smul_eq_mul,
    Finset.sum_mul,_root_.map_add,map_sum]
  have eq (z : K) (a : F) : l (z * algebraMap F K a) = l z * a := by
    rw [mul_comm, ← Algebra.smul_def,_root_.map_smul,smul_eq_mul,mul_comm]
  simp only [eq]
  rfl

lemma float_form (f : F →+* K) (x : i → F) (ω : i → Matrix n n F)
    (S : ModuleFlag F n) (anti : Antitone S)
    (h : ∀ d, S.Griff (covK (withForm x ω) d))
    (D : Derivation ℚ K K) :
    (S.vecScale f).Griff
      (covK (withForm (f ∘ x) (fun j => (ω j).map f)) D) := by
  let := f.toAlgebra
  intro p z hz
  change _ ∈ vecSpan (algebraMap F K) (S _)
  change z ∈ vecSpan (algebraMap F K) (S p) at hz
  rw [vecSpan_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    apply all_columns
    intro l
    rw [show f = algebraMap F K from rfl,extract]
    exact h _ p v hv
  | zero => rw [_root_.map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [_root_.map_add]; exact Submodule.add_mem _ h1 h2
  | smul a z hz ih =>
    rw [covK,cov_smul]
    rw [← vecSpan_eq_span] at hz
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih)
      (Submodule.smul_mem _ _ (vecSpan_mono _ (anti (by omega)) hz))

end

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet

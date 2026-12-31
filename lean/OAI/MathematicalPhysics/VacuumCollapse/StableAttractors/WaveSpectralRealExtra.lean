module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm.WaveSpectralFredholmDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm -- internal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Real forms

Kernel/index bookkeeping for a real Fredholm problem and its
complexification; main theorem `Reality.fredholm_real`.
If the complex operator is Fredholm, restricting it between the
real subspaces preserves Fredholmness and index. Proof: taking the
direct sum of two copies gives essentially the complex problem
with scalars restricted to ℝ.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Function ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {i : ℤ}

theorem Fredholm.restrictScalars {A : E →L[ℂ] F} (h : Fredholm A i) :
    Fredholm (A.restrictScalars ℝ) (2 * i) := /-impl-/ by
  have := h.finite_ker
  have := h.finite_quot
  have h₁ : FiniteDimensional ℝ A.ker := FiniteDimensional.trans ℝ ℂ _
  have h₂ : FiniteDimensional ℝ (F ⧸ A.range) := FiniteDimensional.trans ℝ ℂ _
  refine ⟨h.closed, h₁, h₂, ?_⟩
  change (Module.finrank ℝ A.ker : ℤ) - Module.finrank ℝ (F ⧸ A.range) = 2 * i
  rw [finrank_real_of_complex, finrank_real_of_complex]
  have := h.index
  omega

lemma Fredholm.of_double {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (A : U →L[ℝ] V)
    (h : Fredholm (A.prodMap A) (2 * i)) : Fredholm A i := /-impl-/ by
  let B := A.prodMap A
  have he : Set.range A = (inl ℝ V V) ⁻¹' Set.range B := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), Prod.ext rfl (map_zero A)⟩
    · rintro ⟨p, hp⟩
      exact ⟨p.1, congrArg Prod.fst hp⟩
  let f : B.ker →ₗ[ℝ] A.ker := (LinearMap.fst ℝ U U).restrict
    (fun _ hp => congrArg Prod.fst hp)
  have hf : Surjective f := by
    rintro ⟨x, hx⟩
    exact ⟨⟨(x, 0), Prod.ext hx (map_zero A)⟩, rfl⟩
  let g := B.range.mapQ A.range (LinearMap.fst ℝ V V)
    (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  have hg : Surjective g := by
    intro y
    obtain ⟨v, rfl⟩ := A.range.mkQ_surjective y
    exact ⟨B.range.mkQ (v, 0), rfl⟩
  have : FiniteDimensional ℝ B.ker := h.finite_ker
  have : FiniteDimensional ℝ ((V × V) ⧸ B.range) := h.finite_quot
  obtain ⟨k, hk⟩ : ∃ k, Fredholm A k :=
    ⟨_, he.symm ▸ h.closed.preimage (inl ℝ V V).continuous,
      FiniteDimensional.of_surjective f hf, FiniteDimensional.of_surjective g hg, rfl⟩
  have e := (hk.prodMap hk).index.symm.trans h.index
  exact (show k = i by omega) ▸ hk

namespace Reality
variable (R : Reality E) (S : Reality F)

def join : (R.real × R.real) →L[ℝ] E :=
  R.real.subtypeL.coprod (Complex.I • R.real.subtypeL)

def parts : E →L[ℝ] (R.real × R.real) :=
  R.re.prod R.im

lemma join_parts (x : E) : R.join (R.parts x) = x := R.re_add_I_im x

lemma re_I (x : R.real) : R.re (Complex.I • (x : E)) = 0 := by
  apply Subtype.ext
  rw [coe_re, map_smulₛₗ, R.mem_real.mp x.property, Complex.conj_I, neg_smul,
    add_neg_cancel, smul_zero]
  rfl

lemma parts_join (x : R.real × R.real) : R.parts (R.join x) = x := by
  apply Prod.ext
  · change R.re ((x.1 : E) + Complex.I • (x.2 : E)) = _
    rw [map_add, re_I, add_zero, re_coe]
  · change R.re (-Complex.I • ((x.1 : E) + Complex.I • (x.2 : E))) = _
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
      map_add, map_neg, re_I, neg_zero, zero_add, re_coe]

lemma join_bijective : Bijective R.join :=
  ⟨(show LeftInverse R.parts R.join from R.parts_join).injective,
    fun x => ⟨_, R.join_parts x⟩⟩

lemma parts_bijective : Bijective R.parts :=
  ⟨(show LeftInverse R.join R.parts from R.join_parts).injective,
    fun x => ⟨_, R.parts_join x⟩⟩

theorem fredholm_real [CompleteSpace E] [CompleteSpace F] (A : E →L[ℂ] F)
    {B : R.real →L[ℝ] S.real} (h : ∀ x : R.real, (B x : F) = A x)
    (hF : Fredholm A i) : Fredholm B i := /-impl-/ by
  have he : S.parts.comp ((A.restrictScalars ℝ).comp R.join) = B.prodMap B := by
    refine ext fun p => S.join_bijective.1 ?_
    rw [ContinuousLinearMap.comp_apply, join_parts]
    change A ((p.1 : E) + Complex.I • (p.2 : E)) = _
    rw [map_add, map_smul, ← h, ← h]
    rfl
  have h2 := (Fredholm.of_bijective S.parts_bijective).comp
    (hF.restrictScalars.comp (Fredholm.of_bijective R.join_bijective))
  rw [he, add_zero, zero_add] at h2
  exact Fredholm.of_double B h2

theorem fredholm_restrict [CompleteSpace E] [CompleteSpace F] (A : E →L[ℂ] F)
    (h : ∀ x, A (R.conj x) = S.conj (A x)) (hF : Fredholm A i) :
    Fredholm (R.restrict S A h) i := /-impl-/ by
  exact R.fredholm_real S A (fun _ => rfl) hF

end Reality

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

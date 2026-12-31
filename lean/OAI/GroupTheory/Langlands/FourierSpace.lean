module

public import OAI.GroupTheory.Langlands.FourierTrig

/-!
# Continuous functions with constrained mode support
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.GroupTheory.Langlands

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (s : Set (UDual G))

/-- Continuous functions with Fourier support in `s`. -/
def fourierSpace : Submodule ℂ C(G, ℂ) where
  carrier := {f | ∀ X, X ∉ s → X.fourierCLM f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg X hX := by rw [map_add, hf X hX, hg X hX, add_zero]
  smul_mem' c _ hf X hX := by rw [map_smul, hf X hX, smul_zero]

lemma mem_fourierSpace {f : C(G, ℂ)} :
    f ∈ fourierSpace s ↔ ∀ X : UDual G, X ∉ s → X.fourier f = 0 := Iff.rfl

variable {s}

lemma mul_right_mem_fourierSpace {f : C(G, ℂ)} (hf : f ∈ fourierSpace s) (a : G) :
    (⟨fun g => f (g * a), by fun_prop⟩ : C(G, ℂ)) ∈ fourierSpace s := by
  refine (mem_fourierSpace _).mpr (fun X hX => ?_)
  change X.fourier (fun g => f (g * a)) = 0
  rw [X.fourier_mul_right (integrable_haarProb_continuous f.continuous),
    (mem_fourierSpace _).mp hf X hX, mul_zero]

lemma fourierSpace_mono {t : Set (UDual G)} (h : s ⊆ t) :
    fourierSpace s ≤ fourierSpace t :=
  fun _ hf X hX => hf X (mt (@h _) hX)

lemma exists_fourierSpace {f : C(G, ℂ)} (hf : f ∈ trig G) :
    ∃ s : Set (UDual G), s.Finite ∧ f ∈ fourierSpace s :=
  ⟨_, finite_fourier_support hf, (mem_fourierSpace _).mpr fun _ h => not_ne_iff.mp h⟩

variable [T2Space G]

lemma finiteDimensional_fourierSpace (hs : s.Finite) :
    FiniteDimensional ℂ (fourierSpace s) := by
  let := hs.fintype
  let T : fourierSpace s →ₗ[ℂ] ((X : s) → X.val.Mat) := LinearMap.pi fun X =>
    X.val.fourierCLM.toLinearMap.comp (fourierSpace s).subtype
  refine FiniteDimensional.of_injective T fun f g he => ?_
  apply Subtype.ext
  apply ext_of_fourier
  intro X
  by_cases hX : X ∈ s
  · exact congrFun he (⟨X, hX⟩ : s)
  · exact (f.property X hX).trans (g.property X hX).symm

end OAI.GroupTheory.Langlands

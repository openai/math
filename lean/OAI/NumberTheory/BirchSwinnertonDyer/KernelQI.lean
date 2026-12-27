module
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Acyclic kernel/cokernel criterion

If both kernel and cokernel of a map of complexes are acyclic then the
map is a quasi-isomorphism.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits HomologicalComplex

variable {C ι : Type*} [Category C] [Abelian C] {c : ComplexShape ι}

namespace CategoryTheory.ShortComplex.ShortExact
open _root_.CategoryTheory.ShortComplex _root_.CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex (HomologicalComplex C c)} (h : S.ShortExact)
include h

lemma mono_Hf (i : ι) (h₁ : ∀ j, c.Rel j i → S.X₃.ExactAt j) :
    Mono (HomologicalComplex.homologyMap S.f i) := by
  by_cases! h' : ∃ j, c.Rel j i
  · obtain ⟨j, hj⟩ := h'
    exact (h.homology_exact₁ j i hj).mono_g ((h₁ j hj).isZero_homology.eq_of_src ..)
  · have := h.mono_f
    exact mono_homologyMap_of_mono_of_not_rel S.f i h'

lemma epi_Hf (i : ι) (h₀ : S.X₃.ExactAt i) :
    Epi (HomologicalComplex.homologyMap S.f i) :=
  (h.homology_exact₂ i).epi_f (h₀.isZero_homology.eq_of_tgt ..)

lemma mono_Hg (i : ι) (h₀ : S.X₁.ExactAt i) :
    Mono (HomologicalComplex.homologyMap S.g i) :=
  (h.homology_exact₂ i).mono_g (h₀.isZero_homology.eq_of_src ..)

lemma epi_Hg (i : ι) (h₁ : ∀ j, c.Rel i j → S.X₁.ExactAt j) :
    Epi (HomologicalComplex.homologyMap S.g i) := by
  by_cases! h' : ∃ j, c.Rel i j
  · obtain ⟨j, hj⟩ := h'
    exact (h.homology_exact₃ i j hj).epi_f ((h₁ j hj).isZero_homology.eq_of_tgt ..)
  · have := h.epi_g
    exact epi_homologyMap_of_epi_of_not_rel S.g i h'

lemma quasiIsoAt_f (i : ι) (h₀ : S.X₃.ExactAt i) (h₁ : ∀ j, c.Rel j i → S.X₃.ExactAt j) :
    QuasiIsoAt S.f i := by
  have := h.mono_Hf i h₁
  have := h.epi_Hf i h₀
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_mono_of_epi _

lemma quasiIsoAt_g (i : ι) (h₀ : S.X₁.ExactAt i) (h₁ : ∀ j, c.Rel i j → S.X₁.ExactAt j) :
    QuasiIsoAt S.g i := by
  have := h.mono_Hg i h₀
  have := h.epi_Hg i h₁
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_mono_of_epi _

lemma quasiIso_f_of_acyclic (h' : S.X₃.Acyclic) : _root_.QuasiIso S.f :=
  ⟨fun i ↦ h.quasiIsoAt_f i (h' i) (fun j _ ↦ h' j)⟩

lemma quasiIso_g_of_acyclic (h' : S.X₁.Acyclic) : _root_.QuasiIso S.g :=
  ⟨fun i ↦ h.quasiIsoAt_g i (h' i) (fun j _ ↦ h' j)⟩

end CategoryTheory.ShortComplex.ShortExact

namespace HomologicalComplex

variable {X Y : HomologicalComplex C c} (f : X ⟶ Y)

/-- Criterion for quasi-isomorphism at a single index.
In the cohomological convention, this needs kernel acyclic in degrees
`i` and `i+1`, cokernel in degrees `i` and `i-1`. -/
lemma quasiIsoAt_of_kernel_cokernel (i : ι)
    (hker : (kernel f).ExactAt i) (hcoker : (cokernel f).ExactAt i)
    (hker' : ∀ j, c.Rel i j → (kernel f).ExactAt j)
    (hcoker' : ∀ j, c.Rel j i → (cokernel f).ExactAt j) :
    QuasiIsoAt f i := by
  have h : (ShortComplex.mk _ _ (cokernel.condition (kernel.ι f))).ShortExact :=
    .mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      (inferInstanceAs (Mono (kernel.ι f)))
      (inferInstanceAs (Epi (cokernel.π (kernel.ι f))))
  have k : (ShortComplex.mk _ _ (kernel.condition (cokernel.π f))).ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
      (inferInstanceAs (Mono (kernel.ι (cokernel.π f))))
      (inferInstanceAs (Epi (cokernel.π f)))
  have h₁ : QuasiIsoAt (Abelian.coimage.π f) i := h.quasiIsoAt_g i hker hker'
  have h₂ : QuasiIsoAt (Abelian.image.ι f) i := k.quasiIsoAt_f i hcoker hcoker'
  rw [← Abelian.coimage_image_factorisation f]
  infer_instance

lemma quasiIso_of_kernel_cokernel (hker : (kernel f).Acyclic)
    (hcoker : (cokernel f).Acyclic) : QuasiIso f :=
  ⟨fun _ ↦ quasiIsoAt_of_kernel_cokernel _ _ (hker _) (hcoker _)
    (fun j _ ↦ hker j) (fun j _ ↦ hcoker j)⟩

end HomologicalComplex

end OAI.NumberTheory.BirchSwinnertonDyer

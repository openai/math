module

public import OAI.NumberTheory.Langlands.AG.ExactBasic

/-!
# Exact pairs, convenience API
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory.Category

variable {C : Type*} [Category* C]
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

section
variable [HasZeroMorphisms C]
  {D : Type*} [Category* D] [HasZeroMorphisms D]

theorem ExactPair.map (h : ExactPair f g) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ExactPair (F.map f) (F.map g) :=
  ExactPair.of (h.exact.map F)

theorem SEPair.map (h : SEPair f g) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    SEPair (F.map f) (F.map g) :=
  SEPair.of (h.shortExact.map_of_exact F)

variable {X' Y' Z' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

theorem ExactPair.of_iso (h : ExactPair f g)
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (hf : a.hom ≫ f' = f ≫ b.hom) (hg : b.hom ≫ g' = g ≫ c.hom) :
    ExactPair f' g' := by
  have z : f' ≫ g' = 0 := by
    rw [← cancel_epi a.hom, ← assoc, hf, assoc, hg, ← assoc, h.zero, zero_comp, comp_zero]
  exact ⟨z, ShortComplex.exact_of_iso (ShortComplex.isoMk a b c hf hg) h.exact⟩

theorem SEPair.of_iso (h : SEPair f g)
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (hf : a.hom ≫ f' = f ≫ b.hom) (hg : b.hom ≫ g' = g ≫ c.hom) :
    SEPair f' g' :=
  let u := h.toExactPair.of_iso a b c hf hg
  SEPair.of (S := u.sc) (ShortComplex.shortExact_of_iso (ShortComplex.isoMk a b c hf hg)
    h.shortExact)

end

section
variable [Preadditive C]

theorem ExactPair.mono (h : ExactPair f g) (z : f = 0) : Mono g := h.exact.mono_g z
theorem ExactPair.epi (h : ExactPair f g) (z : g = 0) : Epi f := h.exact.epi_f z

theorem ExactPair.mono' (h : ExactPair f g) (z : IsZero X) : Mono g := h.mono (z.eq_of_src _ _)
theorem ExactPair.epi' (h : ExactPair f g) (z : IsZero Z) : Epi f := h.epi (z.eq_of_tgt _ _)

theorem ExactPair.isZero (h : ExactPair f g) (l : IsZero X) (r : IsZero Z) : IsZero Y :=
  h.exact.isZero_of_both_isZero l r

variable [Balanced C] {A : C}

/-- Descend through the epimorphism of an exact pair. -/
def ExactPair.desc (h : ExactPair f g) [e : Epi g] (k : Y ⟶ A) (z : f ≫ k = 0) : Z ⟶ A :=
  @ShortComplex.Exact.desc C _ _ h.sc _ h.exact A k z e

@[reassoc]
theorem ExactPair.g_desc (h : ExactPair f g) [e : Epi g] (k : Y ⟶ A) (z : f ≫ k = 0) :
    g ≫ h.desc k z = k :=
  @ShortComplex.Exact.g_desc C _ _ h.sc _ h.exact A k z e

/-- Lift through the monomorphism of an exact pair. -/
def ExactPair.lift (h : ExactPair f g) [m : Mono f] (k : A ⟶ Y) (z : k ≫ g = 0) : A ⟶ X :=
  @ShortComplex.Exact.lift C _ _ h.sc _ h.exact A k z m

@[reassoc]
theorem ExactPair.lift_f (h : ExactPair f g) [m : Mono f] (k : A ⟶ Y) (z : k ≫ g = 0) :
    h.lift k z ≫ f = k :=
  @ShortComplex.Exact.lift_f C _ _ h.sc _ h.exact A k z m
end

section
variable [Abelian C]

theorem ExactPair.kernel (g : Y ⟶ Z) : ExactPair (kernel.ι g) g :=
  ExactPair.of (ShortComplex.kernelSequence_exact g)

theorem ExactPair.cokernel (f : X ⟶ Y) : ExactPair f (cokernel.π f) :=
  ExactPair.of (ShortComplex.cokernelSequence_exact f)

theorem SEPair.kernel (g : Y ⟶ Z) [Epi g] : SEPair (kernel.ι g) g :=
  ⟨ExactPair.kernel _, inferInstance, inferInstance⟩

theorem SEPair.cokernel (f : X ⟶ Y) [Mono f] : SEPair f (cokernel.π f) :=
  ⟨ExactPair.cokernel _, inferInstance, inferInstance⟩

end

end OAI.NumberTheory.Langlands.AG

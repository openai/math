module

public import OAI.NumberTheory.Langlands.AG.K0.VolumeAPI
public import OAI.NumberTheory.Langlands.AG.ExactPair.Image
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.Tactic.Abel

/-!
# Index of small morphisms
-/

public section

open CategoryTheory Limits CategoryTheory.Category

namespace OAI.NumberTheory.Langlands.AG.K0

variable {C : Type*} [Category* C] [Abelian C] {P : C → Prop}
variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Serre

variable (hp : Serre P)

include hp

lemma of_exact (h : ExactPair f g) (hx : P X) (hz : P Z) : P Y :=
  hp.ses h.image_both (hp.epi (factorThruImage f) inferInstance hx)
    (hp.mono (image.ι g) inferInstance hz)

private lemma seq5_aux {A₀ A₁ A₂ A₃ A₄ A₅ : C} {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂}
    {c : A₂ ⟶ A₃} {d : A₃ ⟶ A₄} {e : A₄ ⟶ A₅}
    (_ : Mono a) (hab : ExactPair a b) (hbc : ExactPair b c) (hcd : ExactPair c d)
    (hde : ExactPair d e) (_ : Epi e)
    (h₀ : P A₀) (h₂ : P A₂) (h₃ : P A₃) (h₅ : P A₅) :
    cl P A₄ - cl P A₁ = (cl P A₃ - cl P A₀) + (cl P A₅ - cl P A₂) := by
  rw [hp.rel hab.image_right (hp.of_exact hab h₀ h₂), hp.rel hbc.image_both h₂,
    hp.rel hcd.image_both h₃, hp.rel hde.image_left (hp.of_exact hde h₃ h₅)]
  abel

private lemma seq5 {S : ComposableArrows C 5} (h : S.Exact)
    [hm : Mono (S.map' 0 1)] [he : Epi (S.map' 4 5)]
    (h₀ : P (S.obj' 0)) (h₂ : P (S.obj' 2)) (h₃ : P (S.obj' 3)) (h₅ : P (S.obj' 5)) :
    cl P (S.obj' 4) - cl P (S.obj' 1) =
      (cl P (S.obj' 3) - cl P (S.obj' 0)) + (cl P (S.obj' 5) - cl P (S.obj' 2)) :=
  hp.seq5_aux hm (.of (h.exact 0)) (.of (h.exact 1)) (.of (h.exact 2)) (.of (h.exact 3))
    he h₀ h₂ h₃ h₅

lemma index_comp (hf : IsSmall P f) (hg : IsSmall P g) :
    index P (f ≫ g) = index P f + index P g := by
  rw [index_eq, index_eq, index_eq]
  exact hp.seq5 (kernelCokernelCompSequence_exact f g) hf.ker hg.ker hf.coker hg.coker

lemma kernel_comp (hf : P (kernel f)) (hg : P (kernel g)) :
    P (kernel (f ≫ g)) :=
  hp.of_exact (.of ((kernelCokernelCompSequence_exact f g).exact 0)) hf hg

lemma small_comp (hf : IsSmall P f) (hg : IsSmall P g) :
    IsSmall P (f ≫ g) :=
  ⟨hp.kernel_comp hf.ker hg.ker,
   hp.of_exact (.of ((kernelCokernelCompSequence_exact f g).exact 3)) hf.coker hg.coker⟩

lemma kernel_left (h : P (kernel (f ≫ g))) : P (kernel f) := by
  have : Mono ((kernelCokernelCompSequence f g).map' 0 1) := inferInstance
  exact hp.mono _ this h

lemma cokernel_right (h : P (cokernel (f ≫ g))) : P (cokernel g) := by
  have : Epi ((kernelCokernelCompSequence f g).map' 4 5) := inferInstance
  exact hp.epi _ this h

lemma small_left (h : IsSmall P (f ≫ g)) (hg : P (kernel g)) : IsSmall P f :=
  ⟨hp.kernel_left h.ker,
   hp.of_exact (.of ((kernelCokernelCompSequence_exact f g).exact 2)) hg h.coker⟩

lemma index_mem (f : X ⟶ Y) (hx : P X) (hy : P Y) :
    index P f = cl P Y - cl P X := by
  rw [index_eq, hp.rel (ExactPair.kernel f).image_right hx,
    hp.rel (ExactPair.cokernel f).image_left hy]
  abel

variable {X' Y' : C} {f' : X' ⟶ Y'} {l : X' ⟶ X} {r : Y' ⟶ Y}

lemma kernel_pullback_iff (sq : IsPullback f' l r f) :
    P (kernel f') ↔ P (kernel f) :=
  have := isIso_kernel_map_of_isPullback sq
  hp.iso (asIso (kernel.map f' f l r sq.w))

lemma small_pullback (sq : IsPullback f' l r f) (hf : IsSmall P f) :
    IsSmall P f' :=
  ⟨(hp.kernel_pullback_iff sq).mpr hf.ker,
   hp.mono _ (Abelian.mono_cokernel_map_of_isPullback sq) hf.coker⟩

end Serre

variable {X' Y' : C}

private noncomputable def kernelBiprodIso (f : X ⟶ Y) (f' : X' ⟶ Y') :
    kernel (biprod.map f f') ≅ kernel f ⊞ kernel f' :=
  (kernelIsKernel _).conePointUniqueUpToIso <|
    KernelFork.IsLimit.ofι' (biprod.map (kernel.ι f) (kernel.ι f'))
      (by ext <;> simp)
      (fun k hk ↦ by
        refine ⟨biprod.lift
          (kernel.lift _ (k ≫ biprod.fst) ?_)
          (kernel.lift _ (k ≫ biprod.snd) ?_), ?_⟩
        · rw [assoc, ← biprod.map_fst, ← assoc, hk, zero_comp]
        · rw [assoc, ← biprod.map_snd, ← assoc, hk, zero_comp]
        · ext <;> simp)

private noncomputable def cokernelBiprodIso (f : X ⟶ Y) (f' : X' ⟶ Y') :
    cokernel (biprod.map f f') ≅ cokernel f ⊞ cokernel f' :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso <|
    CokernelCofork.IsColimit.ofπ' (biprod.map (cokernel.π f) (cokernel.π f'))
      (by ext <;> simp)
      (fun k hk ↦ by
        refine ⟨biprod.desc
          (cokernel.desc _ (biprod.inl ≫ k) ?_)
          (cokernel.desc _ (biprod.inr ≫ k) ?_), ?_⟩
        · rw [← assoc, ← biprod.inl_map, assoc, hk, comp_zero]
        · rw [← assoc, ← biprod.inr_map, assoc, hk, comp_zero]
        · ext <;> simp)

lemma ses_biprod (X Y : C) :
    SEPair (biprod.inl : X ⟶ X ⊞ Y) biprod.snd :=
  .of (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

namespace Serre

variable (hp : Serre P) {f' : X' ⟶ Y'}

include hp

lemma biprod (hx : P X) (hy : P Y) : P (X ⊞ Y) :=
  hp.ses (ses_biprod X Y) hx hy

lemma cl_biprod (hx : P X) (hy : P Y) : cl P (X ⊞ Y) = cl P X + cl P Y :=
  hp.rel (ses_biprod X Y) (hp.biprod hx hy)

lemma kernel_biprod (hf : P (kernel f)) (hf' : P (kernel f')) :
    P (kernel (biprod.map f f')) :=
  (hp.iso (kernelBiprodIso f f')).mpr (hp.biprod hf hf')

lemma small_biprod (hf : IsSmall P f) (hf' : IsSmall P f') :
    IsSmall P (biprod.map f f') :=
  ⟨hp.kernel_biprod hf.ker hf'.ker,
   (hp.iso (cokernelBiprodIso f f')).mpr (hp.biprod hf.coker hf'.coker)⟩

lemma index_biprod (hf : IsSmall P f) (hf' : IsSmall P f') :
    index P (biprod.map f f') = index P f + index P f' := by
  rw [index_eq, index_eq, index_eq,
    hp.cl_iso (kernelBiprodIso f f'), hp.cl_iso (cokernelBiprodIso f f'),
    hp.cl_biprod hf.ker hf'.ker, hp.cl_biprod hf.coker hf'.coker]
  abel

end Serre
end OAI.NumberTheory.Langlands.AG.K0

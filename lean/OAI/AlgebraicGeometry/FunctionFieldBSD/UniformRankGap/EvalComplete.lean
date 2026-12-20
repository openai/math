module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SectionScalar

/-!
# Realizing linear maps of sections

We use this for constructing the vacuum coefficient maps λ. If evaluation
splits as a subbundle (`EvalSplit`), the property holds against any fixed
coherent target twisted by high powers of an ample line bundle (we will
prove the case of target a high power itself). Here we give permanence
lemmas, in particular to obtain uniformity by probing sections in a fixed
bundle.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {k : Type} [Field k]

/-- Every k-linear map on sections is realized by a morphism of sheaves. -/
def EvalComplete (M N : X.Mod) (π : X ⟶ Sp k) : Prop :=
  letI := M.sectionScalar π
  letI := N.sectionScalar π
  Surjective (Hom.sectionsScalarAddHom M N π)

namespace EvalComplete

variable {M N M₁ N₁ : X.Mod} {π : X ⟶ Sp k}

lemma realize (h : M.EvalComplete N π) :
    letI := M.sectionScalar π
    letI := N.sectionScalar π
    ∀ ℓ : M.Sections →ₗ[k] N.Sections, ∃ f : M.Hom N, ∀ s, f.sections s = ℓ s := by
  let := M.sectionScalar π
  let := N.sectionScalar π
  intro ℓ
  obtain ⟨f,hf⟩ := h ℓ
  exact ⟨f,DFunLike.congr_fun hf⟩

/-- Transfer by finitely many probes that jointly detect sections. -/
lemma of_probes (h : M.EvalComplete N π) {ι : Type} [Finite ι]
    (f : ι → M₁.Hom M) (hf : ∀ s, (∀ i, (f i).sections s = 0) → s = 0) :
    M₁.EvalComplete N π := by
  classical
  let := Fintype.ofFinite ι
  let := M.sectionScalar π
  let := N.sectionScalar π
  let := M₁.sectionScalar π
  let F := LinearMap.pi (fun i => (f i).sectionsScalar π)
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr (fun s hs => hf s (congrFun hs)))
  intro ℓ
  choose t ht using fun i => h.realize ((ℓ ∘ₗ g) ∘ₗ LinearMap.single k (fun _ : ι => M.Sections) i)
  refine ⟨∑ i, (t i).comp (f i), LinearMap.ext fun s => ?_⟩
  rw [map_sum, LinearMap.sum_apply]
  change ∑ i, (t i).sections (F s i) = _
  simp_rw [ht, LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single (F s),
    show g (F s) = s from DFunLike.congr_fun hg s]

lemma equiv_source (h : M.EvalComplete N π) (e : M.Equiv M₁) : M₁.EvalComplete N π :=
  h.of_probes (fun _ : Unit => e.symm.toHom)
    (fun _ hs => (e.symm.over _).injective ((hs ()).trans (map_zero _).symm))

variable {M' N' : Y.Mod} {f : Y ⟶ X}

private def secMap (u : Map f.map𝒪 M M') (π : X ⟶ Sp k) :
    letI := M.sectionScalar π
    letI := M'.sectionScalar (f ≫ π)
    M.Sections →ₗ[k] M'.Sections :=
  letI := M.sectionScalar π
  letI := M'.sectionScalar (f ≫ π)
  { u.sections.toAddMonoidHom with
    map_smul' := fun r s => (u.sections.map_smulₛₗ (π.spSections r) s).trans
      (congrArg (· • u.sections s) (DFunLike.congr_fun (f.comp_spSections π).symm r)) }

/-- Passage to a pullback situation when both restrictions are surjective. -/
lemma pull (h : M.EvalComplete N π)
    {u : Map f.map𝒪 M M'} {v : Map f.map𝒪 N N'}
    (hu : u.IsBC) (su : Surjective u.sections) (sv : Surjective v.sections) :
    M'.EvalComplete N' (f ≫ π) := by
  let := M.sectionScalar π
  let := N.sectionScalar π
  let := M'.sectionScalar (f ≫ π)
  let := N'.sectionScalar (f ≫ π)
  intro ℓ
  obtain ⟨g,hg⟩ := Module.projective_lifting_property (secMap v π) (ℓ ∘ₗ secMap u π) sv
  obtain ⟨t,ht⟩ := h.realize g
  refine ⟨hu.lift (v.precomp t), LinearMap.ext fun s => ?_⟩
  obtain ⟨s,rfl⟩ := su s
  refine Eq.trans ?_ (DFunLike.congr_fun hg s)
  rw [LinearMap.comp_apply, ← ht]
  ext x
  exact hu.lift_apply (v.precomp t) x _

/-- It is enough to probe sections upstairs. -/
lemma fwd_of_probes (h : (M'.fwd f).EvalComplete N π) {ι : Type} [Finite ι]
    (g : ι → N'.Hom M') (hg : ∀ s, (∀ i, (g i).sections s = 0) → s = 0) :
    (N'.fwd f).EvalComplete N π := by
  refine h.of_probes (fun i => (g i).fwd f) (fun s hs => ?_)
  apply (N'.isPush_counit f).bijective_sections.injective
  rw [map_zero]
  refine hg _ (fun i => ?_)
  rw [← map_zero (M'.counit f).sections, ← hs i]
  ext x
  exact ((g i).counit_fwd f x _).symm


end EvalComplete
end OAI.NumberTheory.Transcendence.ModSh

module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.EvalEventual
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.EvalComplete
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EventualExtension

/-! # Splitting evaluation suffices for realizing functionals -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Module Filter

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ Sp k}
  {M N : X.Mod}

private lemma evalComplete_of_extend (ι : Type) :
    letI := M.sectionScalar π
    ∀ v : Basis ι k M.Sections,
    (∀ u : (X.𝒪.free ι).Hom N, ∃ f : M.Hom N, f.comp (fromFree (⇑v)) = u) →
      M.EvalComplete N π := by
  let := M.sectionScalar π
  let := N.sectionScalar π
  intro v h ℓ
  obtain ⟨f,hf⟩ := h (fromFree (fun i => ℓ (v i)))
  refine ⟨f, v.ext (fun i => ?_)⟩
  ext x
  have e := congrArg (fun u => u x (Finsupp.single i 1)) hf
  simp only [Hom.comp_stalk, LinearMap.comp_apply, fromFree_stalk,
    Finsupp.linearCombination_single, one_smul] at e
  exact e

public lemma EvalSplit.eventually_evalComplete [IsProper π] {L : X.Line}
    (h : M.EvalSplit π) (hm : M.VB) (hL : L.IsAmple) :
    ∀ᶠ m : ℤ in atTop, M.EvalComplete (L ^ m).toMod π := by
  let := M.sectionScalar π
  obtain ⟨r,v,hv⟩ := h
  have d := X.𝒪.vb_free (Fin r)
  filter_upwards [(fromFree (⇑v)).eventually_extend hv d hm π hL] with m h
  exact evalComplete_of_extend _ v h

end OAI.NumberTheory.Transcendence.ModSh

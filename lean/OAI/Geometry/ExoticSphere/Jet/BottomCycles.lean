import OAI.RepresentationTheory.Graded.Shapiro

/-!
In the lowest possible degree of the split Chevalley–Eilenberg complex, cycles give invariant
coefficients.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

variable
    {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V]
    {C : Complex ℂ U} {D : Complex ℂ V} {ρ : RationalRep S.O U}

variable {k : ℤ} {i : Degree}

lemma knob_inj (R : DilationGroup N) :
    Function.Injective (fun x : U => (1 : R.Form True) ⊗ₜ[ℂ] x) := by
  intro x y eq
  have := congrArg (fun z =>
    TensorProduct.lid ℂ U (((R.aug True).toLinearMap.rTensor U) z)) eq
  simpa using this

variable (B : SemidirectProduct S R O)
  (h : S.CompatibleAction C ρ) {σ : RationalRep S.O V} (h' : S.CompatibleAction D σ)
  {f : U →ₗ[ℂ] V} (hf : ρ.Intertwines σ f) (l : ChainCompatible C D f)
  (inj : Function.Injective (f.lTensor (R.Form True)))
  (low : BoundedBelow C k)
  {y : R.Form True ⊗[ℂ] V} (hy : y ∈ (B.fullCE h').component i)
  (ran : ∃ x, f.lTensor _ x = y)

include h hf l inj low hy ran

lemma pointedMap_lowerBound (hi : totalDegree i < k) : y = 0 := by
  obtain ⟨x, rfl⟩ := ran
  have hx := (B.fullCE_coeff h h' hf l).grade.reflect inj hy
  have e : x = 0 := by
    by_contra ne
    exact hi.not_ge (DilationGroup.twistingCochain_boundedBelow B.positive True
        (B.compatibleAction h) low hx ne)
  rw [e, map_zero]

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

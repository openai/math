module

public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
public import OAI.NumberTheory.Langlands.ArtinInduction
import OAI.NumberTheory.Langlands.ArtinBasic
import OAI.NumberTheory.Langlands.EulerData.Completed
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.ParamRestriction

@[expose] public section

namespace OAI.NumberTheory.Langlands

def FiniteExplicitLaw : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (P : Param Gal(K/ℚ)) (i : K →ₐ[ℚ] AlgClosure ℚ),
    IsArtinExplicit P.char (artinEuler (P.comp (AbsGal.res i)) 1).explicit

def FiniteHeckeLaw : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {χ : HeckeChar K}, IsOfFinOrder χ →
    ∃ P : Param (AbsGal K), artinEuler P 1 = χ.euler

variable {K : Type} [Field K] [NumberField K]

lemma absGal_factor (P : Param (AbsGal K)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (_ : IsGalois K E) (i : E →ₐ[K] AlgClosure K) (Q : Param Gal(E/K)),
      Q.comp (AbsGal.res i) = P := by
  let N := P.rep.ρ.ker
  have ho : IsOpen (N : Set (AbsGal K)) := P.isContinuous_rep.openKer
  let E := IntermediateField.fixedField N
  have he : E.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, N.isClosed_of_isOpen ho⟩
  have : FiniteDimensional K E := by rw [← InfiniteGalois.isOpen_iff_finite, he]; exact ho
  have : IsGalois K E := by rw [← InfiniteGalois.normal_iff_isGalois, he]; infer_instance
  let r := AbsGal.res E.val
  have hq := r.continuous.isClosedMap.isQuotientMap r.continuous (AbsGal.res_surjective E.val)
  have ht : P.TrivialOn r.toMonoidHom.ker := by
    change _ ≤ N
    rw [← he]
    intro σ hσ
    change AbsGal.res E.val σ = 1 at hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    simpa [hσ] using (AbsGal.map_res E.val σ ⟨x,hx⟩).symm
  exact ⟨E,inferInstance,NumberField.of_module_finite K E,inferInstance,inferInstance,
    E.val,_,P.comp_desc r hq ht⟩

private lemma decompose [IsGalois ℚ K] (H : FiniteExplicitLaw)
    (P : Param Gal(K/ℚ)) (i : K →ₐ[ℚ] AlgClosure ℚ) :
    ∃ l : List (UDual Gal(K/ℚ)), ∀ f, HasCompactSupport f →
      (artinExplicit P.char).trace f =
        (l.map fun ρ ↦ (artinExplicit ρ.char).trace f).sum := by
  induction P using Param.simple_induction with
  | zero =>
    refine ⟨[],fun _ _ ↦ ?_⟩
    simp [IsArtinExplicit.zero.artinExplicit_eq]
  | simple P hs =>
    let x := P.irrep P.unitary_of_compact hs
    have he : x.char = P.char := by rw [← x.char_toParam]; simp [x]
    exact ⟨[x], by simp [he]⟩
  | add P Q h k =>
    obtain ⟨l,hl⟩ := h
    obtain ⟨m,hm⟩ := k
    refine ⟨l ++ m,fun f hc ↦ ?_⟩
    rw [List.map_append, List.sum_append, ← hl f hc, ← hm f hc, Param.char_add,
      ((H P i).add (H Q i)).artinExplicit_eq,
      (H P i).artinExplicit_eq, (H Q i).artinExplicit_eq, ExplicitData.add_trace _ _ hc]

lemma FiniteArtinTheory.mk_of [ArtinTheory] [LocalWeil.IndFiniteAPI] [ParamFamily.InductionTheory]
    (H : FiniteExplicitLaw) (H' : FiniteHeckeLaw) : FiniteArtinTheory where
  explicit := H
  hecke {F} _ _ {χ} hχ := by
    obtain ⟨P,hP⟩ := H' hχ
    let f := ClosureHom.of (algebraMap ℚ F)
    let R := P.ind f.galMap
    have hi := ArtinPull.euler f (artinPull_one _) P
    have hd := hi.explicit
      ((artinLaws R 1).tempered (fun _ ↦ by simp)).growth
      ((artinLaws P 1).continuation (fun _ ↦ by simp))
    obtain ⟨E,hE,hN,hA,hG,i,Q,hQ⟩ := absGal_factor R
    have : hA = @DivisionRing.toRatAlgebra E _ _ := Subsingleton.elim ..
    subst hA
    obtain ⟨l,hl⟩ := decompose H Q i
    refine ⟨E,hE,hN,hG,l,fun g _ hc ↦ ?_⟩
    rw [← hl g hc, (H Q i).artinExplicit_eq, hQ, hd, hP, EulerData.explicit_trace _ hc]

end OAI.NumberTheory.Langlands

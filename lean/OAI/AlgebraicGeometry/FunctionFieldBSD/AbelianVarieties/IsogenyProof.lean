module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenySpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Killed
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Quasi
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Fieldwise
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Division
import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeRigidity

/-!
# Isogeny theory
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

open Modularity.Fiberwise

variable {S : Scheme.{0}} {A B : AGp S}

private lemma fw (f : A ⟶ B) (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (h : ∀ {k : Type} [Field k] (u : Sp k ⟶ S), P (f.baseChange u).alg.hom) :
    Fieldwise P f.alg.hom B.alg.π := by
  apply fieldwise_of_model
  intro k _ u
  exact ⟨_,_,_,_,_,_,(B.cart u).alg.pb,(comm_baseChange f u).alg.pb,h u⟩

public lemma Isogeny.of_fibers [IsLocallyNoetherian S]
    (f : A ⟶ B) [IsProper f.alg.hom] [Flat A.alg.π]
    (hf : ∀ {k : Type} [Field k] (u : Sp k ⟶ S), Isogeny (f.baseChange u)) :
    Isogeny f := by
  have := LocallyOfFiniteType.isLocallyNoetherian B.alg.π
  have hi : IsFinite f.alg.hom :=
    Modularity.Fiberwise.finite _ _ (fw f _ fun u => (hf u).finite)
  have : Flat (f.alg.hom ≫ B.alg.π) := by rw [f.alg.over]; infer_instance
  exact ⟨hi, Fieldwise.flat (g := B.alg.π) (fw f _ fun u => (hf u).flat),
    Fieldwise.surjective (g := B.alg.π) (fw f _ fun u => (hf u).surj)⟩

public instance : IsogenyTheory where
  image := AbVar.image
  flat _ hB := hB.flat_surj
  finite := AbVar.finite_of_kernel
  of_finite hA hB := hA.isogeny_of_finite hB.toGood
  of_surjective hA hB := hA.isogeny_of_surj hB.toGood
  dim hA hB _ hf := hf.dim hA.toGood hB.toGood
  killed _ := AGp.killed _
  quasiInv := Isogeny.quasiInv
  degree_pos := Isogeny.degree_pos
  finrank _ := Isogeny.finrank
  residueDegree hA _ _ hf := by have := hA.integral_domain; exact hf.residueDegree
  degree_comp _ _ _ := Isogeny.degree_comp
  etale_mul {S} _ {G} h n hn := by
    rw [show n • 𝟙 G = (n : G.End) from show n • (1 : G.End) = _ from nsmul_one n]
    exact division_etale G hn
  of_fibers hA _ f := by
    have := hA.smooth
    have := f.alg.proper_of_source hA.proper
    exact Isogeny.of_fibers f

end OAI.NumberTheory.Transcendence.AGp

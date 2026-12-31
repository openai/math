module

public import OAI.NumberTheory.Langlands.CoreArch
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.Param.ArchWeights

/-!
# Determining the real parameter

In single-radial-exponent situations, the angle multiset and j-trace
give the whole archimedean parameter.
-/

public section
namespace OAI.NumberTheory.Langlands

namespace Param
open LocalWeil ArchBlock

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  (P Q : Param (LocalWeil K))

lemma char_complex_j_of_radial
    (hr : absDegree K = 1) (s : ℂ)
    (hw : ∀ a ∈ P.weights (archEmb K), a.2 = s) (z : ℂˣ) :
    P.char (ofComplex K z * j K) = weightChar (0, s) z * P.char (j K) := by
  induction P using arch_induction with
  | zero => simp
  | block b hb =>
    rw [char_param_neg hb, char_param_j hb]
    rw [weights_param_archEmb hb] at hw
    cases b with
    | plane => simp [jChar]
    | complex => simp [ArchBlock.degree, hr] at hb
    | real e t =>
      have : t = s := hw (0, t) (by simp [ArchBlock.weights])
      subst t
      simp [jChar, complexChar, ArchBlock.weights]
  | add A B ha hb =>
    rw [weights_add] at hw
    simp [ha (fun a h => hw a (by simp [h])), hb (fun a h => hw a (by simp [h])), mul_add]

lemma ext_weights_j (s : ℂ)
    (hw : ∀ a ∈ P.weights (archEmb K), a.2 = s)
    (he : P.weights (archEmb K) = Q.weights (archEmb K))
    (hj : absDegree K = 1 → P.char (j K) = Q.char (j K)) :
    P = Q := by
  apply ext_arch
  · rw [comp_ofComplex, he, comp_ofComplex]
  intro hr z
  rw [P.char_complex_j_of_radial hr s hw, hj hr,
    Q.char_complex_j_of_radial hr s (he ▸ hw)]

end Param

namespace GaloisReciprocity

open Langlands

lemma infFamily_ext {F : Type} [Field F] [NumberField F]
    (f g : InfFamily F) (s : ℂ)
    (hw : ∀ σ, ∀ a ∈ archWeightsOf f σ, a.2 = s)
    (he : archWeightsOf f = archWeightsOf g)
    (hj : jTraceOf f = jTraceOf g) :
    f = g := by
  funext v
  apply Param.ext_weights_j _ _ s
  · rw [← archWeightsOf_comp f v _ (isometry_archEmb _)]
    exact hw _
  · rw [← archWeightsOf_comp f v _ (isometry_archEmb _),
      he, archWeightsOf_comp _ _ _ (isometry_archEmb _)]
  intro hr
  have hv : v.IsReal := by
    by_contra hn
    rw [v.absDegree_comp, NumberField.InfinitePlace.mult, ite_eq_right hn] at hr
    cases hr
  simpa [jTraceOf, hv] using congrFun hj v

end GaloisReciprocity
end OAI.NumberTheory.Langlands

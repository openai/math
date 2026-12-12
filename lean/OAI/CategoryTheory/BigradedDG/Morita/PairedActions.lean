import OAI.CategoryTheory.BigradedDG.Morita.AdditiveActions
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
Slot endomorphisms and dot decompositions of a binary action.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle

namespace CategoryTheory.BigradedDG.Morita.BundledCategory
open Multimap

section pair

variable {S : Bool → BundledCategory} {I : Bool → Type}

abbrev Dotted.pairFamily (x : (S false).Dotted (I false)) (y : (S true).Dotted (I true)) :
    ∀ j, (S j).Dotted (I j) :=
  let v : ∀ j, S j := both x.obj y.obj
  let a : ∀ j, I j → (S j).cohomology (v j) (v j) := both x.dot y.dot
  fun j => ⟨v j, a j,
    by cases j; exact x.gr; exact y.gr,
    by cases j; exact x.dot_sq; exact y.dot_sq,
    by cases j; exact x.comm; exact y.comm⟩

lemma Dotted.pairFamily_eta (x : ∀ j, (S j).Dotted (I j)) :
    pairFamily (x false) (x true) = x :=
  funext (both rfl rfl)

abbrev sumEquivSigma : I false ⊕ I true ≃ Sigma I where
  toFun := Sum.elim (fun i => ⟨false, i⟩) (fun i => ⟨true, i⟩)
  invFun
    | ⟨false,i⟩ => .inl i
    | ⟨true,i⟩ => .inr i
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨(_|_),_⟩ <;> rfl

namespace Multimap.Binary

variable {U : BundledCategory} {f} {s : GradedMultimap S U f}

lemma left_slotEndMap (b : s.toMultimap.Binary) (x : S false) (y : S true)
    (a : (S false).cohomology x x) :
    (b.bi.left y).mapCohomology a = s.slotEndMap (both x y) false a := by
  rw [QuasiFunctor.left_h, s.slotEndMap_eq]
  refine (b.arrow_h _ _ (.inr (homologicalZero_id _))).trans (congrArg _ ?_)
  funext j
  cases j
  · exact (insertEnd_here ..).symm
  · exact (insertEnd_there (S := S) (i := false) (both x y) a (by decide : true ≠ false)).symm

lemma right_slotEndMap (b : s.toMultimap.Binary) (x : S false) (y : S true)
    (a : (S true).cohomology y y) :
    (b.bi.right x).mapCohomology a = s.slotEndMap (both x y) true a := by
  rw [QuasiFunctor.right_h, s.slotEndMap_eq]
  refine (b.arrow_h _ _ (.inl (homologicalZero_id _))).trans (congrArg _ ?_)
  funext j
  cases j
  · exact (insertEnd_there (S := S) (i := true) (both x y) a (by decide : false ≠ true)).symm
  · exact (insertEnd_here ..).symm

lemma dotted₂_pairFamily (b : s.toMultimap.Binary)
    (x : (S false).Dotted (I false)) (y : (S true).Dotted (I true)) :
    b.bi.dotted₂ x y = (s.dotted (I := I) (Dotted.pairFamily x y)).reindexDots sumEquivSigma :=
  Dotted.ext_at _ (fun
    | .inl i => b.left_slotEndMap _ _ (x.dot i)
    | .inr j => b.right_slotEndMap _ _ (y.dot j))

lemma dotted₂ (b : s.toMultimap.Binary) (x : ∀ j, (S j).Dotted (I j)) :
    b.bi.dotted₂ (x false) (x true) = (s.dotted x).reindexDots sumEquivSigma := by
  rw [b.dotted₂_pairFamily (I := I), Dotted.pairFamily_eta]

end Multimap.Binary

end pair

namespace Dotted

variable {I J : Type} {U : BundledCategory} {x y : U.Dotted I}

lemma DotIsomorphic.of_eq (e : x = y) : x.DotIsomorphic y := e ▸ .refl _

end Dotted
end CategoryTheory.BigradedDG.Morita.BundledCategory

end

end OAI

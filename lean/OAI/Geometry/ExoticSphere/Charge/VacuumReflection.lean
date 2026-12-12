import OAI.CategoryTheory.BigradedDG.Morita.Braiding
import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.Skein.VacuumPlacement.Algebras

/-!
Reflection is natural for embeddings and for their action on the vacuum.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Decomposition
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Skein.VacuumPlacement ExteriorAction
open Function

abbrev Embedding (A B : Manifold.Collars.CollaredPiece 2) :=
  Manifold.Collars.OrientedEmbedding A.inside B.inside

variable (R : PhasedCategories) {A B C : Manifold.Collars.CollaredPiece 2}

def pushforward (p : Embedding A B) :
    Morita.AlgebraMorphismClass (vacuumAlgebra R A) (vacuumAlgebra R B) :=
  (R.post _ _ _ p).algebraClass

def oppositeIdentification (A : Manifold.Collars.CollaredPiece 2) :
    Morita.AlgebraMorphismClass (vacuumAlgebra R A.neg) (vacuumAlgebra R A).op :=
  (invVac R A).algebraClass

attribute [local irreducible] pushforward oppositeIdentification

structure ReflectionNaturality : Prop where
  iso (A : Manifold.Collars.CollaredPiece 2) : (oppositeIdentification R A).IsIso
  square {A B : Manifold.Collars.CollaredPiece 2} (p : Embedding A B) :
    pushforward (A := A.neg) (B := B.neg) R p.neg ≫ₜ oppositeIdentification R B =
      oppositeIdentification R A ≫ₜ (pushforward R p).opposite

variable {R} (S : AlgebraAction R .lifted)
include S

lemma pushforward_one (p : Embedding A B) :
    pushforward R p =
      S.mapAlgebra (.one R .lifted A) (.one R .lifted B) (.one _ _ p) :=
  by unfold pushforward; exact (S.one A B p).symm

lemma pushforward_seq (p : Embedding A B) (q : Embedding B C) :
    pushforward R p ≫ₜ pushforward R q = pushforward (A := A) (B := C) R (p.comp q) := by
  rw [pushforward_one S, pushforward_one S, ← S.seq, pushforward_one S]
  rfl

lemma pushforward_cover (p : Embedding A B) (h : Surjective p.f) :
    (pushforward R p).IsIso := by
  rw [pushforward_one S]
  refine S.surjective _ _ _ ?_
  rintro ⟨⟨⟩, y⟩
  obtain ⟨x, rfl⟩ := h y
  exact ⟨⟨(), x⟩, rfl⟩

lemma pushforward_id (A : Manifold.Collars.CollaredPiece 2) :
    pushforward (A := A) (B := A) R (.refl _) = Morita.AlgebraMorphismClass.id _ := by
  rw [pushforward_one S]
  exact S.ident _

lemma pushforward_sway (p q : Embedding A B)
    (h : (Placement.one A B p).Isotopic (.one _ _ q)) : pushforward R p = pushforward R q := by
  rw [pushforward_one S, pushforward_one S]
  exact S.isotopic _ _ _ _ h

lemma inlet_comp {I : Type} [Fintype I] (m : I → Manifold.Collars.CollaredPiece 2)
    (p : Placement (.ofFamily m) (.one A)) (i : I) :
    (Morita.includeFactor (fun i => vacuumAlgebra R (m i)) i).algebraClass ≫ₜ
        S.mapAlgebra (.ofFamily R .lifted m) (.one R .lifted A) p =
    pushforward R (A := m i) (B := A) (p.place i) := by
  unfold pushforward
  exact S.singleComponent_inclusion m A p i

lemma map_pair {X Y X' Y' : VacuumData R .lifted}
    (p : Placement X.chamberFamily Y.chamberFamily) (q : Placement X'.chamberFamily
        Y'.chamberFamily) :
    S.mapAlgebra (X.pair X') (Y.pair Y') (p.pair q) =
      (S.mapAlgebra X Y p).tensor (S.mapAlgebra X' Y' q) := by
  erw [S.pair X X' Y Y' p q _ _ (ofMorphism_representative _).symm
      (ofMorphism_representative _).symm,
    ofMorphism_tensor, ofMorphism_representative, ofMorphism_representative]

end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

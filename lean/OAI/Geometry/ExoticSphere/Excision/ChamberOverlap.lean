import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.Geometry.Manifold.Collars.SeparatingBicollars
import OAI.Geometry.Skein.VacuumPlacement.Families

/-!
We describe the chamber overlap diagram and its monoidal action, including the inversion of
compressions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Excision.ChamberOverlap
open Manifold.Collars.InteriorCuts Skein.VacuumPlacement

section carry
variable {n : ℕ} {Y : Manifold.Collars.OrientedManifold n}
  {M N : Manifold.Collars.OrientedManifold (n+1)} {j : Manifold.Collars.OrientedEmbedding M N}
  {s : OrientedBicollar Y M} {t : OrientedBicollar Y N}

lemma heart_carry (h : s.Carries t j) (y) : j.f (s.midsection y) = t.midsection y :=
  congrArg (·.f (y, 0)) h

def mapComplement (h : s.Carries t j) :
    Manifold.Collars.OrientedEmbedding s.complement t.complement where
  f x := ⟨j.f x.val, by
    rintro ⟨y, e⟩
    exact x.property ⟨y, j.inj ((heart_carry h y).trans e)⟩⟩
  inj := fun _ _ e => Subtype.ext (j.inj (congrArg Subtype.val e))
  preservesOrientation := t.join.preservesOrientation.of_comp_left t.join.inj (s.join.preservesOrientation.comp j.preservesOrientation)

lemma mapComplement_join (h : s.Carries t j) :
    (mapComplement h).comp t.join = s.join.comp j := rfl

end carry

private lemma post_inj {n : ℕ} {M N Z : Manifold.Collars.OrientedManifold n}
    (k : Manifold.Collars.OrientedEmbedding N Z)
    {p q : Manifold.Collars.OrientedEmbedding M N} (e : p.comp k = q.comp k) : p = q :=
  Manifold.Collars.OrientedEmbedding.ext_fun <| funext fun x => k.inj (congrArg (·.f x) e)

section sides
open Set
variable {Y : Manifold.Collars.OrientedManifold 2} {M U V : Manifold.Collars.OrientedManifold 3}
  (s : SeparatingCut Y M U V)

def leftInclusion : Manifold.Collars.OrientedEmbedding U s.complement where
  f x := ⟨s.west.f x, by
    change s.west.f x ∈ (range s.midsection)ᶜ
    rw [← s.cover]
    exact .inl ⟨_, rfl⟩⟩
  inj := fun _ _ e => s.west.inj (congrArg Subtype.val e)
  preservesOrientation := s.join.preservesOrientation.of_comp_left s.join.inj s.west.preservesOrientation

def rightInclusion : Manifold.Collars.OrientedEmbedding V s.complement where
  f x := ⟨s.east.f x, by
    change s.east.f x ∈ (range s.midsection)ᶜ
    rw [← s.cover]
    exact .inr ⟨_, rfl⟩⟩
  inj := fun _ _ e => s.east.inj (congrArg Subtype.val e)
  preservesOrientation := s.join.preservesOrientation.of_comp_left s.join.inj s.east.preservesOrientation

abbrev one {A B : Manifold.Collars.OrientedManifold 3}
    (p : Manifold.Collars.OrientedEmbedding A B) :=
  Placement.one A.withoutBoundary B.withoutBoundary p

def sides :=
  Placement.two U.withoutBoundary V.withoutBoundary s.complement.withoutBoundary
    ⟨leftInclusion s, rightInclusion s, disjoint_left.mpr <| by
      rintro _ ⟨x, rfl⟩ ⟨y, e⟩
      exact disjoint_left.mp s.disj ⟨x, rfl⟩ ⟨y, congrArg Subtype.val e⟩⟩

lemma sides_cover : (sides s).Surjective := by
  rintro ⟨⟨⟩, x⟩
  have h : x.val ∈ (range s.midsection)ᶜ := x.property
  rw [← s.cover] at h
  rcases h with ⟨y,e⟩ | ⟨y,e⟩
  · exact ⟨⟨.inl (), y⟩, congrArg (Sigma.mk ()) (show (leftInclusion s).f y = x from Subtype.ext e)⟩
  · exact ⟨⟨.inr (), y⟩, congrArg (Sigma.mk ()) (show (rightInclusion s).f y =
          x from Subtype.ext e)⟩

variable {s} {M' U' V' : Manifold.Collars.OrientedManifold 3} {t : SeparatingCut Y M' U' V'}

lemma sides_nat {f : Manifold.Collars.OrientedEmbedding U U'}
    {g : Manifold.Collars.OrientedEmbedding V V'} {j : Manifold.Collars.OrientedEmbedding M M'}
    (h : s.Covers t j f g) :
    ((one f).pair (one g)).seq (sides t) =
      (sides s).seq (one (mapComplement h.band)) := by
  apply Placement.ext
  rintro (⟨⟩ | ⟨⟩)
  · have e : f.comp (leftInclusion t) = (leftInclusion s).comp (mapComplement h.band) :=
      post_inj t.join h.west
    exact congrArg (@Component.mk U.withoutBoundary (.one t.complement.withoutBoundary) ()) e
  · have e : g.comp (rightInclusion t) = (rightInclusion s).comp (mapComplement h.band) :=
      post_inj t.join h.east
    exact congrArg (@Component.mk V.withoutBoundary (.one t.complement.withoutBoundary) ()) e

end sides

lemma ladder_mapComplement {X U Z M : Manifold.Collars.OrientedManifold 3}
    {a : Manifold.Collars.OrientedEmbedding X U} {b : Manifold.Collars.OrientedEmbedding X Z}
      {c : Manifold.Collars.OrientedEmbedding U M} {d : Manifold.Collars.OrientedEmbedding Z M}
    (L : CutSquare a b c d) (e : a.comp c = b.comp d) :
    (mapComplement L.via_xu.band).comp (mapComplement L.via_um.band) =
      (mapComplement L.via_xz.band).comp (mapComplement L.via_zm.band) :=
  post_inj L.m.join (congrArg (L.x.join.comp ·) e)

lemma notch_mapComplement {X R Z V : Manifold.Collars.OrientedManifold 3}
    {a : Manifold.Collars.OrientedEmbedding X R} {b : Manifold.Collars.OrientedEmbedding X Z}
      {c : Manifold.Collars.OrientedEmbedding R V} {d : Manifold.Collars.OrientedEmbedding Z V}
    (N : ComplementCompression a c d) (e : a.comp c = b.comp d) :
    N.x.comp (mapComplement N.band) = b.comp N.z := by
  apply post_inj N.v.join
  change (N.x.comp N.r.join).comp c = b.comp (N.z.comp N.v.join)
  rw [N.left_eq, N.right_eq, e]

end Excision.ChamberOverlap

namespace Excision.ChamberOverlap
open Manifold.Collars.InteriorCuts Skein.VacuumPlacement OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DGCat _root_.CategoryTheory MonoidalCategory

/-- Strict action of chamber placements. -/
structure ChamberDiagram where
  body : Manifold.Collars.CollaredPiece 2 → DGCat
  placementMap (M N : Manifold.Collars.CollaredPiece 2) : Manifold.Collars.OrientedEmbedding M.inside N.inside → (body M ⟶ body N)
  refl (M) : placementMap M M (.refl _) = 𝟙 _
  comp (M N P) (f g) : placementMap M N f ≫ placementMap N P g = placementMap M P (f.comp g)

namespace ChamberDiagram
variable (F : ChamberDiagram)

/-- Compression invariance. -/
def InvertsCompressions : Prop :=
  ∀ M N f, Manifold.Collars.OrientedEmbedding.Compresses f → MoritaEquivalence
    (F.placementMap M N f)

structure MonoidalExtension where
  category : ChamberFamily → DGCat
  move {X Y} : Placement X Y → (category X ⟶ category Y)
  seq {X Y Z} (f : Placement X Y) (g : Placement Y Z) : move f ≫ move g = move (f.seq g)
  cover {X Y} (f : Placement X Y) : f.Surjective → MoritaEquivalence (move f)
  unaryComparison (M) : F.body M ⟶ category (.one M)
  unaryComparison_we (M) : MoritaEquivalence (unaryComparison M)
  unaryComparison_nat (M N p) : F.placementMap M N p ≫ unaryComparison N = unaryComparison M ≫ move (.one M N p)
  breakUp (X Y) : category (X.pair Y) ⟶ category X ⊗ category Y
  break_we (X Y) : MoritaEquivalence (breakUp X Y)
  break_nat {A X B Y : ChamberFamily} (f : Placement A X) (g : Placement B Y) :
    move (f.pair g) ≫ breakUp X Y = breakUp A B ≫ (move f ⊗ₘ move g)

lemma square (M X Y Z : Manifold.Collars.CollaredPiece 2)
    {a : Manifold.Collars.OrientedEmbedding M.inside X.inside}
      {b : Manifold.Collars.OrientedEmbedding M.inside Y.inside}
    {c : Manifold.Collars.OrientedEmbedding X.inside Z.inside}
      {d : Manifold.Collars.OrientedEmbedding Y.inside Z.inside}
    (e : a.comp c = b.comp d) :
    CommSq (F.placementMap M X a) (F.placementMap M Y b) (F.placementMap X Z c)
      (F.placementMap Y Z d) :=
  ⟨by rw [F.comp, F.comp, e]⟩

abbrev placementMapWithoutBoundary {M N : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding M N) :=
  F.placementMap M.withoutBoundary N.withoutBoundary f

def interiorInclusion (M : Manifold.Collars.CollaredPiece 2) :
    F.body M ⟶ F.body M.inside.withoutBoundary :=
  F.placementMap M _ (.refl _)

instance (M : Manifold.Collars.CollaredPiece 2) : IsIso (F.interiorInclusion M) := by
  refine ⟨F.placementMap _ _ (.refl _), ?_, ?_⟩ <;>
    (erw [interiorInclusion, F.comp]; exact F.refl _)

lemma interiorInclusion_nat (M N : Manifold.Collars.CollaredPiece 2)
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    F.placementMap M N f ≫ F.interiorInclusion N = F.interiorInclusion M ≫ F.placementMapWithoutBoundary f :=
  (F.square _ _ _ _ (by rfl)).w

end ChamberDiagram
end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

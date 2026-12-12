import OAI.Geometry.ExoticSphere.PrismRotation

/-!
Swapping the two faces and reflecting the rounding map preserves the rounded collar.
-/

namespace OAI.Geometry.Manifold.Gluing

open Gluing
open scoped ContDiff
open Set Filter Function _root_.Topology _root_.Manifold OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {n : ℕ} {K : OpenManifold n} {M X Y Z : Type} [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {b : CollaredManifold X K} {c : CollaredManifold Y K}
  (S : CollarGluing b.collar c.collar Z)
  [CompactSpace K.X] [T2Space X] [T2Space Y]
  (L : Corner M b c)
  (T : Rounding.CornerMap)
  {A : SmoothStructure Z (n+1)} (D : S.Smooth A)

@[ext]
lemma Rounding.CornerMap.ext {P Q : Rounding.CornerMap}
    (r : P.map = Q.map) (h : P.inner = Q.inner) : P = Q := by
  cases P; cases Q; cases r; cases h; rfl

lemma CollarGluing.reflect_reflect (x : Band) : Band.reflect (Band.reflect x) = x :=
  Subtype.ext (neg_neg _)

lemma CollarGluing.flip_flip : T.flip.flip = T := by
  ext1
  · apply Homeomorph.ext
    rintro ⟨x, y⟩
    change (Band.reflect (Band.reflect (T.map _).1), _) = _
    rw [reflect_reflect]
    rfl
  · apply Diffeomorph.ext
    rintro ⟨x, y⟩
    change (Band.reflect (Band.reflect (T.inner _).1), _) = _
    rw [reflect_reflect]
    rfl

omit [CompactSpace K.X] [T2Space X] [T2Space Y] in
lemma CollarGluing.rounding_flip (p : Z × Half) :
    S.swap.rounding T.flip L.swap p = S.rounding T L p := by
 rcases S.tiles_cover T p with ⟨x,rfl⟩|⟨x,rfl⟩
 · rw [rounding_red]
   have h := S.swap.rounding_blue T.flip L.swap x
   rw [flip_flip] at h
   exact h
 rw [rounding_red, rounding_blue]
 rfl

lemma CollarGluing.swap_preservesCollar :
     (S.swap.roundCorner T.flip L.swap A D.flip).PreservesCollar (S.roundCorner T L A D)
       (Diffeomorph.refl ..) (Homeomorph.refl _) :=
  ⟨fun _x _t => rounding_flip S L T _ , Diffeomorph.refl .., fun _x => rfl⟩

end

end OAI.Geometry.Manifold.Gluing

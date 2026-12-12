import OAI.Geometry.ExoticSphere.Excision.SliceMovies
import OAI.Geometry.Skein.BoundaryAction.Generation
import OAI.Geometry.Skein.OrientedPages
import OAI.Geometry.Skein.PrismBoundaryData

/-!
Left and right cylinder actions identify the evaluations at any two regular cuts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open Skein.PrismEvaluation (Overlay)

section
variable {U V X : Manifold.Collars.OrientedManifold 4} {A : Field U.toOpenManifold}
  {a : GermDiagram K U}
variable {i : Manifold.Collars.OrientedEmbedding V X} {f : U.X → V.X} {g : U.X → X.X}

structure AgreesOnSupport (A : Field U.toOpenManifold) (a : GermDiagram K U)
    (i : Manifold.Collars.OrientedEmbedding V X)
    (f : U.X → V.X) (g : U.X → X.X) : Prop where
  piece_localDiffeo (x) : LocalDiffeoAt U.toOpenManifold V.toOpenManifold f x
  ambient_localDiffeo (x) : LocalDiffeoAt U.toOpenManifold X.toOpenManifold g x
  germ (x) : a.field x ≠ A x ∨ x ∈ a.centers →
    i.f ∘ f =ᶠ[𝓝 x] g

namespace AgreesOnSupport

variable {b b' : GermDiagram K V} {w w' : GermDiagram K X}

lemma placedLabels (r : AgreesOnSupport A a i f g) {L} (ha : Admissible h L a)
    (hb : Overlay f A a b b') :
    mapLabels X i.f b' = mapLabels X g a ++ mapLabels X i.f b := by
  rw [mapLabels, hb.marks, List.map_append]
  erw [mapLabels_comp, mapLabels_germ ha (g := g) (fun x hx => r.germ x (.inr hx))]

lemma field (r : AgreesOnSupport A a i f g) (hb : Overlay f A a b b')
    (before : gaugePull U.toOpenManifold g 1 w.field = A)
    (after : gaugePull U.toOpenManifold g 1 w'.field = a.field)
    (out : EqOn w'.field w.field (range i.f \ range g))
    (match0 : gaugePull V.toOpenManifold i.f 1 w.field = b.field) :
    gaugePull V.toOpenManifold i.f 1 w'.field = b'.field := by
  funext y
  by_cases h : ∃ x, f x = y ∧ a.field x ≠ A x
  · obtain ⟨x, rfl, hx⟩ := h
    rw [← cancel (r.piece_localDiffeo x), hb.after,
      BoundaryAction.through (r.piece_localDiffeo x).smoothAt (place_here i _).smoothAt]
    exact (gaugePull_germ _ (r.germ x (.inl hx)) rfl).trans (congrFun after x)
  have e : b'.field y = b.field y :=
    by_contradiction fun hy => h (hb.changes r.piece_localDiffeo hy)
  rw [e, ←match0, cancel (place_here i y)]
  by_cases hy : i.f y ∈ range g
  swap
  · exact out ⟨mem_range_self _, hy⟩
  obtain ⟨x, hx⟩ := hy
  rw [←hx, ←cancel (r.ambient_localDiffeo x), after, before]
  exact by_contradiction fun h' =>
    h ⟨x, i.inj (((r.germ x (.inl h')).eq_of_nhds).trans hx), h'⟩

lemma match_overlay (r : AgreesOnSupport A a i f g) (hb : Overlay f A a b b')
    (hw : Overlay g A a w w')
    (match0 : gaugePull V.toOpenManifold i.f 1 w.field = b.field) :
    gaugePull V.toOpenManifold i.f 1 w'.field = b'.field :=
  r.field hb hw.before hw.after (fun _ h => hw.out h.2) match0

lemma confined (r : AgreesOnSupport A a i f g) (hw : Overlay g A a w w') :
    EqOn w'.field w.field (range i.f)ᶜ := by
  intro x hx
  by_contra h
  obtain ⟨y, rfl, hy⟩ := hw.changes r.ambient_localDiffeo h
  exact hx ⟨_, (r.germ y (.inl hy)).eq_of_nhds⟩

end AgreesOnSupport
end

variable {M : Manifold.Collars.CollaredPiece 2}

/-- Slot on a face. -/
abbrev collarMap (W : Manifold.Collars.CompactPiece 3) (M : Manifold.Collars.CollaredPiece 2)
    (δ : OpenUnit)
    (f : M.inside.X → W.bd.X) (k : OpenUnit → OpenUnit := id) :
    (CylinderMovie.cylinder M).X → (Interior W).X :=
  reversedCollar W δ ∘ Prod.map f k

lemma collarMap_localDiffeo (δ : OpenUnit)
    {f : M.inside.X → W.bd.X}
    (hf : ∀ x, LocalDiffeoAt (Inner M) W.bd f x)
    {k : OpenUnit → OpenUnit} (hk : ∀ t, LocalDiffeoAt openUnitInterval openUnitInterval k t)
    (z) :
    LocalDiffeoAt (Ambient M) (Inner W.toCollaredPiece) (collarMap W M δ f k) z :=
  (wall_here W δ _).comp ((hf _).prod (hk _))

section

variable [HasMovieOperations] {B : OpenManifold 2} {L R : Manifold.Collars.OrientedBody B}
variable {σ : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L R} {c : Gluing}
  {p : PhasedPoints h B}
variable {x x' : EnhancedSewing.PhasedTangle (endAt L p)} {y y' : EnhancedSewing.PhasedTangle
    (endAt R p)}
variable {w : Sheet K (c.join σ p x y)} {δ : OpenUnit}

lemma collarMapL {w' : Sheet K (c.join σ p x' y)} {a : WireMovie K x x'}
    (h : Inserted δ (leftWire (c.pair σ p) y a) w w') :
    Overlay (collarMap W ⟨B, L⟩ δ σ.left.f) (still (decoratedTangle x)) a.val w.val w'.val := by
  have o := overlay_leftWire (c.pair σ p) y a
  rw [(c.embeddings_eq σ p).1] at o
  exact h.overlay.nest (wall_here W δ)
    (fun _ => ((place_here σ.left _).prod localDiffeoAt_id).smoothAt) o

lemma collarMapR {w' : Sheet K (c.join σ p x y')} {a : WireMovie K y y'}
    (h : Inserted δ (rightWire (c.pair σ p) x a) w w') :
    Overlay (collarMap W ⟨B, R⟩ δ σ.right.f) (still (decoratedTangle y)) a.val w.val w'.val := by
  have o := overlay_rightWire (c.pair σ p) x a
  rw [(c.embeddings_eq σ p).2] at o
  exact h.overlay.nest (wall_here W δ)
    (fun _ => ((place_here σ.right _).prod localDiffeoAt_id).smoothAt) o

end

lemma orientHeight_localDiffeo (i : Bool) (u) :
    LocalDiffeoAt openUnitInterval openUnitInterval (orientHeight i) u := by
  cases i
  · exact localDiffeoAt_id
  · exact Skein.PrismEvaluation.localDiffeoAt_flip u

section

variable {b : Background h M} {x y : DecoratedTangle b}

lemma reflected_overlay [HasMovieOperations] (a : Movie K x y) :
    Overlay (U := CylinderMovie.cylinder M) (W := CylinderMovie.cylinder M.neg) (timeMap M backward)
      (still y) a.val (constantPicture K y.opposite) (mirror a).val where
  before := Skein.PrismEvaluation.time_still y Skein.PrismEvaluation.localDiffeoAt_flip
  after := by
    let f := timeMap M backward
    change gaugePull (Ambient M) f 1 (gaugePull (Ambient M) f 1 a.val.field) = _
    funext z
    have h (z) : SmoothAt (Ambient M) (Ambient M) f z :=
      (Skein.PrismEvaluation.timeLocalDiffeoAt _ Skein.PrismEvaluation.localDiffeoAt_flip z).smoothAt
    have e : f ∘ f = id := funext fun z => Prod.ext rfl (orientHeight_invol true z.2)
    rw [BoundaryAction.through (h z) (h _), e, gaugePull_id]
  out := fun z hz => (hz ⟨(z.1, backward z.2), Prod.ext rfl (orientHeight_invol true z.2)⟩).elim
  marks := (List.append_nil _).symm

/-! Uniform germ agreement on an active core after scaling. -/

lemma eventually_agreeOnSupport {X : Type} {f g : (CylinderMovie.cylinder M).X → X}
    (h : ∀ z, f =ᶠ[𝓝 z ×ˢ inwardGerm] g)
    (a : Movie K x y) (u : DecoratedTangle b) (i : Bool) :
    ∀ᶠ δ in inwardGerm, ∀ z, a.val.field z ≠ still u z ∨ z ∈ a.val.centers →
      f ∘ Prod.map id (CollarContraction.pull δ ∘ orientHeight i) =ᶠ[𝓝 z]
      g ∘ Prod.map id (CollarContraction.pull δ ∘ orientHeight i) := by
  obtain ⟨C, hC, h'⟩ := Skein.PrismEvaluation.action_small a u
  have hh :=
    BoundaryAction.tube hC (fun z _ => ((openBasis_nhds z).prod openBasis_inwardGerm) (h z))
  filter_upwards [inwardGerm_down hh] with δ hδ z hz
  have h₁ (t) : ContinuousAt (CollarContraction.pull δ ∘ orientHeight i) t :=
    (LocalDiffeoAt.continuous ((CollarContraction.negative δ).regular _)).comp (orientHeight_localDiffeo i t).continuous
  have h₂ : ContinuousAt (Prod.map id (CollarContraction.pull δ ∘ orientHeight i)) z :=
    continuousAt_fst.prodMk ((h₁ z.2).comp continuousAt_snd)
  exact EventuallyEq.comp_tendsto (hδ _ (CollarContraction.pull_lt ..).le z.1 (h' z hz)) h₂

end

abbrev pieceOuterCollar (s : Manifold.Collars.CornerCut W) (i : Bool) (δ : OpenUnit) :=
  collarMap (piece s i) (outerPiece s i).toCollaredPiece δ (outerInclusion s i)

abbrev outerCollar (s : Manifold.Collars.CornerCut W) (i : Bool) (δ : OpenUnit) :=
  collarMap W (outerPiece s i).toCollaredPiece δ (boundaryInclusion s i)

abbrev pieceSeamCollar (s : Manifold.Collars.CornerCut W) (i : Bool) (δ : OpenUnit) :=
  collarMap (piece s i) s.seam.toCollaredPiece δ (seamInclusion s i) (orientHeight i)

lemma agreesOnSupport_outerInclusion (i : Bool)
    {b : Background h (outerPiece s i).toCollaredPiece} {x y : DecoratedTangle b}
      (a : Movie K x y) :
    ∀ᶠ δ in inwardGerm, AgreesOnSupport (still x) a.val (pieceInclusion s i)
      (pieceOuterCollar s i δ) (outerCollar s i δ) :=
  (eventually_agreeOnSupport (f := (pieceInclusion s i).f ∘ (piece s i).body.innerCollar ∘
        Prod.map (outerInclusion s i) id)
    (g := W.body.innerCollar ∘ Prod.map (boundaryInclusion s i) id)
    (outerInclusion_square s i) a x false).mono fun _ h =>
  ⟨collarMap_localDiffeo _ (outerInclusion_local s i) (fun _ => localDiffeoAt_id),
    collarMap_localDiffeo _ (boundaryInclusion_local s i) (fun _ => localDiffeoAt_id), h⟩

lemma agreesOnSupport_seamInclusion (i : Bool)
    {b : Background h s.seam.toCollaredPiece} {x y : DecoratedTangle b} (a : Movie K x y)
      (u : DecoratedTangle b) :
    ∀ᶠ δ in inwardGerm, AgreesOnSupport (still u) a.val (pieceInclusion s i) (pieceSeamCollar s i δ)
      (cylinderPlacement s i δ).f :=
  (eventually_agreeOnSupport (f := (pieceInclusion s i).f ∘ (piece s i).body.innerCollar ∘
        Prod.map (seamInclusion s i) id)
    (g := collar s ∘ Prod.map id (depth i))
    (seamInclusion_square s i) a u i).mono fun _ h =>
  ⟨collarMap_localDiffeo _ (seamInclusion_local s i) (orientHeight_localDiffeo i),
    place_here _, h⟩

variable [HasMovieOperations] {c : Gluing} {p : Marks h s}
variable {l : LeftTangle s p} {n : RightTangle s p} {x y : SeamTangle s p}

abbrev leftMovie (c : Gluing) (l : LeftTangle s p) (a : WireMovie K x y) :
    WireMovie K (leftPieceWire c l x) (leftPieceWire c l y) :=
  rightWire (c.pair (SeamIsotopy.west s) p) l a

abbrev rightMovie (c : Gluing) (n : RightTangle s p) (a : WireMovie K x y) :
    WireMovie K (rightPieceWire c y n) (rightPieceWire c x n) :=
  leftWire (c.pair (SeamIsotopy.east s) p) n (reflectWire a)

variable {a : WireMovie K x y} {δ : OpenUnit}

lemma pieceSeamCollar_arrive {b b'}
    (h : Inserted δ (leftMovie c l a) b b') :
    Overlay (pieceSeamCollar s false δ) (still (decoratedTangle x)) a.val b.val b'.val :=
  collarMapR h

lemma pieceSeamCollar_depart {b b'}
    (h : Inserted δ (rightMovie c n a) b b') :
    Overlay (pieceSeamCollar s true δ) (still (decoratedTangle y)) a.val b.val b'.val :=
  (collarMapL h).nest (V := SeamCylinder s)
    (collarMap_localDiffeo _ (place_here (SeamIsotopy.east s).left) (fun _ => localDiffeoAt_id))
    (fun _ => (Skein.PrismEvaluation.timeLocalDiffeoAt _ Skein.PrismEvaluation.localDiffeoAt_flip _).smoothAt)
    (reflected_overlay a)

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open Manifold.TransverseHeight

variable {p : Marks h s} {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}

lemma exists_gluing {c : Gluing} (hc : c.PreservesSeam)
    {X : PhasedFilling K s.L (leftPieceWire c l m)} {Y : PhasedFilling K s.R (rightPieceWire c m n)}
    {Z : PhasedFilling K W (whole c l n)}
    (hs : GluedAlongCut (round s) X Y Z)
    {w : Sheet K (whole c l n)} (hw : RepresentsGerms w.val Z.toPhasedDiagram) :
    ∃ (a : Sheet K (leftPieceWire c l m)) (b : Sheet K (rightPieceWire c m n)),
      SeamIsotopy.Straight m w.val ∧ GluesPieces s a.val b.val w.val ∧
        RepresentsGerms a.val X.toPhasedDiagram ∧ RepresentsGerms b.val Y.toPhasedDiagram := by
  obtain ⟨⟨L, R, hl, x, y⟩, hc'⟩ := hs
  let A : UnrestrictedSheet K s.L := ⟨halfField s false w.val.field, X.diagram.list.map toGerm⟩
  let B : UnrestrictedSheet K s.R := ⟨halfField s true w.val.field, Y.diagram.list.map toGerm⟩
  have lA : placedLabels s false A = L.map toGerm := toGerms_map x.1
  have lB : placedLabels s true B = R.map toGerm := toGerms_map y.1
  have hs : GluesPieces s A B w.val := by
    refine ⟨rfl, rfl, ?_⟩
    rw [lA, lB, ← hw.labeledGerms, hl, List.map_append]
  have bA : RepresentsGerms A X.toPhasedDiagram := by
    refine hw.pull_slot (pieceInclusion s false).inj x.2.1 (fun _ _ => congrFun x.2.2 _) x.1 ?_ rfl
      lA
    rw [hl, openings_append, ← openings_map y.1]
    rintro _ ⟨⟨z,rfl⟩,h|h⟩
    · exact h
    · exact (pieceInclusion_apart s false z (image_subset_range _ _ h)).elim
  have bB : RepresentsGerms B Y.toPhasedDiagram := by
    refine hw.pull_slot (pieceInclusion s true).inj y.2.1 (fun _ _ => congrFun y.2.2 _) y.1 ?_ rfl
      lB
    rw [hl, openings_append, ← openings_map x.1]
    rintro _ ⟨⟨z,rfl⟩,h|h⟩
    · exact (pieceInclusion_apart s true z (image_subset_range _ _ h)).elim
    · exact h
  let a : Sheet K (leftPieceWire c l m) :=
    ⟨A, hs.half_left.admissible (admissiblePullback_place (pieceInclusion s false) w.thick) w.thick .refl,
      (scope _).change (closed_and_ends X).2 bA.tail.symm⟩
  let b : Sheet K (rightPieceWire c m n) :=
    ⟨B, hs.half_right.admissible (admissiblePullback_place (pieceInclusion s true) w.thick) w.thick .refl,
      (scope _).change (closed_and_ends Y).2 bB.tail.symm⟩
  refine ⟨a, b, straight_of_halves (a := a) (b := b) hc rfl rfl hs.avoidsLabels ?_, hs, bA, bB⟩
  rw [hw.frame] at hc'
  intro z hz
  refine (mem_closure_iff_frequently.mp (hc' hz)).mono ?_
  rintro _ ⟨h,⟨z,rfl⟩|⟨z,rfl⟩⟩
  · exact ⟨h, pieceInclusion_not_centralSlice s false z⟩
  · exact ⟨h, pieceInclusion_not_centralSlice s true z⟩

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

abbrev SeamEvaluation (J : SewnModule B (round s).toCutTriple HL HR) :=
  BoundaryAction.CutEvaluation K B.gluing (outer s) J.paste

abbrev leftBoundary (s : Manifold.Collars.CornerCut W) := (round s).toCutTriple.leftPage

abbrev rightBoundary (s : Manifold.Collars.CornerCut W) := (round s).toCutTriple.rightPage

def AgreesOnStraight (C : PieceEvaluations P J) (D : SeamEvaluation (K := K) J) :=
  ∀ ⦃p : Marks h s⦄ ⦃l n⦄ (w : Sheet K (whole B.gluing l n)) ⦃m : SeamTangle s p⦄
    (hw : SeamIsotopy.Straight m w.val),
    (D p l n).eval w = C.evaluateStraight w hw

variable [BallRealization]

theorem sealEvaluations (P : GradedEvaluation R) (J : SewnModule B (round s).toCutTriple HL HR)
    (g : GenerationLaws K B.gluing)
    (hQ : ∀ C : PieceEvaluations P J, ∃ D, AgreesOnStraight C D ∧ RespectsSideActions P D ∧
      RespectsPlateMoves P (leftBoundary s) (rightBoundary s) (s := outer s) D)
    (left : FillingEvaluation R s.L HL) (right : FillingEvaluation R s.R HR) :
    Nonempty (EnhancedSewing.CutEvaluation (round s) left right J) := by
  obtain ⟨tl, hl⟩ := boundaryEvaluation (g.movieAction _ _) g.refl P left
  obtain ⟨tr, hr⟩ := boundaryEvaluation (g.movieAction _ _) g.refl P right
  let C : PieceEvaluations P J := ⟨g.rigid, tl, tr⟩
  obtain ⟨D, hd, hW, hP⟩ := hQ C
  obtain ⟨T, hT, t, ht⟩ := g.evaluation hW hP
  refine ⟨⟨t, ?_⟩⟩
  intro p l n m X Y Z hs
  obtain ⟨w, hw⟩ := (sheetPresentation K _).to_generator Z
  obtain ⟨a, b, h, span, bx, by'⟩ := exists_gluing C.rigid hs hw
  erw [← ht w Z hw, hT p l n w, hd w h, C.evaluateStraight_gluesPieces h span,
       ← hl a X bx, ← hr b Y by']
  rfl

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open Skein.SeparatingCut (SignedPerm)

variable {c : Gluing} {p : Marks h s}
variable {l l' : LeftTangle s p} {n n' : RightTangle s p} {m : SeamTangle s p}

/-- Straight representative, already sorted. -/
def GluedStraight (w : Sheet K (whole c l n))
    (a : Sheet K (leftPieceWire c l m)) (b : Sheet K (rightPieceWire c m n)) :=
  SeamIsotopy.Straight m w.val ∧ GluesPieces s a.val b.val w.val

lemma gluedStraight_rep (hc : c.PreservesSeam) (w : Sheet K (whole c l n)) :
    ∃ m : SeamTangle s p, ∃ u v : Sheet K (whole c l n),
      ∃ a : Sheet K (leftPieceWire c l m), ∃ b : Sheet K (rightPieceWire c m n),
       GluedStraight v a b ∧ Motion h 1 w.val u.val ∧ ∃ z, SignedPermutation u.val z v.val := by
  obtain ⟨_, hd⟩ := (productBoundaryCollar hc l n).exists
  obtain ⟨_, ⟨q⟩⟩ := some_sliceEvaluation hd w
  obtain ⟨v, e, hv, hs⟩ := q.straight.sort hc
  exact ⟨_, _, v, _, _, ⟨hv, hs⟩, q.retimed.motion hd, _, e⟩

lemma classOf_eq_smul_gluedStraight (hc : c.PreservesSeam) (w : Sheet K (whole c l n)) :
    ∃ m : SeamTangle s p, ∃ v : Sheet K (whole c l n),
      ∃ a : Sheet K (leftPieceWire c l m), ∃ b : Sheet K (rightPieceWire c m n),
       GluedStraight v a b ∧ ∃ z : ℂ, classOf w = z • classOf v :=
  let ⟨_, _, _, _, _, hv, hm, _, e⟩ := gluedStraight_rep hc w
  ⟨_, _, _, _, hv, _, (classOf_respectsRelations.motion hm).trans
      (classOf_respectsRelations.signedPermutation e)⟩

abbrev AgreesOffPiece (s : Manifold.Collars.CornerCut W) (i : Bool) (u v : UnrestrictedSheet K W) :=
  EqOn v.field u.field (pieceInterior s i)ᶜ

lemma other_field (i : Bool) {u v : UnrestrictedSheet K W} (h : AgreesOffPiece s i u v) :
    halfField s (!i) v.field = halfField s (!i) u.field := by
  funext x
  apply gaugePull_mono
  apply h
  cases i
  · exact pieceInclusion_apart s true x
  · exact pieceInclusion_apart s false x

lemma Straight.pieceInterior (hc : c.PreservesSeam) {u : UnrestrictedSheet K W}
    (hu : SeamIsotopy.Straight m u)
    {v : Sheet K (whole c l n)}
    {a : Sheet K (leftPieceWire c l m)} {b : Sheet K (rightPieceWire c m n)}
    {i : Bool} (hw : AgreesOffPiece s i u v.val)
    (ha : halfField s false v.val.field = a.val.field)
    (hb : halfField s true v.val.field = b.val.field)
    (hp : v.val.labeledGerms.Perm (placedLabels s false a.val ++ placedLabels s true b.val)) :
    SeamIsotopy.Straight m v.val := by
  refine ⟨?_, (puncturedProductCollar_of_halves hc ha hb).mono ?_⟩
  · rw [disjoint_right]
    rintro _ ⟨j, hj, rfl⟩
    exact (List.mem_append.mp (hp.mem_iff.mp hj)).elim
      (fun h => over_avoidsLabels (over_placedLabels h)) (fun h => over_avoidsLabels (over_placedLabels h))
  intro t ht x
  by_cases hz : t = 0
  · subst t
    exact Eq.trans (gaugePull_mono (hw (centralSlice_not_pieceInclusion s x i)))
      (hu.center.self_of_nhds x)
  exact ht hz x

namespace GluedStraight

variable {u : Sheet K (whole c l n)}
variable {a : Sheet K (leftPieceWire c l m)} {b : Sheet K (rightPieceWire c m n)}

lemma leftAction (hc : c.PreservesSeam) (hu : GluedStraight u a b)
    {v : Sheet K (whole c l' n)} {a' : Sheet K (leftPieceWire c l' m)}
    (hw : AgreesOffPiece s false u.val v.val)
    (ha : halfField s false v.val.field = a'.val.field)
    (hp : v.val.labeledGerms = placedLabels s false a'.val ++ placedLabels s true b.val) :
    GluedStraight v a' b :=
  let hb := (other_field false hw).trans hu.2.right
  ⟨hu.1.pieceInterior hc hw ha hb (by rw [hp]), ha, hb, hp⟩

lemma rightAction (hc : c.PreservesSeam) (hu : GluedStraight u a b)
    {v : Sheet K (whole c l n')} {b' : Sheet K (rightPieceWire c m n')}
    (hw : AgreesOffPiece s true u.val v.val)
    (hb : halfField s true v.val.field = b'.val.field)
    (hp : v.val.labeledGerms = placedLabels s false a.val ++ placedLabels s true b'.val) :
    GluedStraight v a b' :=
  let ha := (other_field true hw).trans hu.2.left
  ⟨hu.1.pieceInterior hc hw ha hb (by rw [hp]), ha, hb, hp⟩

variable [HasMovieOperations] {δ : OpenUnit}

lemma leftAction_insert (hc : c.PreservesSeam) (hu : GluedStraight u a b)
    {v : Sheet K (whole c l' n)} {a' : Sheet K (leftPieceWire c l' m)}
    {k : WireMovie K l l'}
    (hv : Inserted δ (leftWire (c.pair (outer s) p) n k) u v)
    (ha : Inserted δ (leftWire (c.pair (SeamIsotopy.west s) p) m k) a a')
    (hd : AgreesOnSupport (still (decoratedTangle l)) k.val (pieceInclusion s false)
        (pieceOuterCollar s false δ) (outerCollar s false δ)) :
    GluedStraight v a' b := by
  refine hu.leftAction hc (hd.confined (collarMapL hv))
    (hd.match_overlay (collarMapL ha) (collarMapL hv) hu.2.left) ?_
  have e : placedLabels s false a'.val =
      mapLabels _ (outerCollar s false δ) k.val ++ placedLabels s false a.val :=
    hd.placedLabels k.admissible (collarMapL ha)
  rw [(collarMapL hv).marks, e, hu.2.pins, List.append_assoc]
  rfl

lemma rightAction_insert (hc : c.PreservesSeam) (hu : GluedStraight u a b)
    {v : Sheet K (whole c l n')} {b' : Sheet K (rightPieceWire c m n')}
    {k : WireMovie K n n'}
    (hv : Inserted δ (rightWire (c.pair (outer s) p) l k) u v)
    (hb : Inserted δ (rightWire (c.pair (SeamIsotopy.east s) p) m.minus k) b b')
    (hd : AgreesOnSupport (still (decoratedTangle n)) k.val (pieceInclusion s true)
        (pieceOuterCollar s true δ) (outerCollar s true δ)) :
    ∃ v' : Sheet K (whole c l n'), SignedPermutation v.val (CategoryTheory.BigradedDG.koszulSign
        (CylinderMovie.degree k) a.val.degree) v'.val ∧ GluedStraight v' a b' := by
  have e : placedLabels s true b'.val =
      mapLabels _ (outerCollar s true δ) k.val ++ placedLabels s true b.val :=
    hd.placedLabels k.admissible (collarMapR hb)
  have f :
      SignedPerm LabeledGerm.gradeZ v.val.labeledGerms (placedLabels s false a.val ++ placedLabels s
          true b'.val)
      (CategoryTheory.BigradedDG.koszulSign (CylinderMovie.degree k) a.val.degree) := by
    rw [(collarMapR hv).marks, hu.2.pins, e, ←List.append_assoc, ←List.append_assoc]
    exact (listVia_seamCollar k a.val (outerCollar s true δ) _).suffixWith _
  refine ⟨restoreGerms v f.perm, ⟨rfl, f⟩, ?_⟩
  have he := hd.confined (collarMapR hv)
  have hk := hd.match_overlay (collarMapR hb) (collarMapR hv) hu.2.right
  exact hu.rightAction hc he hk rfl

end GluedStraight

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

lemma accepts_change {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} (I : MovieAction K h W)
    {H : Morita.LeftModule (r.C (boundarySite h W))} {f : SheetEvaluation K H x}
      {g : SheetEvaluation K H y}
    {a : WireMovie K x y} {w v : Sheet K x} {z : ℂ}
    (e : classOf w = z • classOf v) (h : SheetEvaluation.PreservesInsertion P f g a v) :
    SheetEvaluation.PreservesInsertion P f g a w := by
  rw [SheetEvaluation.preservesInsertion_iff I, e, map_smul, map_smul,
      (SheetEvaluation.preservesInsertion_iff I).mp h,
    ← f.linear_evaluates w, e, map_smul, f.linear_evaluates, map_smul]

namespace PieceEvaluations

variable (C : PieceEvaluations P J)
variable (a : Sheet K (leftPieceWire B.gluing l m)) (b : Sheet K (rightPieceWire B.gluing m n))

lemma evaluate_leftAction {a' : Sheet K (leftPieceWire B.gluing l' m)}
    {k : WireMovie K l l'} {δ : OpenUnit}
    (ha : Inserted δ (leftWire (B.gluing.pair (SeamIsotopy.west s) p) m k) a a') :
    C.pairEvaluations m a' b =
      P.evaluate (leftWire (B.gluing.pair (outer s) p) n k) ▷ C.pairEvaluations m a b := by
  have e := C.left.eval_inserted ha
  rw [P.left] at e
  refine (congrArg (fun z => J.pairing l' n m z (C.right.eval b)) e).trans ?_
  rw [P.left]
  exact J.pairing_left (C.left.eval a) (C.right.eval b) (P.evaluate k)

lemma evaluate_rightAction {b' : Sheet K (rightPieceWire B.gluing m n')}
    {k : WireMovie K n n'} {δ : OpenUnit}
    (hb : Inserted δ (rightWire (B.gluing.pair (SeamIsotopy.east s) p) m.minus k) b b') :
    C.pairEvaluations m a b' =
      CategoryTheory.BigradedDG.koszulSign (CylinderMovie.degree k) a.val.degree •
        (P.evaluate (rightWire (B.gluing.pair (outer s) p) l k) ▷ C.pairEvaluations m a b) := by
  have e := C.right.eval_inserted hb
  rw [P.right] at e
  refine (congrArg (fun z => J.pairing l n' m (C.left.eval a) z) e).trans ?_
  rw [P.right]
  have h := J.pairing_right (i := a.val.degree) (j := b.val.degree) (k := CylinderMovie.degree k)
    (l := l) (m := m) (n := n) (n' := n') (x := C.left.eval a)
    (y := C.right.eval b) (a := P.evaluate k) (P.grading k) ((C.left.sheetEvaluation _).degree a) ((C.right.sheetEvaluation _).degree b)

  dsimp only [round, Manifold.Collars.CompactPiece.toCollaredPiece] at h ⊢
  exact h

end PieceEvaluations

namespace AgreesOnStraight

variable {C : PieceEvaluations P J} {D : SeamEvaluation (K := K) J}
variable {a : Sheet K (leftPieceWire B.gluing l m)} {b : Sheet K (rightPieceWire B.gluing m n)}
variable {w : Sheet K (whole B.gluing l n)}

lemma evaluate_pair (h : AgreesOnStraight C D) (hw : GluedStraight w a b) :
    (D p l n).eval w = C.pairEvaluations m a b :=
  (h w hw.1).trans (C.evaluateStraight_gluesPieces hw.1 hw.2)

variable (I : ∀ V, MovieAction K h V)
include I

lemma accepts_leftAction (hd : AgreesOnStraight C D) (hw : GluedStraight w a b)
    (k : WireMovie K l l') :
    SheetEvaluation.PreservesInsertion P (D p l n) (D p l' n)
      (leftWire (B.gluing.pair (outer s) p) n k) w := by
  apply SheetEvaluation.preservesInsertion_of_nearBoundary
  filter_upwards [collaredThrough a, nearBoundary_eq.symm ▸ agreesOnSupport_outerInclusion
      (s := s) false k]
    with δ ha hh v hv
  obtain ⟨_, hp⟩ := (I s.L).fill (leftWire (B.gluing.pair (SeamIsotopy.west s) p) m k) a δ ha
  rw [hd.evaluate_pair hw, hd.evaluate_pair (hw.leftAction_insert C.rigid hv hp hh)]
  exact C.evaluate_leftAction _ _ hp

lemma accepts_rightAction (hd : AgreesOnStraight C D) (hw : GluedStraight w a b)
    (k : WireMovie K n n') :
    SheetEvaluation.PreservesInsertion P (D p l n) (D p l n')
      (rightWire (B.gluing.pair (outer s) p) l k) w := by
  apply SheetEvaluation.preservesInsertion_of_nearBoundary
  filter_upwards [collaredThrough b, nearBoundary_eq.symm ▸ agreesOnSupport_outerInclusion
      (s := s) true k]
    with δ hb hh v hv
  obtain ⟨_, hp⟩ := (I s.R).fill (rightWire (B.gluing.pair (SeamIsotopy.east s) p) m.minus k) b δ hb
  obtain ⟨_, e, hs⟩ := hw.rightAction_insert C.rigid hv hp hh
  rw [hd.evaluate_pair hw, (D p l n').honest.signedPermutation e, hd.evaluate_pair hs,
      C.evaluate_rightAction _ _ hp,
    smul_smul, CategoryTheory.BigradedDG.koszulSign_sq, one_smul]

theorem pieceActions (hd : AgreesOnStraight C D) : RespectsSideActions P D where
  left _ _ _ _ k w :=
    let ⟨_, _, _, _, h, _, e⟩ := classOf_eq_smul_gluedStraight C.rigid w
    accepts_change (I W) e (hd.accepts_leftAction I h k)
  right _ _ _ _ k w :=
    let ⟨_, _, _, _, h, _, e⟩ := classOf_eq_smul_gluedStraight C.rigid w
    accepts_change (I W) e (hd.accepts_rightAction I h k)

end AgreesOnStraight

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

lemma unmirror_back [HasMovieOperations] {t : PhasedSite h} {x y : EnhancedSewing.PhasedTangle t}
    (a : WireMovie K x y) : unmirror (s := t) (reflectWire a) = a := by
  apply Subtype.ext
  rw [unmirror_eq]
  refine GermDiagram.ext (reflected_overlay a).after ?_
  let f := timeMap t.piece backward
  change (a.val.labeledGerms.map (LabeledGerm.map (U := CylinderMovie.cylinder t.piece)
        (CylinderMovie.cylinder t.minus.piece) f)).map
    (LabeledGerm.map (U := CylinderMovie.cylinder t.minus.piece) (CylinderMovie.cylinder t.piece) f) = a.val.labeledGerms
  have e : f ∘ f = id := funext fun z => Prod.ext rfl (orientHeight_invol true z.2)
  rw [List.map_map, ←LabeledGerm.map_comp, e, LabeledGerm.map_id, List.map_id]

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

attribute [local irreducible] PhasedCategories.unrev

lemma evaluation_reflect {t : PhasedSite h} {x y : EnhancedSewing.PhasedTangle t}
    (P : GradedEvaluation R) (a : WireMovie K x y) :
    Morita.opposite _ (P.evaluate a) = (r.unrev t).mapCohomology (P.evaluate (reflectWire a)) := by
  have e := P.unmirror_evaluate (s := t) (reflectWire a)
  rw [unmirror_back] at e
  exact e

variable {p : Marks h s} {l : LeftTangle s p} {n : RightTangle s p}

namespace PieceEvaluations

variable (C : PieceEvaluations P J) {x y : SeamTangle s p}

lemma balance (a : WireMovie K x y)
    (b : Sheet K (leftPieceWire B.gluing l x)) (c : Sheet K (rightPieceWire B.gluing y n))
    (b' : Sheet K (leftPieceWire B.gluing l y)) (c' : Sheet K (rightPieceWire B.gluing x n))
    (hb : C.left.eval b' = P.evaluate (leftMovie B.gluing l a) ▷ C.left.eval b)
    (hc : C.right.eval c' = P.evaluate (rightMovie B.gluing n a) ▷ C.right.eval c) :
    C.pairEvaluations y b' c = koszulSign (CylinderMovie.degree a) b.val.degree • C.pairEvaluations
      x b c' := by
  rw [leftMovie, P.right] at hb
  rw [rightMovie, P.left] at hc
  refine (congrArg (fun z => J.pairing l n y z (C.right.eval c)) hb).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => _ • J.pairing l n x (C.left.eval b) z) hc.symm)
  exact J.pairing_balance (P.grading a) ((C.left.sheetEvaluation _).degree b) _ _
    (evaluation_reflect P a)

end PieceEvaluations

open SliceInterpolation

variable {d e : OpenUnit} {t : Bool → Band}

namespace RegularSliceComparison

variable {c : Gluing} {w : Sheet K (whole c l n)}
variable (q : RegularSliceComparison d e w t)

abbrev CompatiblePlacement (δ : OpenUnit) (i : Bool) :=
  AgreesOnSupport (stillField (q.sliceTangle i)) q.seamMovie.val (pieceInclusion s i)
    (pieceSeamCollar s i δ) (cylinderPlacement s i δ).f

omit [HasMovieOperations] in
lemma compatiblePlacement (i : Bool) : ∀ᶠ δ in inwardGerm, q.CompatiblePlacement δ i :=
  agreesOnSupport_seamInclusion i q.seamMovie (decoratedTangle (q.sliceTangle i))

omit [HasMovieOperations] in
lemma restrict_retimed (i : Bool) {δ : BoundedWidth e} (hd : q.CompatiblePlacement δ.val i)
    {b' : Sheet K (pieceBoundary c l n (q.sliceTangle (!i)) i)}
    (hb : Skein.PrismEvaluation.Overlay (pieceSeamCollar s i δ.val) (stillField (q.sliceTangle i)) q.seamMovie.val
      (q.pieceSheet i).val b'.val) :
    halfField s i (q.retimedSheet δ (!i)).val.field = b'.val.field ∧
      placedLabels s i b'.val = q.placedMovieLabels δ i ++ q.placedPieceLabels i :=
  ⟨hd.field hb (q.short_field δ i) (q.long_field δ i)
      (fun _ h => q.field_same δ i h.1 h.2) (q.pieceSheet_field δ i),
    hd.placedLabels q.seamMovie.admissible hb⟩

end RegularSliceComparison

namespace PieceEvaluations

variable {w : Sheet K (whole B.gluing l n)}
variable (C : PieceEvaluations P J) (q : RegularSliceComparison d e w t) {z : ℂ}
  {δ : BoundedWidth e}

lemma evaluateSlice_high (hz : q.PermutesLabels z) (hd : q.CompatiblePlacement δ.val false)
    {b} (hb : Inserted δ.val (leftMovie B.gluing l q.seamMovie) (q.pieceSheet false) b) :
    C.evaluateSlice (q.sliceEvaluation δ true) = z • C.pairEvaluations (q.sliceTangle true) b
      (q.pieceSheet true) := by
  obtain ⟨hp, hl⟩ := q.restrict_retimed false hd (pieceSeamCollar_arrive hb)
  refine C.evaluateStraight_via (q.straight δ true) b (q.pieceSheet true) hp
    (q.pieceSheet_field δ true) ?_
  rw [hl]
  exact q.via_high hz δ

lemma evaluateSlice_low (hz : q.PermutesLabels z) (hd : q.CompatiblePlacement δ.val true)
    {c} (hc : Inserted δ.val (rightMovie B.gluing n q.seamMovie) (q.pieceSheet true) c) :
    C.evaluateSlice (q.sliceEvaluation δ false) = (z * q.interchangeSign) • C.pairEvaluations
      (q.sliceTangle false) (q.pieceSheet false) c := by
  obtain ⟨hp, hl⟩ := q.restrict_retimed true hd (pieceSeamCollar_depart hc)
  refine C.evaluateStraight_via (q.straight δ false) (q.pieceSheet false) c
    (q.pieceSheet_field δ false) hp ?_
  rw [hl]
  exact q.via_low hz δ

variable (I : ∀ V, MovieAction K h V)

include I

lemma compare (hl : q.CompatiblePlacement δ.val false) (hr : q.CompatiblePlacement δ.val true)
    (rl : CollaredThrough (q.pieceSheet false) δ.val) (rr : CollaredThrough
        (q.pieceSheet true) δ.val) :
    C.evaluateSlice (q.sliceEvaluation δ true) = C.evaluateSlice (q.sliceEvaluation δ false) := by
  obtain ⟨_, hz⟩ := q.exists_permutationSign
  obtain ⟨b, hb⟩ := (I s.L).fill (leftMovie B.gluing l q.seamMovie) _ _ rl
  obtain ⟨c, hc⟩ := (I s.R).fill (rightMovie B.gluing n q.seamMovie) _ _ rr
  rw [C.evaluateSlice_high q hz hl hb, C.evaluateSlice_low q hz hr hc, mul_smul]
  exact congrArg _ (C.balance q.seamMovie _ _ _ _ (C.left.eval_inserted hb) (C.right.eval_inserted hc))

include q in
lemma compare_regularSliceComparison (pm : C.StraightIsotopyInvariant)
    (x : SliceEvaluation d w (t false)) (y : SliceEvaluation d w (t true)) :
    C.evaluateSlice x = C.evaluateSlice y := by
  have r i := nearBoundary_eq ▸ collaredThrough (q.pieceSheet i)
  obtain ⟨δ, hδ, hl, hr, rl, rr⟩ := ((eventually_le_atBot e).and ((q.compatiblePlacement false).and
    ((q.compatiblePlacement true).and ((r false).and (r true))))).exists
  rw [pm.evaluateSlice_eq_of_sameHeight q.productBoundaryCollar x (q.sliceEvaluation ⟨δ, hδ⟩ false),
      pm.evaluateSlice_eq_of_sameHeight q.productBoundaryCollar y (q.sliceEvaluation ⟨δ, hδ⟩ true)]
  exact (C.compare q I hl hr rl rr).symm

lemma compare_lt (pm : C.StraightIsotopyInvariant) (hd : ProductBoundaryCollar B.gluing l n d)
    {u v : Band}
    (lt : u < v) (x : SliceEvaluation d w u) (y : SliceEvaluation d w v) :
    C.evaluateSlice x = C.evaluateSlice y := by
  let t (i : Bool) := if i then v else u
  have ht : ∀ i, t i ∈ SeamIsotopy.openBand d
    | false => x.inside
    | true => y.inside
  have hr : ∀ i, RegularSlice s w.val (t i)
    | false => x.regular
    | true => y.regular
  obtain ⟨_, ⟨q⟩⟩ := regularSliceComparison C.rigid hd ht lt hr
  exact C.compare_regularSliceComparison q I pm x y

theorem two_cuts (pm : C.StraightIsotopyInvariant) : C.IndependentOfSlice := by
  intro p l n d hd w u v x y
  rcases lt_trichotomy u v with h|rfl|h
  · exact C.compare_lt I pm hd h x y
  · exact pm.evaluateSlice_eq_of_sameHeight hd x y
  · exact (C.compare_lt I pm hd h y x).symm

end PieceEvaluations

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

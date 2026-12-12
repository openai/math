import OAI.Geometry.ExoticSphere.Excision.PieceInclusions
import OAI.Geometry.Skein.BoundaryAction
import OAI.Geometry.Skein.SeamRestriction

/-!
Uniform collars on both pieces give a product neighborhood of the seam.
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

abbrev WestCell (s : Manifold.Collars.CornerCut W) := (outerPiece s false).toCollaredPiece.cell

abbrev EastCell (s : Manifold.Collars.CornerCut W) := (outerPiece s true).toCollaredPiece.cell

abbrev seamPiece (s : Manifold.Collars.CornerCut W) := s.seam.toCollaredPiece.cell

abbrev Marks (h : PhaseMode) (s : Manifold.Collars.CornerCut W) := PhasedPoints h s.seam.bd

abbrev LeftTangle (s : Manifold.Collars.CornerCut W) (p : Marks h s) :=
  EnhancedSewing.PhasedTangle (endAt (WestCell s) p)

abbrev RightTangle (s : Manifold.Collars.CornerCut W) (p : Marks h s) :=
  EnhancedSewing.PhasedTangle (endAt (EastCell s) p)

abbrev SeamTangle (s : Manifold.Collars.CornerCut W) (p : Marks h s) :=
  EnhancedSewing.PhasedTangle (endAt (seamPiece s) p)

variable {p : Marks h s}

abbrev whole (c : Gluing) (l : LeftTangle s p) (n : RightTangle s p) :
    EnhancedSewing.PhasedTangle (boundarySite h W) :=
  c.join (outer s) p l n

abbrev leftPieceWire (c : Gluing) (l : LeftTangle s p) (m : SeamTangle s p) := c.join (west s) p l m

abbrev rightPieceWire (c : Gluing) (m : SeamTangle s p) (n : RightTangle s p) :=
  c.join (east s) p m.minus n

def pieceBoundary (c : Gluing) (l : LeftTangle s p) (n : RightTangle s p) (m : SeamTangle s p) :
    (i : Bool) → EnhancedSewing.PhasedTangle (boundarySite h (piece s i))
  | false => leftPieceWire c l m
  | true => rightPieceWire c m n

abbrev marksField {b : OpenManifold 2} (p : PhasedPoints h b) : Field b :=
  makeField p.points.w p.phase

section Sutures
variable {b : OpenManifold 2} {p' : PhasedPoints h b} {L M : Manifold.Collars.OrientedBody b}
  {Y : Manifold.Collars.OrientedManifold 3}

abbrev MatchesEnds (x : EnhancedSewing.PhasedTangle (endAt L p')) (t : OpenUnit) :=
  ∀ z, MatchesBoundary ⟨b, L⟩ (marksField p') (decoratedTangle x).field (z, t)

lemma matchesEnds (x : EnhancedSewing.PhasedTangle (endAt L p')) :
    ∀ᶠ t in inwardGerm, MatchesEnds x t :=
  nearBoundary_eq ▸ eventually_edge_iff.mp (decoratedTangle x).collar

variable {ι : Type*} {I : Set ι}

abbrev UniformEnds (I : Set ι) (x : ι → EnhancedSewing.PhasedTangle (endAt L p')) :=
  ∀ᶠ t in inwardGerm, ∀ j ∈ I, MatchesEnds (x j) t

lemma uniformEnds (I : Set ι) (x : EnhancedSewing.PhasedTangle (endAt L p')) :
    UniformEnds I (fun _ => x) :=
  (matchesEnds x).mono fun _ h _ _ => h

abbrev ProductBoundary (f : b.X × Band → Y.X) (p' : PhasedPoints h b)
    (x : EnhancedSewing.PhasedTangle (closedSite h Y)) (t : Band) :=
  ∀ z, gaugePull (b.prod openBand) f 1 (decoratedTangle x).field (z, t) =
    gaugePull (b.prod openBand) Prod.fst 1 (marksField p') (z, t)

lemma productBoundary {c : Gluing} (hc : c.PreservesSeam) (σ : Manifold.Collars.OrientedCut Y L M)
    {x : ι → EnhancedSewing.PhasedTangle (endAt L p')} {y : ι → EnhancedSewing.PhasedTangle
        (endAt M p')}
    (hx : UniformEnds I x) (hy : UniformEnds I y) :
    ∀ᶠ t in 𝓝 (0 : Band), ∀ j ∈ I, ProductBoundary σ.tube p' (c.join σ p' (x j) (y j)) t := by
  obtain ⟨d, hd⟩ := inwardGerm_iff.mp (hx.and hy)
  have z : |(0:Band).val| < d.val := by rw [show (0:Band).val = 0 from rfl,abs_zero]; exact d.2.1
  filter_upwards [continuous_subtype_val.abs.continuousAt.eventually (eventually_lt_nhds z)]
    with t ht j hj z
  by_cases h : t = 0
  · rw [h]
    exact hc ..
  obtain ⟨i, u, rfl⟩ := depth_span t h
  rw [depth_abs] at ht
  cases i
  · exact (σ.from_left (c.restrict_left ..) _ _ u).mpr ((hd u ht).1 j hj z)
  · exact (σ.from_right (c.restrict_right ..) _ _ u).mpr ((hd u ht).2 j hj z)

end Sutures

variable (c : Gluing) (l : LeftTangle s p) (n : RightTangle s p) (m : SeamTangle s p) (i : Bool)

lemma seamInclusion_field :
    gaugePull (Inner s.seam.toCollaredPiece) (seamInclusion s i) 1
      (decoratedTangle (pieceBoundary c l n m i)).field = (decoratedTangle m).field := by
  cases i
  · exact c.restrict_right (west s) p l m
  · exact c.restrict_left (east s) p m.minus n

lemma outerInclusion_field :
    gaugePull (Inner (outerPiece s i).toCollaredPiece) (outerInclusion s i) 1
      (decoratedTangle (pieceBoundary c l n m i)).field =
      gaugePull (Inner (outerPiece s i).toCollaredPiece) (boundaryInclusion s i) 1
        (decoratedTangle (whole c l n)).field := by
  cases i
  · exact (c.restrict_left (west s) p l m).trans (c.restrict_left (outer s) p l n).symm
  · exact (c.restrict_right (east s) p m.minus n).trans (c.restrict_right (outer s) p l n).symm

variable {c l n m i}

lemma pieceBoundary_productBoundary {ι : Type*} {I : Set ι} (hc : c.PreservesSeam)
    {m : ι → SeamTangle s p}
    (hm : UniformEnds I m) (l : LeftTangle s p) (n : RightTangle s p) (i : Bool) :
    ∀ᶠ t in 𝓝 (0 : Band), ∀ j ∈ I,
      ProductBoundary (Y := (piece s i).toCollaredPiece.orientedBoundary)
        (SeamIsotopy.through s i) p (pieceBoundary c l n (m j) i) t := by
  cases i
  · exact SeamIsotopy.productBoundary hc (west s) (uniformEnds I l) hm
  · exact SeamIsotopy.productBoundary (x := fun j => (m j).minus) hc (east s) hm (uniformEnds I n)

lemma whole_productBoundary (hc : c.PreservesSeam) (l : LeftTangle s p) (n : RightTangle s p) :
    ∀ᶠ t in 𝓝 (0 : Band), ProductBoundary (Y := W.toCollaredPiece.orientedBoundary) (outer s).tube p
      (whole c l n) t :=
  (SeamIsotopy.productBoundary hc (outer s) (uniformEnds univ l) (uniformEnds univ n)).mono fun _
    h => h () trivial

abbrev SeamCollar (s : Manifold.Collars.CornerCut W) := (Inner s.seam.toCollaredPiece).prod openBand

lemma collar_localDiffeo (s : Manifold.Collars.CornerCut W) (z) :
    LocalDiffeoAt (SeamCollar s) (Inner W.toCollaredPiece) (collar s) z :=
  collar_local s z

lemma depth_localDiffeo (i : Bool) (t) :
    LocalDiffeoAt openUnitInterval openBand (depth i) t := depth_local i t

lemma seamInclusion_localDiffeo (s : Manifold.Collars.CornerCut W) (i : Bool) (x) :
    LocalDiffeoAt (Inner s.seam.toCollaredPiece) (piece s i).bd (seamInclusion s i) x :=
  seamInclusion_local s i x

lemma outerInclusion_localDiffeo (s : Manifold.Collars.CornerCut W) (i : Bool) (x) :
    LocalDiffeoAt (Inner (outerPiece s i).toCollaredPiece) (piece s i).bd (outerInclusion s i) x :=
  outerInclusion_local s i x

lemma boundaryInclusion_localDiffeo (s : Manifold.Collars.CornerCut W) (i : Bool) (x) :
    LocalDiffeoAt (Inner (outerPiece s i).toCollaredPiece) W.bd (boundaryInclusion s i) x :=
  boundaryInclusion_local s i x

lemma through_localDiffeo (s : Manifold.Collars.CornerCut W) (i : Bool) (z) :
    LocalDiffeoAt (s.seam.bd.prod openBand) (piece s i).bd (SeamIsotopy.through s i) z :=
  through_local s i z

abbrev collarField (s : Manifold.Collars.CornerCut W) (a : Field (Inner W.toCollaredPiece)) :=
  gaugePull (SeamCollar s) (collar s) 1 a

abbrev seamField (m : SeamTangle s p) :=
  gaugePull (SeamCollar s) Prod.fst 1 (decoratedTangle m).field

abbrev halfField (s : Manifold.Collars.CornerCut W) (i : Bool)
    (a : Field (Inner W.toCollaredPiece)) :=
  gaugePull (Inner (piece s i).toCollaredPiece) (pieceInclusion s i).f 1 a

abbrev AgreesAtSeam (m : SeamTangle s p) (a : Field (Inner W.toCollaredPiece))
    (x : (SeamCollar s).X) :=
  collarField s a x = seamField m x

abbrev AgreesAtBoundary (x : EnhancedSewing.PhasedTangle (boundarySite h W))
    (a : Field (Inner W.toCollaredPiece)) (z) :=
  stripLook a z = BoundaryAction.productBoundary x z

abbrev MatchesPieceBoundary (c : Gluing) (l : LeftTangle s p) (n : RightTangle s p)
    (m : SeamTangle s p)
    (i : Bool) (a : Field (Inner W.toCollaredPiece)) :=
  AgreesAtBoundary (pieceBoundary c l n m i) (halfField s i a)

section Probe
variable {d : PointedManifold}

abbrev isLocalDiffeo {k : ℕ} {A : OpenManifold k} (x : SmoothProbe d A) :=
  LocalDiffeoAt d.P A x.f d.base

abbrev boundaryPlot {k : ℕ} (U : Manifold.Collars.CollaredPiece k)
    (x : SmoothProbe d (CollarDomain U)) :=
  x.via (strip_here U x.imagePoint).smoothAt

abbrev collarPlot (s : Manifold.Collars.CornerCut W) (x : SmoothProbe d (SeamCollar s)) :=
  x.via (collar_localDiffeo s x.imagePoint).smoothAt

abbrev piecePlot (s : Manifold.Collars.CornerCut W) (i : Bool)
    (x : SmoothProbe d (Inner (piece s i).toCollaredPiece)) :=
  x.via (place_here (pieceInclusion s i) x.imagePoint).smoothAt

lemma edge_iff {x : EnhancedSewing.PhasedTangle (boundarySite h W)}
    {a : Field (Inner W.toCollaredPiece)}
    (z : SmoothProbe d (CollarDomain W.toCollaredPiece)) (hz : isLocalDiffeo z) :
    AgreesAtBoundary x a z.imagePoint ↔ (boundaryPlot W.toCollaredPiece z).pullbackAt a =
      z.fst.pullbackAt (decoratedTangle x).field := by
  refine ⟨fun h => z.across (strip_here ..).smoothAt smoothAt_fst h, fun h => z.recover hz ?_⟩
  exact (z.pullbackAt_comp (strip_here ..).smoothAt a).trans
    (h.trans (z.pullbackAt_comp smoothAt_fst (decoratedTangle x).field).symm)

lemma center_iff {a : Field (Inner W.toCollaredPiece)}
    (z : SmoothProbe d (SeamCollar s)) (hz : isLocalDiffeo z) :
    AgreesAtSeam m a z.imagePoint ↔ (collarPlot s z).pullbackAt a = z.fst.pullbackAt
      (decoratedTangle m).field := by
  refine ⟨fun h => z.across (collar_localDiffeo ..).smoothAt smoothAt_fst h,
      fun h => z.recover hz ?_⟩
  exact (z.pullbackAt_comp (collar_localDiffeo ..).smoothAt a).trans
    (h.trans (z.pullbackAt_comp smoothAt_fst (decoratedTangle m).field).symm)

lemma half_pullback (a : Field (Inner W.toCollaredPiece))
    (z : SmoothProbe d (Inner (piece s i).toCollaredPiece)) :
    z.pullbackAt (halfField s i a) = (piecePlot s i z).pullbackAt a :=
  z.pullbackAt_comp (place_here (pieceInclusion s i) _).smoothAt a

lemma matchesPieceBoundary_iff {a : Field (Inner W.toCollaredPiece)}
    (z : SmoothProbe d (CollarDomain (piece s i).toCollaredPiece)) (hz : isLocalDiffeo z) :
    MatchesPieceBoundary c l n m i a z.imagePoint ↔
      (piecePlot s i (boundaryPlot (piece s i).toCollaredPiece z)).pullbackAt a =
        z.fst.pullbackAt (decoratedTangle (pieceBoundary c l n m i)).field := by
  rw [←half_pullback]
  exact edge_iff z hz

end Probe

lemma seamInclusion_match (c : Gluing) (l : LeftTangle s p) (n : RightTangle s p) (i : Bool)
    (x : s.seam.toCollaredPiece.inside.X) :
    ∀ᶠ z in 𝓝 x ×ˢ inwardGerm, ∀ m a,
      MatchesPieceBoundary c l n m i a (seamInclusion s i z.1, z.2) ↔ AgreesAtSeam m a
        (z.1, depth i z.2) := by
  filter_upwards [((openBasis_nhds x).prod openBasis_inwardGerm)
      (seamInclusion_square s i x)] with z he m a
  let P := SmoothProbe.self ((Inner s.seam.toCollaredPiece).prod openUnitInterval) z
  let L := (P.fst.via (seamInclusion_localDiffeo s i _).smoothAt).pair P.snd
  let R := P.fst.pair (P.snd.via (depth_localDiffeo i _).smoothAt)
  have hL : isLocalDiffeo L := (seamInclusion_localDiffeo ..).prod localDiffeoAt_id
  have hR : isLocalDiffeo R := localDiffeoAt_id.prod (depth_localDiffeo ..)
  change MatchesPieceBoundary c l n m i a L.imagePoint ↔ AgreesAtSeam m a R.imagePoint
  have e :
      L.fst.pullbackAt (decoratedTangle (pieceBoundary c l n m i)).field =
        R.fst.pullbackAt (decoratedTangle m).field :=
    P.fst.read_eq (seamInclusion_localDiffeo ..).smoothAt (congrFun (seamInclusion_field ..) _)
  erw [matchesPieceBoundary_iff L hL, center_iff R hR, e, SmoothProbe.germ
      (piecePlot s i (boundaryPlot (piece s i).toCollaredPiece L)) (collarPlot s R) he]

lemma outerInclusion_match (c : Gluing) (l : LeftTangle s p) (n : RightTangle s p) (i : Bool)
    (x : (outerPiece s i).toCollaredPiece.inside.X) :
    ∀ᶠ z in 𝓝 x ×ˢ inwardGerm, ∀ m a,
      MatchesPieceBoundary c l n m i a (outerInclusion s i z.1, z.2) ↔ AgreesAtBoundary
        (whole c l n) a (boundaryInclusion s i z.1, z.2) := by
  filter_upwards [((openBasis_nhds x).prod openBasis_inwardGerm)
      (outerInclusion_square s i x)] with z he m a
  let P := SmoothProbe.self ((Inner (outerPiece s i).toCollaredPiece).prod openUnitInterval) z
  let L := (P.fst.via (outerInclusion_localDiffeo s i _).smoothAt).pair P.snd
  let R := (P.fst.via (boundaryInclusion_localDiffeo s i _).smoothAt).pair P.snd
  have hL : isLocalDiffeo L := (outerInclusion_localDiffeo ..).prod localDiffeoAt_id
  have hR : isLocalDiffeo R := (boundaryInclusion_localDiffeo ..).prod localDiffeoAt_id
  change MatchesPieceBoundary c l n m i a L.imagePoint ↔ AgreesAtBoundary
    (whole c l n) a R.imagePoint
  have e :
      L.fst.pullbackAt (decoratedTangle (pieceBoundary c l n m i)).field =
        R.fst.pullbackAt (decoratedTangle (whole c l n)).field :=
    P.fst.across (outerInclusion_localDiffeo ..).smoothAt (boundaryInclusion_localDiffeo ..).smoothAt (congrFun (outerInclusion_field ..) _)
  erw [matchesPieceBoundary_iff L hL, edge_iff R hR, e, SmoothProbe.germ
      (piecePlot s i (boundaryPlot (piece s i).toCollaredPiece L))
      (boundaryPlot W.toCollaredPiece R) he]
  rfl

lemma tends_sign (i : Bool) : Tendsto (orientBand i) (𝓝 0) (𝓝 0) := by
  have h : LocalDiffeoAt openBand openBand (orientBand i) 0 := sign_local i 0
  have ht := h.continuous.tendsto
  rw [SeamIsotopy.sign_zero] at ht
  exact ht

lemma tends_depth (i : Bool) : Tendsto (depth i) inwardGerm (𝓝 0) :=
  (tends_sign i).comp inwardGerm_pos

lemma joint_square (s : Manifold.Collars.CornerCut W) (i : Bool) :
    ∀ᶠ q in halfStripFilter, ∀ x,
      (pieceInclusion s i).f ((piece s i).body.innerCollar (SeamIsotopy.through s i
            (x, orientBand i q.1), q.2)) =
      W.body.innerCollar ((outer s).tube (x, depth i (unround q).2), (unround q).1) := by
  filter_upwards [unround_square s i, unround_filter.fst.eventually (outer_square s)] with q h j x
  exact (h x).trans (j ..)

variable {ι : Type*} {I : Set ι} {a : ι → Field (Inner W.toCollaredPiece)}
variable {m : ι → SeamTangle s p}

abbrev UniformBoundaryCollar (I : Set ι) (x : ι → EnhancedSewing.PhasedTangle (boundarySite h W))
    (a : ι → Field (Inner W.toCollaredPiece)) :=
  ∀ᶠ t in inwardGerm, ∀ j ∈ I, ∀ z, AgreesAtBoundary (x j) (a j) (z, t)

lemma joint_match (hc : c.PreservesSeam) (hm : UniformEnds I m)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) (i : Bool) :
    ∀ᶠ q in halfStripFilter, ∀ j ∈ I, ∀ x,
      MatchesPieceBoundary c l n (m j) i (a j) (SeamIsotopy.through s i (x, orientBand i q.1),
          q.2) := by
  have h : OpenBasis halfStripFilter := (openBasis_nhds _).prod openBasis_inwardGerm
  filter_upwards [h (joint_square s i), unround_filter.fst.eventually ha,
    ((tends_depth i).comp unround_filter.snd).eventually (whole_productBoundary hc l n),
    ((tends_sign i).comp tendsto_fst).eventually (pieceBoundary_productBoundary hc hm l n i)]
    with q he he' ow op j hj x
  let P := SmoothProbe.self ((s.seam.bd.prod openBand).prod openUnitInterval) ((x, q.1), q.2)
  have hs : LocalDiffeoAt openBand openBand (orientBand i) P.fst.snd.imagePoint := sign_local i _
  let L := P.fst.fst.pair (P.fst.snd.via hs.smoothAt)
  let L' := (L.via (through_localDiffeo s i _).smoothAt).pair P.snd
  have hL : isLocalDiffeo L' :=
    ((through_localDiffeo ..).comp (localDiffeoAt_id.prod hs)).prod localDiffeoAt_id
  have hu :
      LocalDiffeoAt (openBand.prod openUnitInterval) (openUnitInterval.prod openUnitInterval)
        unround q :=
    Rounding.standard.inner.symm.isLocalDiffeomorph q
  let Q := (P.fst.snd.pair P.snd).via hu.smoothAt
  let R := P.fst.fst.pair (Q.snd.via (depth_localDiffeo i _).smoothAt)
  let R' := (R.via ((outer s).here_run _).smoothAt).pair Q.fst
  apply (matchesPieceBoundary_iff L' hL).mpr
  calc
    _ = (boundaryPlot W.toCollaredPiece R').pullbackAt (a j) :=
      SmoothProbe.germ _ _ (((P.fst.snd.pair P.snd).tendsto_base.eventually he).mono fun _ h => h _) _
    _ = R'.fst.pullbackAt (decoratedTangle (whole c l n)).field :=
      R'.across (strip_here ..).smoothAt smoothAt_fst (he' j hj _)
    _ = P.fst.fst.pullbackAt (marksField p) :=
      R.across ((outer s).here_run _).smoothAt smoothAt_fst (ow _)
    _ = _ := (L.across (through_localDiffeo ..).smoothAt smoothAt_fst (op j hj _)).symm

lemma collar_match (hc : c.PreservesSeam) (hm : UniformEnds I m)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) :
    ∀ᶠ q in inwardGerm ×ˢ 𝓝 (0 : Band), ∀ j ∈ I, ∀ x,
      AgreesAtSeam (m j) (a j) (s.seam.body.innerCollar (x, q.1), q.2) := by
  filter_upwards [tendsto_fst.eventually (openBasis_inwardGerm (outer_square s)),
    tendsto_fst.eventually ha, tendsto_fst.eventually hm, tendsto_snd.eventually (whole_productBoundary hc l n)]
    with q he he' he'' ow j hj x
  let P := SmoothProbe.self ((s.seam.bd.prod openUnitInterval).prod openBand) ((x, q.1), q.2)
  let L := (boundaryPlot s.seam.toCollaredPiece P.fst).pair P.snd
  have hL : isLocalDiffeo L := (strip_here s.seam.toCollaredPiece (x, q.1)).prod localDiffeoAt_id
  let R := P.fst.fst.pair P.snd
  let R' := (R.via ((outer s).here_run _).smoothAt).pair P.fst.snd
  apply (center_iff L hL).mpr
  calc
    _ = (boundaryPlot W.toCollaredPiece R').pullbackAt (a j) :=
      SmoothProbe.germ _ _ (((P.fst.snd.tendsto_base.eventually he).mono fun _ h => h _ _)) _
    _ = R'.fst.pullbackAt (decoratedTangle (whole c l n)).field :=
      R'.across (strip_here ..).smoothAt smoothAt_fst (he' j hj _)
    _ = P.fst.fst.pullbackAt (marksField p) :=
      R.across ((outer s).here_run _).smoothAt smoothAt_fst (ow _)
    _ = _ := (P.fst.across (strip_here s.seam.toCollaredPiece _).smoothAt smoothAt_fst (he'' j hj _)).symm

lemma along {k k' : ℕ} {A : OpenManifold k} {B : OpenManifold k'}
    {f : A.X → B.X} {x : A.X} {P : B.X × OpenUnit → Prop}
    (hf : LocalDiffeoAt A B f x)
    (h : ∀ᶠ z in 𝓝 x ×ˢ inwardGerm, P (f z.1, z.2)) :
    ∀ᶠ z in 𝓝 (f x) ×ˢ inwardGerm, P z := by
  obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp h
  apply mem_prod_iff.mpr
  refine ⟨f '' s, hf.lift (Eventually.mono hs fun x hx => ⟨x, hx, rfl⟩), t, ht, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨x, hx, rfl⟩, hy⟩
  exact h (a := (x, y)) ⟨hx, hy⟩

lemma piece_cover (s : Manifold.Collars.CornerCut W) (i : Bool) (x : (piece s i).bd.X) :
    x ∈ range (seamInclusion s i) ∨ x ∈ range (outerInclusion s i) ∨
    ∃ y, x = SeamIsotopy.through s i (y, 0) := by
  cases i
  · exact or_left_comm.mp ((west s).mem_left_or_right_or_seam x)
  · exact (east s).mem_left_or_right_or_seam x

abbrev UniformHalfCollar (I : Set ι) (i : Bool) (m : ι → SeamTangle s p)
    (a : ι → Field (Inner W.toCollaredPiece)) :=
  ∀ᶠ t in inwardGerm, ∀ j ∈ I, ∀ x, AgreesAtSeam (m j) (a j) (x, depth i t)

lemma tube_cocompact {X Y : Type} [TopologicalSpace X] {F : Filter Y}
    {P : X × Y → Prop} (h : ∀ x, ∀ᶠ z in 𝓝 x ×ˢ F, P z)
    (he : ∀ᶠ z in cocompact X ×ˢ F, P z) :
    ∀ᶠ t in F, ∀ x, P (x, t) := by
  obtain ⟨s, hs, t, ht, h'⟩ := mem_prod_iff.mp he
  obtain ⟨C, hC, hc⟩ := mem_cocompact.mp hs
  filter_upwards [tube hC (fun x _ => h x), ht] with y hy hty x
  by_cases hx : x ∈ C
  · exact hy x hx
  · exact h' ⟨hc hx, hty⟩

lemma far_match (hc : c.PreservesSeam) (hm : UniformEnds I m)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) :
    ∀ᶠ z in cocompact s.seam.toCollaredPiece.inside.X ×ˢ 𝓝 (0 : Band),
      ∀ j ∈ I, AgreesAtSeam (m j) (a j) z := by
  obtain ⟨r, hr, t, ht, h⟩ := mem_prod_iff.mp (collar_match hc hm ha)
  refine mem_prod_iff.mpr ⟨{x | ∀ u ∈ t, ∀ j ∈ I, AgreesAtSeam (m j) (a j) (x,u)},?_, t,ht,
    fun _ hz => hz.1 _ hz.2⟩
  apply (eventually_cocompact_iff_collar s.seam).mpr
  rw [nearBoundary_eq]
  exact Eventually.mono hr fun v hv x u hu j hj =>
    h (a := (v, u)) ⟨hv, hu⟩ j hj x

theorem uniformBoundaryCollar_iff (hc : c.PreservesSeam) (hm : UniformEnds I m)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) (i : Bool) :
    UniformBoundaryCollar I (fun j => pieceBoundary c l n (m j) i) (fun j => halfField s i (a j)) ↔
      UniformHalfCollar I i m a := by
  constructor
  · intro h
    suffices hz : ∀ᶠ t in inwardGerm, ∀ x, ∀ j ∈ I, AgreesAtSeam (m j) (a j) (x, depth i t) from
      hz.mono fun _ ht j hj x => ht x j hj
    refine tube_cocompact (P := fun z => ∀ j ∈ I, AgreesAtSeam (m j) (a j) (z.1, depth i z.2)) ?_ ?_
    · intro x
      filter_upwards [seamInclusion_match c l n i x, tendsto_snd.eventually h] with z he hz j hj
      exact (he _ _).mp (hz j hj _)
    · exact (tendsto_id.prodMap (tends_depth i)).eventually (far_match hc hm ha)
  · intro h
    suffices hz :
        ∀ᶠ t in inwardGerm, ∀ x, ∀ j ∈ I, MatchesPieceBoundary c l n (m j) i (a j) (x, t) from
      hz.mono fun _ ht j hj x => ht x j hj
    refine tube_univ (X := (piece s i).bd.X) (p := fun z => ∀ j ∈ I, MatchesPieceBoundary c l n
        (m j) i (a j) z) fun x => ?_
    rcases piece_cover s i x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨y,rfl⟩
    · apply along (seamInclusion_localDiffeo ..)
      filter_upwards [seamInclusion_match c l n i x, tendsto_snd.eventually h] with z he hz j hj
      exact (he _ _).mpr (hz j hj _)
    · apply along (outerInclusion_localDiffeo ..)
      filter_upwards [outerInclusion_match c l n i x, tendsto_snd.eventually ha] with z he hz j hj
      exact (he _ _).mpr (hz j hj _)
    · apply along (through_localDiffeo ..)
      have ht : Tendsto (fun z : (s.seam.bd.X × Band) × OpenUnit => (orientBand i z.1.2, z.2))
          (𝓝 (y, 0) ×ˢ inwardGerm) halfStripFilter :=
        ((tends_sign i).comp tendsto_fst.snd_nhds).prodMk tendsto_snd
      filter_upwards [ht.eventually (joint_match hc hm ha i)] with z hz j hj
      specialize hz j hj z.1.1
      rw [sign_comp] at hz
      exact hz

def UniformProductCollar (I : Set ι) (m : ι → SeamTangle s p)
    (a : ι → Field (Inner W.toCollaredPiece)) :=
  ∀ᶠ t in 𝓝 (0 : Band), ∀ j ∈ I, ∀ x, AgreesAtSeam (m j) (a j) (x, t)

lemma UniformProductCollar.uniformBoundaryCollar (hc : c.PreservesSeam) (hm : UniformEnds I m)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) (hr : UniformProductCollar I m a)
      (i : Bool) :
    UniformBoundaryCollar I (fun j => pieceBoundary c l n (m j) i) (fun j => halfField s i (a j)) :=
  (uniformBoundaryCollar_iff hc hm ha i).mpr ((tends_depth i).eventually hr)

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

/-! The through neck is itself a positive place. -/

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

abbrev collarOrientation (s : Manifold.Collars.CornerCut W) :=
  Manifold.Orientation.rightFirst s.seam.toCollaredPiece.inside.orientation
    Manifold.Orientation.bandOrientation

abbrev orientedSeamCollar (s : Manifold.Collars.CornerCut W) : Manifold.Collars.OrientedManifold 4 where
  toOpenManifold := SeamCollar s
  orientation := collarOrientation s
  hausdorff := inferInstanceAs (T2Space (s.seam.toCollaredPiece.inside.X × Band))
  secondCountable := inferInstanceAs (SecondCountableTopology (s.seam.toCollaredPiece.inside.X × Band))

lemma positive_collar (s : Manifold.Collars.CornerCut W) :
    Manifold.Orientation.PreservesOrientation (collarOrientation s)
      W.toCollaredPiece.inside.orientation (collar s) := by
  have hd :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.bandOrientation (depth true) :=
    Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective Manifold.Orientation.positive_pos_val
  have hr :
      Manifold.Orientation.PreservesOrientation s.seam.toCollaredPiece.inside.orientation.neg
        s.R.outward (seamInclusion s true) :=
    s.rightSeamOrientation
  have hr' :=
    (hr.prod (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.openIntervalOrientation)).neg
  erw [Manifold.Orientation.rightFirst_neg_left,
      Manifold.TangentOrientation.AtlasOrientation.neg_neg,
      ← Manifold.Orientation.withOpenInterval_eq s.R.outward] at hr'
  have g :=
    (hr'.comp (Manifold.Orientation.positive_innerCollar _ s.R.cell.orientation)).comp
      (pieceInclusion s true).preservesOrientation
  apply Manifold.Orientation.positive_of
  rintro ⟨x, t⟩
  have he := ((openBasis_nhds x).prod openBasis_inwardGerm) (seamInclusion_square s true x)
  obtain ⟨X, hX, T, hT, h⟩ := mem_prod_iff.mp he
  obtain ⟨u, hu⟩ := Filter.nonempty_of_mem hT
  have at_u :
      Manifold.Orientation.PreservesOrientationAt (collarOrientation s)
        W.toCollaredPiece.inside.orientation (collar s) (x, depth true u) :=
    (((Manifold.Orientation.PreservesOrientation.identity _).prod hd).pointwise (x, u)).of_comp_right
      ((g.pointwise _).germ (h ⟨mem_of_mem_nhds hX, hu⟩))
  let : PreconnectedSpace Band := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact at_u.extend (isPreconnected_range (f := Prod.mk x) (by fun_prop))
    (fun _ _ => collar_localDiffeo ..) (mem_range_self _) (mem_range_self _)

def collarPlace (s : Manifold.Collars.CornerCut W) :
    Manifold.Collars.OrientedEmbedding (orientedSeamCollar s) (Interior W) :=
  ⟨collar s, positive_collar s, collar_inj s⟩

lemma collar_emb (s : Manifold.Collars.CornerCut W) : IsOpenEmbedding (collar s) :=
  (collarPlace s).embedding

variable (s)

def slab (T : Set Band) := collar s '' (univ ×ˢ T)

lemma slab_collar {T} (x) : collar s x ∈ slab s T ↔ x.2 ∈ T :=
  (collar_inj s).mem_set_image.trans (and_iff_right trivial)

lemma slab_open {T} (h : IsOpen T) : IsOpen (slab s T) :=
  (collar_emb s).isOpenMap _ (isOpen_univ.prod h)

lemma slab_closed {T} (h : IsCompact T) : IsClosed (slab s T) :=
  collar_slab_closed s h

lemma collar_left (x) (t) :
    collar s (x, t) ∈ range (pieceInclusion s false).f ↔ t < 0 := by
  rw [collar_pieceInclusion_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact neg_lt_zero.mpr u.2.1
  · intro h
    exact ⟨⟨-t.val, neg_pos.mpr h, neg_lt.mp t.2.1⟩, Subtype.ext (neg_neg _).symm⟩

lemma collar_right (x) (t) :
    collar s (x, t) ∈ range (pieceInclusion s true).f ↔ 0 < t := by
  rw [collar_pieceInclusion_iff]
  exact ⟨by rintro ⟨u,rfl⟩; exact u.2.1,
    fun h => ⟨⟨t.val, h, t.2.2⟩, rfl⟩⟩

lemma slab_left {l r : Band} (hr : 0 ≤ r) :
    slab s (Ioo l r) ∩ range (pieceInclusion s false).f = slab s (Ioo l 0) := by
  rw [slab, ← image_inter_preimage]
  unfold slab
  congr 1
  ext ⟨x, t⟩
  simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioo, mem_preimage]
  erw [collar_left]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hr⟩, h.2⟩⟩

lemma slab_right {l r : Band} (hl : l ≤ 0) :
    slab s (Ioo l r) ∩ range (pieceInclusion s true).f = slab s (Ioo 0 r) := by
  rw [slab, ← image_inter_preimage]
  unfold slab
  congr 1
  ext ⟨x, t⟩
  simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioo, mem_preimage]
  erw [collar_right]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hl.trans_lt h.1, h.2⟩, h.1⟩⟩

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

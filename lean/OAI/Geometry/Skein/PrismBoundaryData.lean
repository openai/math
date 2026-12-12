import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison
import OAI.Geometry.Skein.BoundaryAction
import OAI.Geometry.Skein.PrismCornerCharts
import OAI.Geometry.Skein.SeamRestriction

/-!
Boundary coordinates and framing determine when local diagrams correspond across a prism.
-/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle
open BoundaryAction CylinderMovie
variable {M : Manifold.Collars.CompactPiece 2} {W : Manifold.Collars.CompactPiece 3}
  {s : Equator W M} (v : PrismParametrization s)
variable {h : PhaseMode} {c : Gluing} {p : PhasedPoints h M.bd}
variable {x : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p)}
  {y : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p)}
variable {a : Field (Inner W.toCollaredPiece)}

abbrev boundaryData {b : OpenManifold 2} (p : PhasedPoints h b) := makeField p.points.w p.phase

abbrev reorientTangle (x : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p)) :
    EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p) :=
  PhasedTangle.unminus x

abbrev pullbackToCylinder (a : Field (Inner W.toCollaredPiece)) :=
  gaugePull (Ambient M.toCollaredPiece) v.interiorDiffeo 1 a

lemma localDiffeoAtIso (z) :
    LocalDiffeoAt (Ambient M.toCollaredPiece) (Inner W.toCollaredPiece) v.interiorDiffeo z :=
  localDiffeoAt_diffeo v.interiorDiffeo z

namespace SmoothProbe
variable {d : PointedManifold} {k : ℕ} {N : Manifold.Collars.CollaredPiece k}

abbrev onIso (g : SmoothProbe d (Ambient M.toCollaredPiece)) :=
  g.via (localDiffeoAtIso v _).smoothAt

abbrev rising (g : SmoothProbe d (CollarDomain N)) : SmoothProbe d (Inner N) :=
  g.via (strip_here N _).smoothAt

abbrev onRun (s : Equator W M) (g : SmoothProbe d (M.bd.prod openBand)) :=
  g.via (s.here_run _).smoothAt

abbrev horizontal (g : SmoothProbe d Flat) :=
  (g.via (localDiffeoAt_flat_prod _).smoothAt).fst

abbrev vertical (g : SmoothProbe d Flat) :=
  (g.via (localDiffeoAt_flat_prod _).smoothAt).snd

lemma edge (g : SmoothProbe d (CollarDomain N)) {a : Field (Inner N)} {p : Field N.bd}
    (h : MatchesBoundary N p a g.imagePoint) :
    g.rising.pullbackAt a = g.fst.pullbackAt p :=
  g.across (strip_here N _).smoothAt smoothAt_fst h

abbrev cylinder (M : Manifold.Collars.CompactPiece 2) (g : SmoothProbe d (M.bd.prod Flat))
    (hz : g.imagePoint.2 ∈ inside 1) :=
  g.via (localDiffeoAt_cylinder hz).smoothAt

abbrev viaWall (s : Equator W M) (g : SmoothProbe d (M.bd.prod Flat))
    (hz : g.imagePoint.2 ∈ square 1) :=
  g.via (localDiffeoAt_wall (s := s) hz).smoothAt

abbrev cornerChart {F : CornerChart} (g : SmoothProbe d (M.bd.prod Flat))
    (hz : g.imagePoint.2 ∈ inside F.d) :=
  g.fst.pair (g.snd.via (F.localDiffeoAt hz).smoothAt)

lemma cornerChart_framePhase {F : CornerChart} (hF : FactorsCorner v F)
    (g : SmoothProbe d (M.bd.prod Flat)) (hz : g.imagePoint.2 ∈ inside F.d)
    (a : Field (Inner W.toCollaredPiece)) :
    (g.cylinder M (inside_mono F.small.le hz)).pullbackAt (pullbackToCylinder v a) =
      ((g.cornerChart hz).viaWall s (hF.maps hz)).pullbackAt a := by
  refine ((g.cylinder M _).pullbackAt_comp (localDiffeoAtIso v _).smoothAt a).trans ?_
  apply germ
  filter_upwards [g.snd.tendsto_base.eventually (inside_open.mem_nhds hz)] with z hz
  exact hF.factor _ hz

end SmoothProbe

lemma viaWall_product (g : c.PreservesSeam)
    (h : Ends (W := W) (c.join s p x y) a) :
    ∃ r : OpenUnit, ∀ {d} (z : SmoothProbe d (M.bd.prod Flat)) (hz : z.imagePoint.2 ∈ square r.val),
      (z.viaWall s (square_mono r.2.2.le hz)).pullbackAt a = z.fst.pullbackAt (boundaryData p) := by
  obtain ⟨u, hu⟩ := g.collar s p x y
  obtain ⟨v, hv⟩ := eventually_startFilter.mp h
  refine ⟨min u v, fun {d} z hz => ?_⟩
  have h₀ := square_mono (min u v).2.2.le hz
  let w := z.snd.horizontal.via (localDiffeoAt_b' h₀.1).smoothAt
  let t := z.snd.vertical.via (localDiffeoAt_p' h₀.2).smoothAt
  let U := z.fst.pair w
  let V : SmoothProbe d (CollarDomain W.toCollaredPiece) := (U.onRun s).pair t
  have hw : |w.imagePoint.val| < u.val :=
    ((congrArg abs (band_val h₀.1)).trans_lt (abs_lt.mpr hz.1)).trans_le
      (show min u v ≤ u from min_le_left ..)
  have ht : t.imagePoint < v :=
    ((pos_val h₀.2).trans_lt hz.2.2).trans_le
      (show min u v ≤ v from min_le_right ..)
  exact (V.edge (hv _ ht _)).trans
    (U.across (s.here_run _).smoothAt smoothAt_fst (hu _ _ hw))

lemma cylinder_product (g : c.PreservesSeam)
    (h : Ends (W := W) (c.join s p x y) a) :
    ∃ r : OpenUnit, ∀ {d} (z : SmoothProbe d (M.bd.prod Flat)) (hz : z.imagePoint.2 ∈ inside r.val),
      (z.cylinder M (inside_mono r.2.2.le hz)).pullbackAt (pullbackToCylinder v a) =
        z.fst.pullbackAt (boundaryData p) := by
  obtain ⟨r, h⟩ := viaWall_product g h
  cases isEmpty_or_nonempty M.bd.X
  · exact ⟨r, fun z => isEmptyElim z.imagePoint.1⟩
  case inr hne =>
    obtain ⟨z⟩ := hne
    obtain ⟨F, hF⟩ := factorsCorner v z
    obtain ⟨e, ⟨e0, he⟩, m⟩ := F.fits r.2.1
    have eF := (lt_min_iff.mp he).2
    refine ⟨⟨e, e0, eF.trans F.small⟩, fun z hz => ?_⟩
    exact (z.cornerChart_framePhase v hF (inside_mono eF.le hz) a).trans (h _ (m hz))

private lemma side_far (g : c.PreservesSeam)
    (h : Ends (W := W) (c.join s p x y) a)
    (w : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p)) :
    ∀ᶠ z in cocompact M.toCollaredPiece.inside.X, ∀ t, pullbackToCylinder v a (z, t) =
      still (decoratedTangle w) (z, t) := by
  obtain ⟨r, h⟩ := cylinder_product v g h
  obtain ⟨e, he⟩ := (decoratedTangle w).collar
  refine (eventually_cocompact_iff_collar M).mpr (eventually_startFilter.mpr ⟨min r e, fun u hu z t => ?_⟩)
  let p₀ : XY := (u.val, t.val)
  let q := SmoothProbe.self (M.bd.prod Flat) (z, p₀)
  have p₁ : q.imagePoint.2 ∈ inside r.val := ⟨⟨u.2.1, (lt_min_iff.mp hu).1⟩, t.2⟩
  have p₂ := inside_mono r.2.2.le p₁
  have ux : toOpenTime u.val = u := Subtype.ext (pos_val u.2)
  have tx : toOpenTime t.val = t := Subtype.ext (pos_val t.2)
  rw [← ux, ← tx]
  let V := q.cylinder M p₂
  refine V.recover (localDiffeoAt_cylinder p₂) ?_
  rw [h q p₁]
  let U : SmoothProbe _ (CollarDomain M.toCollaredPiece) :=
    q.fst.pair (q.snd.horizontal.via (localDiffeoAt_p' p₂.1).smoothAt)
  have eq : U.imagePoint.2 < e := ux.trans_lt (lt_min_iff.mp hu).2
  exact ((V.pullbackAt_comp smoothAt_fst _).trans (U.edge (he _ eq))).symm

lemma localDiffeoAt_flip (t) : LocalDiffeoAt openUnitInterval openUnitInterval flipTime t := by
  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
        Manifold.Orientation.openIntervalOrientation.neg flipTime :=
    Manifold.Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_pos_val.comp
      (Manifold.Orientation.negative_real (f := fun t => 1-t) (by fun_prop)
        (fun _ => by rw [deriv_const_sub,deriv_id'']; norm_num)))
  exact h.regular t

lemma invol_flip : Involutive flipTime :=
  fun _ => Subtype.ext (sub_sub_cancel _ _)

lemma nearEnd_of_nearStart {P : OpenUnit → Prop} (h : ∀ᶠ t in startFilter, P (flipTime t)) :
    ∀ᶠ t in endFilter, P t := by
  obtain ⟨d, h⟩ := eventually_startFilter.mp h
  refine eventually_endFilter.mpr ⟨flipTime d, fun t ht => ?_⟩
  rw [← invol_flip t]
  exact h _ ((sub_lt_comm (a := (1 : ℝ))).mpr ht)

/-- Forward direction on tails. -/
lemma cylinderEnds_of_ends (g : c.PreservesSeam)
    (h : Ends (W := W) (c.join s p x y) a) :
    EndCondition (decoratedTangle (reorientTangle x)) (decoratedTangle y)
      (pullbackToCylinder v a) := by
  have farL := side_far v g h (reorientTangle x)
  have farR := side_far v g h y
  obtain ⟨K, hc, hk⟩ := mem_cocompact.mp (farL.and farR)
  obtain ⟨e, he⟩ := eventually_startFilter.mp h
  obtain ⟨d, hd, k⟩ := ends_iso v hc
  refine ⟨eventually_startFilter.mpr ⟨min e ⟨d, hd⟩, ?_⟩,
    nearEnd_of_nearStart (eventually_startFilter.mpr ⟨min e ⟨d, hd⟩, ?_⟩), farL⟩
  · intro t ht z
    by_cases hz : z ∈ K
    · obtain ⟨te, td⟩ := lt_min_iff.mp ht
      let U := SmoothProbe.self (Ambient M.toCollaredPiece) (z, t)
      let V : SmoothProbe _ (CollarDomain W.toCollaredPiece) :=
        (U.fst.via (place_here s.left _).smoothAt).pair U.snd
      exact ((U.onIso v).germ V.rising (k z hz t td).1.symm a).trans
        ((V.edge (he t te _)).trans
          (U.fst.read_eq (place_here s.left _).smoothAt (congrFun (c.restrict_left s p x y) z)))
    · exact (hk hz).1 _
  · intro t ht z
    by_cases hz : z ∈ K
    · obtain ⟨te, td⟩ := lt_min_iff.mp ht
      let U := SmoothProbe.self (Ambient M.toCollaredPiece) (z, t)
      let V : SmoothProbe _ (CollarDomain W.toCollaredPiece) :=
        (U.fst.via (place_here s.right _).smoothAt).pair U.snd
      let Q := U.fst.pair (U.snd.via (localDiffeoAt_flip _).smoothAt)
      refine Q.recover (localDiffeoAt_id.prod (localDiffeoAt_flip t)) ?_
      exact ((Q.pullbackAt_comp (localDiffeoAtIso v _).smoothAt _).trans
        ((Q.onIso v).germ V.rising (k z hz t td).2.symm a)).trans
        ((V.edge (he t te _)).trans
          ((U.fst.read_eq (place_here s.right _).smoothAt (congrFun (c.restrict_right s p x y) z)).trans
            (Q.pullbackAt_comp smoothAt_fst _).symm))
    · exact (hk hz).2 _

private lemma framePhase_extends {n m : ℕ} {A : OpenManifold n} {B : OpenManifold m}
    {f : A.X → B.X} (h : ∀ x, LocalDiffeoAt A B f x) (i : Injective f) (a : Field A) :
    ∃ b : Field B, gaugePull A f 1 b = a := by
  let g : A.X → Circle := 1
  let k (x) := gaugePull B (h x).inv (g ∘ (h x).inv)⁻¹ a (f x)
  exact ⟨extend f k 0, funext fun x =>
    (gaugePull_inverse (h x) (h x).left).mpr (i.extend_apply k 0 x).symm⟩

lemma ends_iff_cylinderEnds (g : c.PreservesSeam) :
    Ends (W := W) (c.join s p x y) a ↔
    EndCondition (decoratedTangle (reorientTangle x)) (decoratedTangle y)
      (pullbackToCylinder v a) := by
  refine ⟨cylinderEnds_of_ends v g, ?_⟩
  intro hf
  obtain ⟨b, e⟩ :=
    framePhase_extends (strip_here W.toCollaredPiece)
      W.toCollaredPiece.innerCollar_embedding.injective
    (productBoundary (W := W) (c.join s p x y))
  have hb : Ends (W := W) (c.join s p x y) b :=
    .of_forall fun _ _ => congrFun e _
  have H :=
    (CylinderMovie.strip (decoratedTangle (reorientTangle x)) (decoratedTangle y)).agreeAtInfinity
      (cylinderEnds_of_ends v g hb) hf
  refine (scope (W := W) (c.join s p x y)).change hb ?_
  obtain ⟨K, hc, hk⟩ := mem_cocompact.mp H
  refine mem_cocompact.mpr ⟨_, hc.image v.interiorDiffeo.continuous, ?_⟩
  intro z hz
  obtain ⟨z, rfl⟩ := v.interiorDiffeo.surjective z
  exact (gaugePull_cancel (localDiffeoAtIso v z).bij.2).mp
    (hk (fun h => hz ⟨_, h, rfl⟩))

end

end OAI.Geometry.Skein.PrismEvaluation

/-! ## Local actions on the two horizontal faces -/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle
open BallGerm CylinderMovie BoundaryAction Skein
variable {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CompactPiece 2}
  {W : Manifold.Collars.CompactPiece 3}
variable {s : Equator W M} (v : PrismParametrization s)

abbrev Corresponds (b : Picture K M.toCollaredPiece) (w : UnrestrictedSheet K W) :=
  Placed v.interiorDiffeo 1 [] [] b w

/-- Initial affine time. -/
def earlyTime (d : OpenUnit) := CollarContraction.pull d ∘ flipTime

/-- Final affine time. -/
def lateTime (d : OpenUnit) := flipTime ∘ CollarContraction.pull d

lemma early_val (d t : OpenUnit) : (earlyTime d t).val = d.val * t.val := by
  change d.val * (1 - (1 - t.val)) = _
  rw [sub_sub_cancel]

lemma late_val (d t : OpenUnit) : (lateTime d t).val = 1 - d.val * (1 - t.val) := rfl

lemma early_localDiffeoAt (d t) : LocalDiffeoAt openUnitInterval openUnitInterval (earlyTime d) t :=
  LocalDiffeoAt.comp (show LocalDiffeoAt openUnitInterval openUnitInterval
      (CollarContraction.pull d) (flipTime t) from (CollarContraction.negative d).regular _)
    (localDiffeoAt_flip t)

lemma late_localDiffeoAt (d t) : LocalDiffeoAt openUnitInterval openUnitInterval (lateTime d) t :=
  (localDiffeoAt_flip _).comp (show LocalDiffeoAt openUnitInterval openUnitInterval
      (CollarContraction.pull d) t from (CollarContraction.negative d).regular _)

abbrev timeMap (N : Manifold.Collars.CollaredPiece 2) (τ : OpenUnit → OpenUnit) :
    (CylinderMovie.cylinder N).X → (CylinderMovie.cylinder N).X :=
  Prod.map id τ

lemma timeLocalDiffeoAt (N : Manifold.Collars.CollaredPiece 2) {τ}
    (h : ∀ t, LocalDiffeoAt openUnitInterval openUnitInterval τ t) (z) :
    LocalDiffeoAt (Ambient N) (Ambient N) (timeMap N τ) z :=
  localDiffeoAt_id.prod (h _)

section
variable {N : Manifold.Collars.CollaredPiece 2} {b : Background h N} {x y : DecoratedTangle b}

lemma time_still (x : DecoratedTangle b) {τ} (h : ∀ t, LocalDiffeoAt openUnitInterval
      openUnitInterval τ t) :
    gaugePull (Ambient N) (timeMap N τ) 1 (still x) = still x :=
  funext fun _ => through (timeLocalDiffeoAt _ h _).smoothAt smoothAt_fst _

lemma early_framePhase (a : Movie K x y) :
    ∀ᶠ d in startFilter,
      gaugePull (Ambient N) (timeMap N (earlyTime d)) 1 a.val.field = still x := by
  filter_upwards [eventually_nearBoundary_down a.endCondition.initialSlice] with d hd
  exact Eq.trans
    (funext fun z => gaugePull_mono (hd (earlyTime d z.2) (CollarContraction.pull_lt d _).le z.1))
    (time_still x (early_localDiffeoAt d))

lemma late_framePhase (a : Movie K x y) :
    ∀ᶠ d in startFilter,
      gaugePull (Ambient N) (timeMap N (lateTime d)) 1 a.val.field = still y := by
  obtain ⟨e, h⟩ := eventually_endFilter.mp a.endCondition.finalSlice
  refine eventually_startFilter.mpr ⟨flipTime e, fun d hd => Eq.trans
    (funext fun z => gaugePull_mono (h (lateTime d z.2) ?_ z.1))
    (time_still y (late_localDiffeoAt d))⟩
  change e.val < 1 - _
  rw [lt_sub_comm]
  exact (CollarContraction.pull_lt d _).trans hd

lemma action_small (a : Movie K x y) (u : DecoratedTangle b) :
    ∃ C : Set N.inside.X, IsCompact C ∧ ∀ z,
      a.val.field z ≠ still u z ∨ z ∈ a.val.centers → z.1 ∈ C := by
  have k : ∀ᶠ z in cocompact N.inside.X, ∀ t, a.val.field (z, t) = still u (z, t) := by
    filter_upwards [a.endCondition.off, x.agree u] with z hz e t
    exact (hz t).trans (gaugePull_mono e)
  obtain ⟨C, hc, h⟩ := mem_cocompact.mp k
  refine ⟨_, hc.union ((tips_finite a.val.labeledGerms).image Prod.fst |>.isCompact),
    fun z h₀ => ?_⟩
  rcases h₀ with h₀|h₀
  · exact .inl (by_contradiction fun hz => h₀ (h hz z.2))
  · exact .inr ⟨z, h₀, rfl⟩

end

variable {q : Background h M.toCollaredPiece} {x y z : DecoratedTangle q}
  {w : UnrestrictedSheet K W}

abbrev compressedWest (s : Equator W M) (d : OpenUnit) :=
  west s ∘ timeMap M.toCollaredPiece (earlyTime d)

abbrev compressedEast (s : Equator W M) (d : OpenUnit) :=
  east s ∘ timeMap M.toCollaredPiece (CollarContraction.pull d)

lemma west_localDiffeoAt (s : Equator W M) (d z) :
    LocalDiffeoAt (Ambient M.toCollaredPiece) (Inner W.toCollaredPiece) (compressedWest s d) z := by
  have h : LocalDiffeoAt (Ambient M.toCollaredPiece) (Inner W.toCollaredPiece) (west s)
      (timeMap M.toCollaredPiece (earlyTime d) z) := west_positive.regular _
  exact h.comp (timeLocalDiffeoAt _ (early_localDiffeoAt d) z)

lemma thaw_localDiffeoAt (d t) :
    LocalDiffeoAt openUnitInterval openUnitInterval (CollarContraction.pull d) t :=
  (CollarContraction.negative d).regular _

lemma east_localDiffeoAt (s : Equator W M) (d z) :
    LocalDiffeoAt (Ambient M.toCollaredPiece) (Inner W.toCollaredPiece) (compressedEast s d) z := by
  have h : LocalDiffeoAt (Ambient M.toCollaredPiece) (Inner W.toCollaredPiece) (east s)
      (timeMap M.toCollaredPiece (CollarContraction.pull d) z) :=
    (strip_here W.toCollaredPiece _).comp ((place_here s.right _).prod localDiffeoAt_id)
  exact h.comp (timeLocalDiffeoAt _ (thaw_localDiffeoAt d) z)

lemma early_sync (a : Movie K x y) (b : Movie K y z)
    (hb : Corresponds v b.val w) :
    ∀ᶠ d in startFilter, ∀ b' w', Corresponds v b' w' →
      Overlay (compressedWest s d) (still y) a.val w w' →
        Overlay (timeMap M.toCollaredPiece (earlyTime d)) (still y) a.val b.val b' := by
  obtain ⟨C, hc, small⟩ := action_small a y
  obtain ⟨e, he, h⟩ := ends_iso v hc
  have lt : ∀ᶠ d in startFilter, d.val < e :=
    eventually_startFilter.mpr ⟨⟨e, he⟩, fun _ => id⟩
  filter_upwards [early_framePhase b, lt] with d hd ld b' w' hb' o
  have ti := (CollarContraction.anti d).injective.comp invol_flip.injective
  have tf := timeLocalDiffeoAt M.toCollaredPiece (early_localDiffeoAt d)
  refine Overlay.pull ?_ (fun x => (localDiffeoAtIso v x).smoothAt)
    v.interiorDiffeo.injective (fun x => (tf x).smoothAt) hb hb'
  refine o.switch (west_localDiffeoAt s d) a.admissible
    (v.interiorDiffeo.injective.comp (injective_id.prodMap ti)) ?_ ?_
  · rw [← hd, ← hb.field]
    exact funext fun z => (through (tf z).smoothAt (localDiffeoAtIso v _).smoothAt _).symm
  · intro z hz
    have j : (earlyTime d z.2).val < e :=
      lt_trans (show (earlyTime d z.2).val < d.val from CollarContraction.pull_lt d _) ld
    exact (tf z).continuous.eventually (h _ (small z hz) _ j).1

lemma late_sync (a : Movie K y z) (b : Movie K x y)
    (hb : Corresponds v b.val w) :
    ∀ᶠ d in startFilter, ∀ b' w', Corresponds v b' w' →
      Overlay (compressedEast s d) (still y) a.val w w' →
        Overlay (timeMap M.toCollaredPiece (lateTime d)) (still y) a.val b.val b' := by
  obtain ⟨C, hc, small⟩ := action_small a y
  obtain ⟨e, he, h⟩ := ends_iso v hc
  have lt : ∀ᶠ d in startFilter, d.val < e :=
    eventually_startFilter.mpr ⟨⟨e, he⟩, fun _ => id⟩
  filter_upwards [late_framePhase b, lt] with d hd ld b' w' hb' o
  have ti := invol_flip.injective.comp (CollarContraction.anti d).injective
  have tf := timeLocalDiffeoAt M.toCollaredPiece (late_localDiffeoAt d)
  refine Overlay.pull ?_ (fun x => (localDiffeoAtIso v x).smoothAt)
    v.interiorDiffeo.injective (fun x => (tf x).smoothAt) hb hb'
  refine o.switch (east_localDiffeoAt s d) a.admissible
    (v.interiorDiffeo.injective.comp (injective_id.prodMap ti)) ?_ ?_
  · rw [← hd, ← hb.field]
    exact funext fun z => (through (tf z).smoothAt (localDiffeoAtIso v _).smoothAt _).symm
  · intro z hz
    have j : (CollarContraction.pull d z.2).val < e :=
      lt_trans (show (CollarContraction.pull d z.2).val < d.val from CollarContraction.pull_lt d _) ld
    exact (timeLocalDiffeoAt _ (thaw_localDiffeoAt d) z).continuous.eventually
      (h _ (small z hz) _ j).2

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle
open BallGerm CylinderMovie BoundaryAction Skein
variable {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CompactPiece 2}
  {W : Manifold.Collars.CompactPiece 3}
variable {s : Equator W M} (v : PrismParametrization s)
variable [HasMovieOperations]

lemma unmirror_overlay {t : PhasedSite h} {x y : EnhancedSewing.PhasedTangle t.minus}
    (a : WireMovie K x y) (u : EnhancedSewing.PhasedTangle t.minus) :
    Overlay (U := CylinderMovie.cylinder t.piece) (W := CylinderMovie.cylinder t.minus.piece)
      (timeMap t.piece flipTime) (still (decoratedTangle (PhasedTangle.unminus u))) (unmirror a).val
      (constantPicture K (decoratedTangle u)) a.val where
  before := time_still (decoratedTangle u) localDiffeoAt_flip
  after := by rw [unmirror_eq]; rfl
  out := by
    intro z hz
    exact (hz ⟨(z.1, flipTime z.2), Prod.ext rfl (invol_flip _)⟩).elim
  marks := by
    let f := timeMap t.piece flipTime
    rw [unmirror_eq]
    change a.val.labeledGerms =
      (a.val.labeledGerms.map (LabeledGerm.map (U := CylinderMovie.cylinder t.minus.piece) (CylinderMovie.cylinder t.piece) f)).map
        (LabeledGerm.map (U := CylinderMovie.cylinder t.piece) (CylinderMovie.cylinder t.minus.piece) f) ++ []
    have e : f ∘ f = id :=
      funext fun z => Prod.ext rfl (invol_flip z.2)
    rw [List.append_nil, List.map_map, ← LabeledGerm.map_comp, e, LabeledGerm.map_id, List.map_id]

variable {c : Gluing} {p : PhasedPoints h M.bd}
variable {x x' : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p)}
variable {y y' : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p)}

abbrev reverseMovie (a : WireMovie K x x') : WireMovie K (reorientTangle x') (reorientTangle x) :=
  unmirror a

variable {w : Sheet K (W := W) (c.join s p x y)}

/-- Left action, negative side. -/
lemma left_insertion (a : WireMovie K x x') (b : WireMovie K (reorientTangle x) y)
    (hb : Corresponds v b.val w.val) :
    ∀ᶠ d in startFilter, ∀ (b' : WireMovie K (reorientTangle x') y)
      (w' : Sheet K (W := W) (c.join s p x' y)), Corresponds v b'.val w'.val →
      Inserted d (leftWire (c.pair s p) y a) w w' →
      Overlay (timeMap M.toCollaredPiece (earlyTime d)) (still (decoratedTangle (reorientTangle x)))
        (reverseMovie a).val b.val b'.val := by
  have o := overlay_leftWire (c.pair s p) y a
  rw [(c.embeddings_eq s p).1] at o
  let t := endAt M.toCollaredPiece.cell p
  let V := CylinderMovie.cylinder t.minus.piece
  let f : V.X → (CylinderMovie.cylinder (BoundaryChamber W)).X := Prod.map s.left.f id
  have h (z) : LocalDiffeoAt V.toOpenManifold (Ambient (BoundaryChamber W)) f z :=
    (place_here s.left _).prod localDiffeoAt_id
  have g (z) :
      LocalDiffeoAt (Ambient M.toCollaredPiece) V.toOpenManifold
        (timeMap M.toCollaredPiece flipTime) z :=
    timeLocalDiffeoAt _ localDiffeoAt_flip z
  have n := o.nest h (fun z => (g z).smoothAt) (unmirror_overlay (t := t) a x)
  filter_upwards [early_sync v (reverseMovie a) b hb] with d hd b' w' hs i
  exact hd _ _ hs
    (i.overlay.nest (wall_here W d) (fun z => ((h _).comp (g z)).smoothAt) n)

lemma right_insertion (a : WireMovie K y y') (b : WireMovie K (reorientTangle x) y)
    (hb : Corresponds v b.val w.val) :
    ∀ᶠ d in startFilter, ∀ (b' : WireMovie K (reorientTangle x) y')
      (w' : Sheet K (W := W) (c.join s p x y')), Corresponds v b'.val w'.val →
      Inserted d (rightWire (c.pair s p) x a) w w' →
      Overlay (timeMap M.toCollaredPiece (lateTime d)) (still (decoratedTangle y))
        a.val b.val b'.val := by
  have o := overlay_rightWire (c.pair s p) x a
  rw [(c.embeddings_eq s p).2] at o
  have h (z) :
      LocalDiffeoAt (Ambient M.toCollaredPiece) (Ambient (BoundaryChamber W))
        (Prod.map s.right.f id) z :=
    (place_here s.right _).prod localDiffeoAt_id
  filter_upwards [late_sync v a b hb] with d hd b' w' hs i
  exact hd _ _ hs
    (i.overlay.nest (wall_here W d) (fun z => (h z).smoothAt) o)

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle
open BallGerm CylinderMovie BoundaryAction Skein
variable {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CompactPiece 2}
  {W : Manifold.Collars.CompactPiece 3}
variable {s : Equator W M} (v : PrismParametrization s)

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option genInjectivity false

variable [HasMovieOperations]

/-- Short insertion computes cylinder composition. -/
structure ShortInsertion (K : BallOperations) : Prop where
  early {h : PhaseMode} {N : Manifold.Collars.CollaredPiece 2} {p : Background h N} {x y z : DecoratedTangle p}
    (a : Movie K x y) (b : Movie K y z) :
    ∀ᶠ d in startFilter, ∀ (b' : Movie K x z),
      Overlay (timeMap N (earlyTime d)) (still y) a.val b.val b'.val →
      classOf b' = koszulSign (CylinderMovie.degree b) (CylinderMovie.degree a) • classOf (splice b a)
  late {h : PhaseMode} {N : Manifold.Collars.CollaredPiece 2} {p : Background h N} {x y z : DecoratedTangle p}
    (a : Movie K y z) (b : Movie K x y) :
    ∀ᶠ d in startFilter, ∀ (b' : Movie K x z),
      Overlay (timeMap N (lateTime d)) (still y) a.val b.val b'.val →
      classOf b' = classOf (splice a b)

abbrev JoinedSheet (K : BallOperations) (c : Gluing) (s : Equator W M)
    {p : PhasedPoints h M.bd}
    (x : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p))
    (y : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p)) :=
  Sheet K (W := W) (c.join s p x y)

/-- Pull-through data with induced linear map. -/
structure SheetToMovie (K : BallOperations) (c : Gluing) {p : PhasedPoints h M.bd}
    (x : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p))
    (y : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p)) where
  toMovie : JoinedSheet K c s x y → WireMovie K (reorientTangle x) y
  correspondence (w) : Corresponds v (toMovie w).val w.val
  honest : BallGerm.RespectsRelations (fun w => classOf (toMovie w))
  degree (w) : CylinderMovie.degree (toMovie w) + (0, -EnhancedSewing.boundaryShift M.toCollaredPiece.cell p) = w.val.degree

abbrev SheetCorrespondence (K : BallOperations) (v : PrismParametrization s) (c : Gluing)
    (h : PhaseMode) :=
  ∀ (p : PhasedPoints h M.bd) (x : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p))
    (y : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p)), SheetToMovie v K c x y

variable {v} {r : PhasedCategories} {R : FilmEvaluation K r} {c : Gluing}
variable (P : GradedEvaluation R) (D : DoubleModule r c s h) (O : SheetCorrespondence K v c h)
variable {p : PhasedPoints h M.bd}
variable {x x' : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p)}
variable {y y' : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p)}

omit [HasMovieOperations] in
private lemma honest_out {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y]
    {A : Manifold.Collars.OrientedManifold 4} {d : BoundaryCondition h A}
      {f : BallGerm.Generator K d → X} {g : BallGerm.Generator K d → Y}
    (hf : BallGerm.RespectsRelations f) (L : X →ₗ[ℂ] Y) (e : ∀ a, L (f a) = g a) :
    BallGerm.RespectsRelations g where
  motion h := by rw [← e, ← e, hf.motion h]
  swap h := by rw [← e, ← e, hf.swap h, map_smul]
  edit h := by rw [← e, ← e, ← e, hf.edit h, map_add, map_smul, map_smul]

def sheetEvaluation : CutEvaluation (W := W) K c s D.prism := fun p x y => {
  eval := fun w => D.doubleMap x y (P.evaluate ((O p x y).toMovie w))
  honest := honest_out (O p x y).honest
    ((D.doubleMapLinear x y).comp (P.linear (reorientTangle x) y))
    (fun w => by rw [LinearMap.comp_apply, P.linear_classOf, D.doubleMapLinear_apply])
  degree := fun w => by
    rw [← (O p x y).degree w]
    exact D.gr_doubleMap (P.grading _)
}

lemma unmirror_grade {t : PhasedSite h} {x y : EnhancedSewing.PhasedTangle t.minus}
    (a : WireMovie K x y) :
    (CylinderMovie.degree (unmirror a)).1 = (CylinderMovie.degree a).1 := by
  rw [CylinderMovie.degree, CylinderMovie.degree, unmirror_eq]
  simp only [GermDiagram.degree, List.map_map]
  rfl

private lemma accepts_left (clk : ShortInsertion K)
    (a : WireMovie K x x') (w : JoinedSheet K c s x y) :
    SheetEvaluation.PreservesInsertion P (sheetEvaluation P D O p x y)
      (sheetEvaluation P D O p x' y)
      (leftWire (c.pair s p) y a) w := by
  let b := (O p x y).toMovie w
  apply SheetEvaluation.preservesInsertion_of_nearBoundary
  filter_upwards [
    left_insertion v a b ((O p x y).correspondence w),
    clk.early (reverseMovie a) b] with d ins clock w' i
  let b' := (O p x' y).toMovie w'
  have h := clock b' (ins _ _ ((O p x' y).correspondence w') i)
  have sgn : koszulSign (CylinderMovie.degree b) (CylinderMovie.degree (reverseMovie a)) =
      koszulSign (CylinderMovie.degree b) (CylinderMovie.degree a) := by
    unfold koszulSign
    rw [show (CylinderMovie.degree (reverseMovie a)).1 = _ from unmirror_grade
        (t := endAt M.toCollaredPiece.cell p) a]
  rw [sgn] at h
  have j := congrArg (P.linear (reorientTangle x') y) h
  rw [map_smul, P.linear_classOf, P.linear_classOf, P.splice,
    show P.evaluate (reverseMovie a) = _ from P.unmirror_evaluate (s := endAt M.toCollaredPiece.cell p) a] at j
  have k := congrArg (D.doubleMapLinear x' y) j
  rw [map_smul, D.doubleMapLinear_apply, D.doubleMapLinear_apply] at k
  rw [P.left]
  exact k.trans (D.left_doubleMap (P.grading a) (P.grading b)).symm

private lemma accepts_right (clk : ShortInsertion K)
    (a : WireMovie K y y') (w : JoinedSheet K c s x y) :
    SheetEvaluation.PreservesInsertion P (sheetEvaluation P D O p x y)
      (sheetEvaluation P D O p x y')
      (rightWire (c.pair s p) x a) w := by
  let b := (O p x y).toMovie w
  apply SheetEvaluation.preservesInsertion_of_nearBoundary
  filter_upwards [
    right_insertion v a b ((O p x y).correspondence w),
    clk.late a b] with d ins clock w' i
  let b' := (O p x y').toMovie w'
  have h := clock b' (ins _ _ ((O p x y').correspondence w') i)
  have j := congrArg (P.linear (reorientTangle x) y') h
  rw [P.linear_classOf, P.linear_classOf, P.splice] at j
  rw [P.right]
  exact (congrArg (D.doubleMap x y') j).trans (D.right_doubleMap (P.grading a) (P.grading b)).symm

lemma wings (clk : ShortInsertion K) : RespectsSideActions P (sheetEvaluation P D O) where
  left _ _ _ _ := accepts_left P D O clk
  right _ _ _ _ := accepts_right P D O clk

def evaluation (T : BoundaryEvaluation P W D.prism) (t : FillingEvaluation R W D.prism)
    (ht : LocalEvaluation T t) (hT : Agrees (sheetEvaluation P D O) T)
    (H : ∀ (x : EnhancedSewing.PhasedTangle (boundarySite h W)) (z : PhasedFilling K W x),
      ∃ w : Sheet K x, RepresentsGerms w.val z.toPhasedDiagram) :
    EnhancedSewing.PrismEvaluation R v D where
  toFillingEvaluation := t
  reads {p} x y z b i := by
    obtain ⟨w, hw⟩ := H _ z
    rw [← ht w z hw, hT p x y w]
    let B := (O p x y).toMovie w
    have lane := (O p x y).correspondence w
    refine congrArg (D.doubleMap x y) (P.via B b ?_)
    exact hw.pull v.interiorDiffeo.injective i.2.1 (fun _ _ => congrFun i.2.2 _) i.1 lane.field
      ((lane.labeledGerms).trans (List.append_nil _))

end

end OAI.Geometry.Skein.PrismEvaluation

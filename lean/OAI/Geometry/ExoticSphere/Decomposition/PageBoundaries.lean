import OAI.Geometry.ExoticSphere.Decomposition.WesternPieces

/-!
The western pages are four-holed spheres. Their hole centers determine the angular coordinates and
labels on the boundary tori.
-/

/-! ## The exterior cuffs of W and their signs -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.Incidence ExoticSphere.Lattice Manifold.TorusGluing
open ExoticSphere.Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open ExoticSphere.Decomposition.Seams
open Sum (inl inr)
open ExoticSphere.Lattice.WestDecomposition ExoticSphere.Lattice.HorizontalFace

def ExoticSphere.Decomposition.Western.endIndex : Bool → Option (Fin 2) → FreeIndex
  | false => fun i => Option.elim i 0 (![1,2])
  | true => fun i => Option.elim i 1 (![0,2])

lemma ExoticSphere.Decomposition.Western.endIndex_bij : ∀ c, Bijective (Western.endIndex c) := by
  unfold Bijective Injective Surjective; decide

def ExoticSphere.Decomposition.Western.pantsOuterLeg :
    (c : Bool) → Fin 2 → LegIndex (Western.pantsIndex c)
  | false => Fin.castSucc
  | true => Fin.castSucc

def ExoticSphere.Decomposition.Western.cableOuterLeg : (c : Bool) → LegIndex (cableVertex c)
  | false => (0 : Fin 2)
  | true => (0 : Fin 2)

def ExoticSphere.Decomposition.Western.twist (c : Bool) (i : FreeIndex) :
    TorusMatrix := TorusMatrix.shear (if i = Western.endIndex c none then 1 else 0) *
      TorusMatrix.swap

lemma ExoticSphere.Decomposition.Western.twist_det : ∀ c i, (Western.twist c i).det = -1 := by
  decide

lemma ExoticSphere.Decomposition.Western.twistB :
    ∀ i, IdentifyB.freeMap.matrix i = Western.twist false i := by
  decide

lemma ExoticSphere.Decomposition.Western.twistC :
    ∀ i, IdentifyC.freeMap.matrix i = Western.twist true i := by
  decide

lemma ExoticSphere.Decomposition.Western.markB (i : FreeIndex) (x) :
    IdentifyB.boundaryEquiv (i, x) = (i, (Western.twist false i).act x) := by
  rw [← Western.twistB]
  exact (freeCharts.realizes_diffeomorph freeCharts _ IdentifyB.freeMap_bijective).map_chart i x

lemma ExoticSphere.Decomposition.Western.markC (i : FreeIndex) (x) :
    IdentifyC.boundaryEquiv (i, x) = (i, (Western.twist true i).act x) := by
  rw [← Western.twistC]
  exact (freeCharts.realizes_diffeomorph freeCharts _ IdentifyC.freeMap_bijective).map_chart i x

def ExoticSphere.Decomposition.Western.pantsOuterChart (c) (j : Fin 2) (x : Angles) :
    (Western.pantsVertex c).bd.X :=
  (legCharts _).chart (Western.pantsOuterLeg c j) x

def ExoticSphere.Decomposition.Western.cableOuterChart (c) (x : Angles) :
    (Western.cablePiece c).bd.X :=
  (legCharts _).chart (Western.cableOuterLeg c) x

def ExoticSphere.Decomposition.Western.endChart (c) (i : FreeIndex) (x : Angles) :
    (Western.filledPage c).bd.X :=
  (i, (Western.twist c i).act x)

lemma ExoticSphere.Decomposition.Western.endChart_loc (c i) :
    smoothTorus.atlas.LocalDiffeo (Western.filledPage c).bd.atlas (Western.endChart c i) :=
  (Western.twist c i).isLocalDiffeomorph.comp (freeCharts.chart_local i)

lemma ExoticSphere.Decomposition.Western.cuffP (c j x h) :
    (Western.vertexGluing c).L.point ((Western.pantsVertex c).body.collar.map
        (Western.pantsOuterChart c j x, h)) =
      (Western.filledPage c).body.collar.map (Western.endChart c (Western.endIndex c (some j)) x,
          h) := by
  cases c
  · let i := Western.endIndex false (some j)
    have hfree : nodeB.free (i, x) = inl (Western.pantsOuterChart false j x) := by
      refine (realizes_nodeB.free.map_chart i x).trans ?_
      change chartsB.chart _ ((1 : TorusMatrix).act x) = _
      rw [TorusMatrix.one_act]
      dsimp only [i]
      fin_cases j <;> rfl
    have E := IdentifyB.cusp_compatible.map_collar (i, x) h
    rw [Western.markB, quotientB.map_freeCollar] at E
    change IdentifyB.homeomorph (projectionB (piecesB.collar.map (nodeB.free (i, x), h))) = _ at E
    rw [hfree] at E
    exact E
  · let i := Western.endIndex true (some j)
    have hfree : nodeC.free (i, x) = inl (Western.pantsOuterChart true j x) := by
      refine (realizes_nodeC.free.map_chart i x).trans ?_
      change chartsC.chart _ ((1 : TorusMatrix).act x) = _
      rw [TorusMatrix.one_act]
      dsimp only [i]
      fin_cases j <;> rfl
    have E := IdentifyC.filled_compatible.map_collar (i, x) h
    rw [Western.markC, quotientC.map_freeCollar] at E
    change IdentifyC.homeomorph (projectionC (piecesC.collar.map (nodeC.free (i, x), h))) = _ at E
    rw [hfree] at E
    exact E

lemma ExoticSphere.Decomposition.Western.cuffQ (c x h) :
    (Western.vertexGluing c).R.point ((Western.cablePiece c).body.collar.map
        (Western.cableOuterChart c x, h)) =
      (Western.filledPage c).body.collar.map (Western.endChart c (Western.endIndex c none) x,
          h) := by
  cases c
  · let i := Western.endIndex false none
    have hfree : nodeB.free (i, x) = inr (Western.cableOuterChart false x) := by
      refine (realizes_nodeB.free.map_chart i x).trans ?_
      change chartsB.chart _ ((1 : TorusMatrix).act x) = _
      rw [TorusMatrix.one_act]
      rfl
    have E := IdentifyB.cusp_compatible.map_collar (i, x) h
    rw [Western.markB, quotientB.map_freeCollar] at E
    change IdentifyB.homeomorph (projectionB (piecesB.collar.map (nodeB.free (i, x), h))) = _ at E
    rw [hfree] at E
    exact E
  · let i := Western.endIndex true none
    have hfree : nodeC.free (i, x) = inr (Western.cableOuterChart true x) := by
      refine (realizes_nodeC.free.map_chart i x).trans ?_
      change chartsC.chart _ ((1 : TorusMatrix).act x) = _
      rw [TorusMatrix.one_act]
      rfl
    have E := IdentifyC.filled_compatible.map_collar (i, x) h
    rw [Western.markC, quotientC.map_freeCollar] at E
    change IdentifyC.homeomorph (projectionC (piecesC.collar.map (nodeC.free (i, x), h))) = _ at E
    rw [hfree] at E
    exact E

lemma ExoticSphere.Decomposition.Western.positive_endChart (c i) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      (Western.filledPage c).outward (Western.endChart c i) := by
  obtain ⟨_|j,rfl⟩ := (Western.endIndex_bij c).2 i
  · exact (Manifold.Collars.BodyEmbedding.preserves_boundaryOrientation (A := Western.cablePiece c)
        (B := Western.filledPage c) (Western.vertexGluing c).R (Western.vertexGluingPosR c) _
      ((legCharts _).chart_local _) (Western.endChart_loc _ _) (Western.cuffQ c)).mp (Western.positive_leg ..)
  · exact (Manifold.Collars.BodyEmbedding.preserves_boundaryOrientation (A := Western.pantsVertex c)
        (B := Western.filledPage c) (Western.vertexGluing c).L (Western.vertexGluingPosL c) _
      ((legCharts _).chart_local _) (Western.endChart_loc _ _) (Western.cuffP c j)).mp (Western.positive_leg ..)

lemma ExoticSphere.Decomposition.Western.negative_cuff (c i) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation.neg
      (Western.filledPage c).outward (freeCharts.chart i) :=
  (Manifold.Orientation.negative_turn (P := Western.twist c i) (by rw [Western.twist_det]; decide)).of_comp_right
    (Western.twist c i).diffeomorph.surjective (Western.positive_endChart c i)

def ExoticSphere.Decomposition.Western.endParametrization (c : Bool) :=
  Parametrization.copies (Fin (Western.numEnds c))

lemma ExoticSphere.Decomposition.Western.unfilledChart_negative (c i) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation.neg
      (Western.unfilledPage c).outward ((Western.endParametrization c).chart
        (Western.unfilledIndex c i)) :=
  (Manifold.Collars.BodyEmbedding.preserves_boundaryOrientation (A := Western.unfilledPage c)
      (B := Western.filledPage c) (Western.fillingInclusion c) (Western.fillingInclusionPos c) _
    ((Western.endParametrization c).chart_local _) (freeCharts.chart_local _) (Western.fillingInclusion_cuff c i)).mpr (Western.negative_cuff c i)

abbrev ExoticSphere.Decomposition.Western.interiorCoords (c)
    (x : (Western.unfilledPage c).body.inner.domain.X) :
    CirclePlane :=
  ((Western.ends c).body.inner.f x).val

lemma ExoticSphere.Decomposition.Western.interiorCoords_reg (c) :
    (Western.unfilledPage c).body.inner.domain.atlas.LocalDiffeo circlePlaneAtlas
      (Western.interiorCoords c) :=
  SmoothStructure.localDiffeoAt_inclusion (A := circlePlaneAtlas)
    (Western.ends c).pullbackCollar.region.inside

lemma ExoticSphere.Decomposition.Western.interiorCoords_emb (c) :
    IsOpenEmbedding (Western.interiorCoords c) :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding (Western.interiorCoords_reg c)
    (fun _ _ h => (Western.ends c).body.inner.open_emb.injective (Subtype.ext h))

open Manifold.Surface.RiemannSphere

lemma ExoticSphere.Decomposition.Western.interiorCoords_zero (c) (x : Angles) (h : Half) :
    Prod.map id ofComplex (((Western.ends c).body.collar.map ((Western.unfilledIndex c 2, x),
            h)).val) =
      (x.2, infinityDisk.infinityChart.collar (x.1, Band.pos h)) := by

  cases c
  · exact Prod.ext rfl (congrArg Prod.snd
      (bicollar_apply (infinityPort Pants.B) x (Band.pos h))).symm
  · exact Prod.ext rfl (congrArg Prod.snd
      (bicollar_apply (infinityPort Pants.C) x (Band.pos h))).symm

lemma ExoticSphere.Decomposition.Western.interiorCoords_pos (c) :
    Manifold.Orientation.PreservesOrientation (b := smoothCircle.prod smoothPlane)
      (Western.unfilledPage c).cell.orientation (Manifold.Orientation.leftFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.complexOrientation)
      (Western.interiorCoords c) := by
  let role :=
    (Western.ends c).body.innerCollar ∘ Prod.map ((Western.endParametrization c).chart
        (Western.unfilledIndex c 2)) id
  have u :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.torusOrientation Manifold.Orientation.openIntervalOrientation)
        (Western.unfilledPage c).cell.orientation role := by
    have g := Western.unfilledChart_negative c 2
    have r := (Manifold.Orientation.Boundary.positive_boundary_iff _ _ _ g.regular).mp g
    rw [Manifold.Orientation.rightFirst_neg_left, AtlasOrientation.neg_neg] at r
    exact r

  have v :
      Manifold.Orientation.PreservesOrientation (a := smoothTorus.prod openUnitInterval)
        (b := smoothCircle.prod smoothPlane) (Manifold.Orientation.rightFirst
          Manifold.Orientation.torusOrientation Manifold.Orientation.openIntervalOrientation)
      (Manifold.Orientation.leftFirst Manifold.Orientation.circleOrientation Manifold.Orientation.complexOrientation) (Western.interiorCoords c ∘ role) := by
    apply ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).leftProd
        Manifold.Orientation.Surface.positive_sphereChart).of_comp_left
      (Injective.prodMap injective_id isOpenEmbedding_ofComplex.injective)
    have e : Prod.map id ofComplex ∘ Western.interiorCoords c ∘ role =
        fun x : Angles × OpenUnit => (x.1.2, infinityDisk.infinityChart.collar (x.1.1, posBand x.2)) := by
      funext x
      refine Eq.trans ?_ (Western.interiorCoords_zero c x.1 (toHalf x.2))
      exact congrArg (fun y => Prod.map id ofComplex y.val)
        ((Western.ends c).body.map_innerCollar _)
    rw [e]
    erw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _ (by decide)]
    exact (((Manifold.Orientation.positive_swap_head_tail Manifold.Orientation.circleOrientation
            Manifold.Orientation.circleOrientation).prod
          Manifold.Orientation.Products.positive_intervalIncl).comp
      (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation)).comp
      ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod (Manifold.Orientation.Surface.positive_frame _ infinityDisk.holomorphic_infinityChart))
  obtain ⟨x⟩ := angles_nonempty
  have := Western.unfilledPage_inside_conn c
  exact ((u.pointwise (x, Manifold.Orientation.Products.halfHeight)).of_comp_right
      (v.pointwise _)).everywhere (Western.interiorCoords_reg c)
    (inferInstanceAs (PreconnectedSpace (Western.ends c).body.inner.domain.X))

end

end OAI.Geometry

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Seams
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.HorizontalFace
  Lattice.CollarWidth

abbrev PageParameter := fourHoledSphere.complement

def otherLift (w : PageParameter) : PageParameter := (exists_opposite w).choose

lemma liftCoord_otherLift (w : PageParameter) : coverCoord (otherLift w) = -coverCoord w :=
  (exists_opposite w).choose_spec.1

lemma liftFlip_otherLift (w : PageParameter) : project (otherLift w) = project w :=
  (exists_opposite w).choose_spec.2

lemma otherLift_invol : Involutive otherLift :=
  fun w => coverCoord_closedEmbedding.injective
    (by rw [liftCoord_otherLift, liftCoord_otherLift, neg_neg])

lemma pair_ne (w : PageParameter) : w ≠ otherLift w :=
  fun e => coverCoord_ne_zero w
    (by linear_combination ((congrArg coverCoord e).trans (liftCoord_otherLift w))/2)

lemma otherLift_con : Continuous otherLift :=
  coverCoord_closedEmbedding.isEmbedding.continuous_iff.mpr
    (by rw [show coverCoord ∘ otherLift = fun w => -coverCoord w from funext liftCoord_otherLift]; exact coverCoord_closedEmbedding.continuous.neg)

abbrev Hole := Fin 4

abbrev fillingHole : Hole := 0

/-- The four components of the upper surface over a chosen q lift. -/
def holeCenter (w : PageParameter) : Hole → CoveringSurface :=
  ![inl w, inl (otherLift w), inr (inl (project w)), inr (inr (project w))]

lemma holeCenter_inj (w) : Injective (holeCenter w) := by
  intro i j e
  fin_cases i <;> fin_cases j
  all_goals first | rfl | contradiction | exact False.elim (pair_ne w (Sum.inl_injective e))
                    | exact False.elim (pair_ne w (Sum.inl_injective e.symm))
                    | cases e

lemma holeCenter_base (w i) : covering.projection (holeCenter w i) = project w := by
  fin_cases i
  · rfl
  · exact liftFlip_otherLift w
  · rfl
  · rfl

lemma lift_eq_or_otherLift (w x : PageParameter) (h : project x = project w) :
    x = w ∨ x = otherLift w := by
  rcases (project_eq_iff x w).mp h with e|e
  · exact Or.inl (coverCoord_closedEmbedding.injective e)
  · exact Or.inr (coverCoord_closedEmbedding.injective (e.trans (liftCoord_otherLift w).symm))

lemma holeCenter_all (w x) (h : covering.projection x = project w) :
    ∃ i, holeCenter w i = x := by
  rcases x with x|(x|x)
  · rcases lift_eq_or_otherLift w x h with rfl|rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨2, congrArg (inr ∘ inl) h.symm⟩
  · exact ⟨3, congrArg (inr ∘ inr) h.symm⟩

def charts (x : CoveringSurface) : DiskChart smoothStructure :=
  ⟨thickness, chartRadius, (punctureDisk.affineChart 0).outerRadius_lt,
    diskFamily.fiberChart x,
    by rcases x with x|(x|x)
       · exact (punctureDisk.affineChart (PunctureCenters.coverCenter x)).injective
       · exact (punctureDisk.affineChart (PunctureCenters.baseCenter x)).injective
       · exact infinityDisk.infinityChart.injective,
    by rcases x with x|(x|x)
       · exact (punctureDisk.affineChart (PunctureCenters.coverCenter x)).localDiffeomorph
       · exact (punctureDisk.affineChart (PunctureCenters.baseCenter x)).localDiffeomorph
       · exact infinityDisk.infinityChart.localDiffeomorph⟩

def slice (w : PageParameter) : DiskFamily smoothStructure Hole where
  chart := Western.charts ∘ holeCenter w
  pairwise_disjoint := by
    intro i j h
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    have eq : diskFamily.embedding (holeCenter w j, y) = diskFamily.embedding (holeCenter w i, x) :=
      Prod.ext ((holeCenter_base w j).trans (holeCenter_base w i).symm) e
    exact h (holeCenter_inj w (Prod.mk.inj (diskFamily.openEmbedding.injective eq.symm)).1)

lemma page_regular (w) : Pants.HolomorphicCharts (slice w) := by
  intro i
  rcases i with ⟨_|_|_|_,_⟩
  · exact punctureDisk.holomorphic_affineChart (PunctureCenters.coverCenter w)
  · exact punctureDisk.holomorphic_affineChart (PunctureCenters.coverCenter (otherLift w))
  · exact punctureDisk.holomorphic_affineChart (PunctureCenters.baseCenter (project w))
  rename_i i h
  obtain rfl : i = 0 := by omega
  exact infinityDisk.holomorphic_infinityChart

lemma in_slice (w z) : z ∈ (slice w).complement ↔ (project w, z) ∈ diskFamily.exterior := by
  constructor
  · rintro h ⟨⟨x, t⟩, ⟨_, ht⟩, e⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨i, rfl⟩ := holeCenter_all w x e₁
    exact h (mem_iUnion.mpr ⟨i, t, ht, e₂⟩)
  · intro h g
    obtain ⟨i, t, ht, e⟩ := mem_iUnion.mp g
    exact h ⟨⟨holeCenter w i, t⟩, ⟨mem_univ _, ht⟩, Prod.ext (holeCenter_base w i) e⟩

lemma noApex_slice (w) : infty ∉ (slice w).complement :=
  fun h => HorizontalFace.infinity_notMem _ ((in_slice w _).mp h)

def pageCoords (w) (x : (slice w).complement) := (slice w).planeCoord x

lemma pageCoords_land (w x) : ofComplex (pageCoords w x) = x.val :=
  (slice w).ofComplex_planeCoord (noApex_slice w) x

lemma pageCoords_emb (w) : IsClosedEmbedding (pageCoords w) :=
  (slice w).isClosedEmbedding_planeCoord (noApex_slice w)

def pageOf (w : PageParameter) : Manifold.Collars.CompactPiece 1 where
  bd := DiskFamily.boundaryCircles Hole
  cell := {
    toRegionOver := Manifold.Orientation.Surface.puncturedSphereBody (slice w)
    compact := inferInstanceAs (CompactSpace (slice w).complement)
    orientation := Manifold.Orientation.Surface.puncturedSphereOrientation (slice w) }
  compact_edge := by
    let : CompactSpace Hole := inferInstanceAs (CompactSpace (Fin 4))
    exact inferInstanceAs (CompactSpace (Hole × Circle))

def pageInteriorCoords (w) : (pageOf w).body.inner.domain.X → ℂ :=
  pageCoords w ∘ (slice w).collaredSurface.inner.f

lemma page_positive (w) :
    Manifold.Orientation.PreservesOrientation (b := smoothPlane) (pageOf w).cell.orientation
      Manifold.Orientation.complexOrientation (pageInteriorCoords w) := by
  apply Manifold.Orientation.Surface.positive_sphereChart.of_comp_left
    isOpenEmbedding_ofComplex.injective
  rw [show ofComplex ∘ pageInteriorCoords w = Manifold.Orientation.Surface.punch_inner
      (slice w) from funext fun _ => pageCoords_land ..]
  exact Manifold.Orientation.Surface.positive_punch _

open Manifold.Surface.Squaring

def middleCoord : ℂ := (Real.sqrt (1/2) : ℝ)

lemma middleCoord_sq : square middleCoord = (1/2 : ℂ) := by
  unfold square middleCoord
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  simp

def middle : PageParameter := ⟨ofComplex middleCoord, (mem_iff_sq _).mpr (by
  rw [middleCoord_sq, Pants.mem_iff]
  rw [show (1 : ℂ)/2-1 = -(1/2) from by norm_num]
  norm_num)⟩

lemma liftCoord_middle : coverCoord middle = middleCoord := affineCoord_ofComplex _

lemma day_middle : baseCoord (project middle) = 1/2 := by
  rw [project_coord, liftCoord_middle, middleCoord_sq]

abbrev middlePage : Manifold.Collars.CompactPiece 1 := pageOf middle

def unitTurn (v : ℝ) := Circle.exp (2*Real.pi*v)

lemma unitTurn_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation unitTurn :=
  (Manifold.Orientation.positive_real (f := fun v => 2*Real.pi*v) (by fun_prop)
    (by simpa [deriv_const_mul_field] using Real.two_pi_pos)).comp Manifold.Orientation.positive_circ

lemma turn_eq (u v) : unitTurn u = unitTurn v ↔ ∃ n : ℤ, u = v+n := by
  rw [unitTurn, unitTurn, Circle.exp_eq_exp]
  exact exists_congr fun n => by rw [mul_comm (n : ℝ),← mul_add,mul_right_inj' Real.two_pi_pos.ne']

lemma unitTurn_injOn {u v} (d : |u-v| < 1) (h : unitTurn u = unitTurn v) : u = v := by
  obtain ⟨n, e⟩ := (turn_eq _ _).mp h
  rw [e, add_sub_cancel_left] at d
  have e₀ : |n| < 1 := by exact_mod_cast d
  obtain rfl : n = 0 := by rw [abs_lt] at e₀; omega
  simpa using e

def baseAngle : Bool → ℝ → Circle
  | false => unitTurn
  | true => fun v => unitTurn (1/2-v)

lemma negative_baseAngle :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation.neg (Western.baseAngle true) :=
  (Manifold.Orientation.negative_real (f := fun v => 1/2-v) (by fun_prop) (by intro; simp)).comp unitTurn_positive.neg

lemma baseAngle_inj (c) {u v} (d : |u-v| < 1) (h : Western.baseAngle c u = Western.baseAngle c v) :
    u = v := by
  cases c
  · exact unitTurn_injOn d h
  · have d' : |(1/2-u)-(1/2-v)| < 1 := by rwa [sub_sub_sub_cancel_left,abs_sub_comm]
    exact sub_right_inj.mp (unitTurn_injOn d' h)

def liftedParameter : Bool → ℝ → PageParameter
  | false => fun v => coverCollar portB (unitTurn (v/2)) 0
  | true => fun v => coverCollar portPlus (Western.baseAngle true v) 0

/-- Label and lifted cusp angle of each hole. -/
def endLabel : (c : Bool) → Hole → Fin (numEnds c)
  | false => (![0,0,1,2] : Hole → Fin 3)
  | true => id

def holeAngle : Bool → ℝ → Hole → Circle
  | false => fun v =>
      ![unitTurn (v/2), -(unitTurn (v/2)), Western.baseAngle false v, Western.baseAngle false v]
  | true => fun v _ => Western.baseAngle true v

lemma endLabel_unfilledIndex (c i) : endLabel c (Fin.succ i) = unfilledIndex c i := by
  cases c <;> fin_cases i <;> rfl

lemma liftedParameter_B' (v) :
    otherLift (liftedParameter false v) = coverCollar portB (holeAngle false v 1) 0 := by
  apply coverCoord_closedEmbedding.injective
  change _ = coverCoord (coverCollar portB (-unitTurn (v/2)) 0)
  rw [liftCoord_otherLift, liftedParameter, coverCoord_B, coverCoord_B, radial_neg]

lemma liftedParameter_C' (v) :
    otherLift (liftedParameter true v) = coverCollar portMinus (holeAngle true v 1) 0 := by
  apply coverCoord_closedEmbedding.injective
  rw [liftCoord_otherLift, liftedParameter, coverCoord_pos, coverCoord_neg]
  rfl

lemma liftedParameter_base (c v) :
    project (liftedParameter c v) = baseCollar (cusp c) (Western.baseAngle c v) 0 := by
  cases c
  · refine (project_collar (portB,unitTurn (v/2)) _).trans <|
      congrArg (fun u => baseCollar _ u 0) (show circleSquare (unitTurn (v/2)) = unitTurn v from ?_)
    rw [circleSquare, unitTurn, ← Circle.exp_add, unitTurn]
    congr 1; ring
  · exact project_collar (portPlus, Western.baseAngle true v) _

/-- The upper-surface component in the cusp. -/
def boundaryAtAngle (c) (i : Fin (numEnds c)) (u : Circle) : coveringBoundary.X :=
  boundaryCircle ((Western.ends c).port i) u

lemma boundary_eq_liftedParameter (c v i) :
    coveringBody.collar.boundary (boundaryAtAngle c (endLabel c i) (holeAngle c v i)) =
      holeCenter (liftedParameter c v) i := by
  cases c
  · fin_cases i
    · rfl
    · exact congrArg inl (liftedParameter_B' v).symm
    · exact congrArg (inr ∘ inl) (liftedParameter_base false v).symm
    · exact congrArg (inr ∘ inr) (liftedParameter_base false v).symm
  · fin_cases i
    · rfl
    · exact congrArg inl (liftedParameter_C' v).symm
    · exact congrArg (inr ∘ inl) (liftedParameter_base true v).symm
    · exact congrArg (inr ∘ inr) (liftedParameter_base true v).symm

lemma boundaryAtAngle_inj (c i u j y) (h : boundaryAtAngle c i u = boundaryAtAngle c j y) :
    i = j ∧ u = y := by
  have eq : (Western.ends c).boundaryMap (i, (1, u)) = (Western.ends c).boundaryMap (j, (1, y)) :=
    Prod.ext rfl h
  have e := (Western.ends c).boundaryMap_openEmbedding.injective eq
  exact ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩

lemma boundaryAtAngle_base (c i u x h) :
    covering.projection (coveringBody.collar.boundary (boundaryAtAngle c i u)) =
      baseCollar (cusp c) (((Western.ends c).body.collar.map ((i, (x, u)), h)).val.1) 0 := by
  refine (covering.map_collar _ _).trans ?_
  have proj := bicollar_apply ((Western.ends c).port i) (x, u) (Band.pos h)
  rw [(Western.ends c).baseIndex_eq] at proj
  exact congrArg (fun z => baseCollar z.1 z.2 0) (congrArg Prod.fst proj)

lemma holeAngle_iff (c v j u x h) :
    (((Western.ends c).body.collar.map ((j, (x, u)), h)).val.1 = Western.baseAngle c v) ↔
    (∃ i, endLabel c i = j ∧ holeAngle c v i = u) := by
  have g := boundaryAtAngle_base c j u x h
  constructor
  · intro e
    rw [e, ← liftedParameter_base] at g
    obtain ⟨i, r⟩ := holeCenter_all _ _ g
    rw [← boundary_eq_liftedParameter] at r
    exact ⟨i, boundaryAtAngle_inj _ _ _ _ _
        (coveringBody.collar.isClosedEmbedding_boundary.injective r)⟩
  · rintro ⟨i, rfl, rfl⟩
    rw [boundary_eq_liftedParameter, holeCenter_base, liftedParameter_base] at g
    exact (Prod.mk.inj (Pants.pants.collaredSurface.collar.isClosedEmbedding_boundary.injective
          g.symm)).2

lemma mem_unfilledPage_iff (c v z) :
    (Western.baseAngle c v, z) ∈ region (cusp c) ↔ ofComplex z ∈
      (slice (liftedParameter c v)).complement := by
  rw [in_slice, liftedParameter_base]
  exact diskFamily.collar_mem_iff.symm

def pagePoint (c v) (x : (slice (liftedParameter c v)).complement) : region (cusp c) :=
  ⟨(Western.baseAngle c v, pageCoords (liftedParameter c v) x), (mem_unfilledPage_iff ..).mpr
      ((pageCoords_land _ x).symm ▸ x.prop)⟩

lemma liftedParameterEmb (c v) : IsClosedEmbedding (pagePoint c v) := by
  have hf : Continuous (pagePoint c v) :=
    (continuous_const.prodMk (pageCoords_emb _).continuous).subtype_mk _
  exact hf.isClosedEmbedding (fun _ _ h =>
    (pageCoords_emb _).injective (congrArg (fun x => x.val.2) h))

lemma liftedParameterImage (c v) (z : region (cusp c)) :
    z ∈ range (pagePoint c v) ↔ z.val.1 = Western.baseAngle c v := by
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · rcases z with ⟨⟨u, z⟩, h⟩
    rintro (e : u = _)
    subst u
    exact ⟨⟨ofComplex z, (mem_unfilledPage_iff ..).mp h⟩, Subtype.ext
        (Prod.ext rfl (affineCoord_ofComplex _))⟩

lemma liftedParameter_cuff (c v i x h) :
    pagePoint c v ((slice (liftedParameter c v)).collaredSurface.collar.map ((i, x), h)) =
      (Western.ends c).body.collar.map ((endLabel c i, (x, holeAngle c v i)), h) := by
  apply Subtype.ext
  apply Prod.ext
  · exact ((holeAngle_iff ..).mpr ⟨i, rfl, rfl⟩).symm
  · apply isOpenEmbedding_ofComplex.injective
    refine (pageCoords_land ..).trans ?_
    change (Western.charts (holeCenter (liftedParameter c v) i)).collar (x, Band.pos h) = _
    rw [← boundary_eq_liftedParameter]
    have proj :=
      bicollar_apply ((Western.ends c).port (endLabel c i)) (x, holeAngle c v i) (Band.pos h)
    exact congrArg Prod.snd proj

lemma liftedParameter_eq_cuff (c v z j x u h) :
    pagePoint c v z = (Western.ends c).body.collar.map ((j, (x, u)), h) ↔
      ∃ i, endLabel c i = j ∧ holeAngle c v i = u ∧
        z = (slice (liftedParameter c v)).collaredSurface.collar.map ((i, x), h) := by
  constructor
  · intro e
    obtain ⟨i, rfl, rfl⟩ := (holeAngle_iff c v j u x h).mp (by rw [← e]; rfl)
    exact ⟨i, rfl, rfl, (liftedParameterEmb c v).injective (e.trans (liftedParameter_cuff ..).symm)⟩
  · rintro ⟨i, rfl, rfl, rfl⟩
    exact liftedParameter_cuff ..

end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.WesternGenerators
import OAI.Geometry.ExoticSphere.WesternHolonomy

/-!
Compare the boundary inclusions before and after surgery by homotopy. The meridian of the solid
torus makes the filling slope trivial on the cable over C.
-/

/-! Group generators from the geometric transport paths. -/

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.Generators

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures FiberPath
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy
noncomputable section
set_option synthInstance.maxSize 8192
variable {Y M Y' : Type} [TopologicalSpace Y]
 {Z : SmoothStructure Y 3} {S : Manifold.Gluing.CollarGluing Lattice.vertical.collar
     horizontal.collar Y}
 {R : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] (F : Surgery.HandleAttachment R M Y')
 {G : Type*} [Group G]

abbrev sectionBase : Exterior := baseSection start

abbrev basePoint := F.i sectionBase

abbrev LoopGroupAtBase := LoopGroup M (Generators.basePoint F)

def latticeTransport (T : Transport M G) := T.pull F.pushout.i'

def puncturedTransport (T : Transport M G) := (latticeTransport F T).pull retract

theorem pullback_inclusion (T : Transport M G) :
    (puncturedTransport F T).pull WesternHolonomy.inclusion = latticeTransport F T := by
  rw [puncturedTransport, Transport.pull_comp, ContinuousMap.ext
      (f := retract.comp WesternHolonomy.inclusion) (g := .id _) retract_include, Transport.pull_id]

variable (T : Transport M G)

abbrev baseTransport : Transport BaseSurface G :=
  (puncturedTransport F T).pull WesternHolonomy.project.sectionMap

abbrev baseB := Pants.meridian (baseTransport F T) B 1

abbrev baseC :=
  conj ((baseTransport F T).walk connectingPath) (Pants.meridian (baseTransport F T) C negOne)

abbrev fiberP := RealPunctures.meridian (FiberPath.fiberTransport 0 (puncturedTransport F T)) 0

abbrev fiberQ := RealPunctures.meridian (FiberPath.fiberTransport 0 (puncturedTransport F T)) 1

abbrev fiberY := RealPunctures.meridian (FiberPath.fiberTransport 0 (puncturedTransport F T)) 2

def generatedSubgroup (T : Transport M G) :=
  Subgroup.closure ({fiberP F T, fiberQ F T, fiberY F T, baseB F T, baseC F T} : Set G)
-- Generation in O.
lemma generated_at_base : T.HolonomyLE (Generators.basePoint F) (generatedSubgroup F T) := by
  let K := generatedSubgroup F T
  have v :
      ∀ i : Fin 3, RealPunctures.meridian (fiberTransport 0 (puncturedTransport F T)) i ∈ K := by
    intro i; fin_cases i
    · exact Subgroup.subset_closure (by change fiberP F T ∈ ({fiberP F T, _, _, _, _} : Set G); simp)
    · exact Subgroup.subset_closure (by change fiberQ F T ∈ ({_, fiberQ F T, _, _, _} : Set G); simp)
    exact Subgroup.subset_closure (by change fiberY F T ∈ ({_, _, fiberY F T, _, _} : Set G); simp)
  have k : (puncturedTransport F T).HolonomyLE (WesternHolonomy.project.sectionMap start) K := by
    apply generated_in_bundle _ K v
    apply Pants.generated_by_B_C (baseTransport F T) K
    exact Subgroup.subset_closure (by simp [baseB, baseTransport])
    exact Subgroup.subset_closure (by simp [baseC])
  apply (westernPiece_surjective F sectionBase).pull_holonomyLE_iff.1
  change (latticeTransport F T).HolonomyLE sectionBase K
  rw [← pullback_inclusion]; rw [← inclusion_section start] at k; exact k.pull _ _

variable [PathConnectedSpace M]

abbrev transport := universalTransport (basedPaths (Generators.basePoint F))

lemma generated_eq_top : generatedSubgroup F (transport F)=⊤ := by
  have H := generated_at_base F (transport F); rw [HolonomyLE, transport, rep_refl_eq_id] at H; exact eq_top_iff.2 fun x _ => H ⟨x, rfl⟩

lemma westernGenerators {p q y b c : LoopGroupAtBase F} (h : WesternRelations p q y b c)
    (g : fiberP F (transport F) = p) (k : fiberQ F (transport F) = q)
    (i : fiberY F (transport F) = y)
    (e : baseB F (transport F) = b) (u : baseC F (transport F) = c) : Subgroup.closure
      {p, q, y, b} = ⊤ := by
  let L := Subgroup.closure ({p, q, y, b} : Set (LoopGroupAtBase F)); have C : c ∈ L := by
    rw [h.elim_c]; exact L.inv_mem (L.mul_mem (L.pow_mem (Subgroup.subset_closure (by simp)) _) (Subgroup.subset_closure (by simp)))
  have j := generated_eq_top F; rw [generatedSubgroup, g, k, i, e, u] at j; apply eq_top_iff.2; rw [← j]; apply (Subgroup.closure_le _).2
  rintro x s
  simp only [mem_insert_iff,mem_singleton_iff] at s; rcases s with r|r|r|r|r <;> rw [r]
  all_goals first | exact C | apply Subgroup.subset_closure (by simp)

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.Generators

/-! ## The seam corner-of-q comparison -/

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.BoundaryTransport

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy BarHolonomy.MatchRelations BarHolonomy.Cable
  Generators
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open Lattice.Surgery Lattice.Surgery.FilledBoundary
noncomputable section
set_option synthInstance.maxSize 8192
variable {Y M Y' : Type} [TopologicalSpace Y]
 {Z : SmoothStructure Y 3} {S : Manifold.Gluing.CollarGluing Lattice.vertical.collar
     Lattice.horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] (F : Surgery.HandleAttachment D M Y')
 {G : Type*} [Group G]

def unfilledInclusion : C(CutSpace, M) :=
  F.pushout.i'.comp ((roundedBody D).collar.boundaryMap.comp
      (⟨closeCut D, (reunionQuotient D).model.quotientMap.continuous⟩ : C(CutSpace, Y)))

abbrev cutProjection : C(BoundaryAssembly.PieceSpace, CutSpace) :=
  ⟨Surgery.cutProjection, cutQuotient.model.quotientMap.continuous⟩

def unfilledMap : C(BoundaryAssembly.PieceSpace, M) :=
  (unfilledInclusion F).comp BoundaryTransport.cutProjection

def filledInclusion : C(CutSpace, M) :=
  F.body.collar.boundaryMap.comp ⟨F.p, F.boundaryPushout.closed_left.continuous⟩

def filledMap : C(BoundaryAssembly.PieceSpace, M) :=
  (filledInclusion F).comp BoundaryTransport.cutProjection

lemma filledInclusion_eq (x : CutSpace) :
    filledInclusion F x = unfilledInclusion F (reunion.pushIn cutBody x) :=
   (F.collar_cut x 0).trans (congrArg F.i (Surgery.free_boundary D x))

lemma unfilledMap_apply (x) :
    unfilledMap F x = F.i ((roundedBody D).collar.boundary (BoundaryAssembly.projection S x)) :=
  congrArg (fun x => F.i ((roundedBody D).collar.boundary x)) (closeCut_project D x)

def fillingHomotopy : (unfilledInclusion F).Homotopy (filledInclusion F) := {
   toFun x := unfilledInclusion F ((reunion.pairedCollar cutBody).pushHomotopy x)
   continuous_toFun := (unfilledInclusion F).continuous.comp
     (reunion.pairedCollar cutBody).continuous_pushHomotopy
   map_zero_left x := congrArg _ ((reunion.pairedCollar cutBody).pushHomotopy_zero x)
   map_one_left x := (congrArg (unfilledInclusion F) ((reunion.pairedCollar cutBody).pushHomotopy_one x)).trans (filledInclusion_eq F x).symm }

lemma filling_gauge (T : Transport M G) :
    GaugeEquivalent (T.pull (unfilledMap F)) (T.pull (filledMap F)) :=
   (GaugeEquivalent.homotopic T ⟨fillingHomotopy F⟩).pull BoundaryTransport.cutProjection

abbrev cuspPiece6 : C(Space cable6Holes, BoundaryAssembly.PieceSpace) :=
  sumInr.comp (sumInr.comp (sumInl.comp (sumInr.comp sumInl)))

abbrev cuspPiece7 : C(Space CuspC.innerPants, BoundaryAssembly.PieceSpace) :=
  sumInr.comp (sumInr.comp (sumInr.comp sumInr))

abbrev cuspPiece5 : C(Space CuspC.nodePants.pants, BoundaryAssembly.PieceSpace) :=
  sumInr.comp (sumInr.comp (sumInr.comp sumInl))

private def includePiece5 (x : Space CuspC.nodePants.pants) : Unfilled.PieceSpace :=
  inr (inr (inl (inr x)))

private def includePiece6 (x : Space cable6Holes) : Unfilled.PieceSpace :=
  inr (inr (inr (inl (inl x))))

private def includePiece7 (x : Space CuspC.innerPants) : Unfilled.PieceSpace :=
  inr (inr (inr (inr (inl x))))

lemma filledMap_piece5 (x : Space CuspC.nodePants.pants) :
    westInclusion F (seam5 x) = filledMap F (cuspPiece5 x) := by
  -- Path-lift/gauge compatible comparisons.
  have e := AttachingRegions.BoundaryGluing.projection_apply F (includePiece5 x)
  exact congrArg F.body.collar.boundary e
lemma filledMap_piece6 (x : Space cable6Holes) :
    westInclusion F (MatchRelations.seam6 (includeProduct6 x)) = filledMap F (cuspPiece6 x) :=
  congrArg F.body.collar.boundary (AttachingRegions.BoundaryGluing.projection_apply F
      (includePiece6 x))

lemma filledMap_piece7 (x : Space CuspC.innerPants) :
    westInclusion F (MatchRelations.seam7 (includeProduct7 x)) = filledMap F (cuspPiece7 x) :=
  congrArg F.body.collar.boundary (AttachingRegions.BoundaryGluing.projection_apply F
      (includePiece7 x))

def includeCusp (i : Fin 3) {n : ℕ} (P : PortIndexing i n) : C(region i, Exterior) :=
  corner.blue.boundaryMap.comp (⟨P.inclusion, P.inclusion_closedEmbedding.continuous⟩ :
      C(region i, _))

def cuspCoord (i : Fin 3) (x : CirclePlane) : PantsSphereProduct :=
  ((PunctureHolonomy.Pants.leg pants i) x.1, ofComplex x.2)

lemma includeCusp_apply {n i} (P : PortIndexing i n) (x : region i) :
    (includeCusp i P x).val = cuspCoord i x.val := rfl

def embed4 : C(Space CuspB.nodePants.pants, region B) :=
  (⟨CuspB.projection, CuspB.isQuotientMap.continuous⟩ : C(CuspB.Pieces, region B)).comp sumInl

def embed5 : C(Space CuspC.nodePants.pants, region C) :=
  (⟨CuspC.projection, CuspC.isQuotientMap.continuous⟩ : C(CuspC.Pieces, region C)).comp sumInl

def embed6 : C(Space cable6Holes, region B) :=
  (⟨CuspB.projection, CuspB.isQuotientMap.continuous⟩ : C(CuspB.Pieces, region B)).comp
    (sumInr.comp sumInl)

def embed7 : C(Space CuspC.innerPants, region C) :=
  (⟨CuspC.projection, CuspC.isQuotientMap.continuous⟩ : C(CuspC.Pieces, region C)).comp sumInr

lemma unfilledMap_piece5 (x) :
    unfilledMap F (cuspPiece5 x) = F.i (includeCusp C portsC (embed5 x)) := by
  rw [unfilledMap_apply]; exact congrArg F.i (S.rounding_right_zero Rounding.standard corner _)

lemma unfilledMap_piece6 (x) :
    unfilledMap F (cuspPiece6 x) = F.i (includeCusp B portsB (embed6 x)) := by
  rw [unfilledMap_apply]; exact congrArg F.i (S.rounding_right_zero Rounding.standard corner _)

lemma unfilledMap_piece7 (x) :
    unfilledMap F (cuspPiece7 x) = F.i (includeCusp C portsC (embed7 x)) := by
  rw [unfilledMap_apply]; exact congrArg F.i (S.rounding_right_zero Rounding.standard corner _)

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.BoundaryTransport

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.BoundaryTransport

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy BarHolonomy.MatchRelations BarHolonomy.Cable
  Generators
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open Lattice.Surgery Lattice.Surgery.FilledBoundary Lattice.SolidTorus
noncomputable section
set_option synthInstance.maxSize 8192
variable {Y M Y' : Type} [TopologicalSpace Y]
 {Z : SmoothStructure Y 3} {S : Manifold.Gluing.CollarGluing Lattice.vertical.collar
     Lattice.horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] (F : Surgery.HandleAttachment D M Y')
 {G : Type*} [Group G]

abbrev cuspInclusion {n : ℕ} {i : Fin 3} (v : PortIndexing i n) :=
  WesternHolonomy.inclusion.comp (includeCusp i v)

lemma cuspInclusion_apply {n i} (v : PortIndexing i n) (x : region i) :
    (cuspInclusion v x).val = (PunctureHolonomy.Pants.leg pants i x.val.1, x.val.2) := by
  apply (show Injective includePlane from injective_id.prodMap isOpenEmbedding_ofComplex.injective); exact (inclusion_apply _).trans (includeCusp_apply v x)

variable (T : Transport M G)

def cuspTransport (U : Transport puncturedBundle G) {n : ℕ} {i : Fin 3} (v : PortIndexing i n) :=
  U.pull (cuspInclusion v)

private lemma gauge_of_comparison {P : Type} [TopologicalSpace P] {n : ℕ} {i : Fin 3}
    (v : PortIndexing i n) (p : C(P, BoundaryAssembly.PieceSpace)) (s : C(P, region i))
    (U : C(P, M)) (h : ∀ x, U x = filledMap F (p x)) (k : ∀ x, unfilledMap F (p x) =
        F.i (includeCusp i v (s x))) :
    GaugeEquivalent ((cuspTransport (puncturedTransport F T) v).pull s) (T.pull U) := by
  rw [T.pull_congr U ((filledMap F).comp p) h];
  have z : (cuspTransport (puncturedTransport F T) v).pull s = (T.pull (unfilledMap F)).pull p := by
    unfold cuspTransport puncturedTransport cuspInclusion latticeTransport; rw [T.pull_comp, T.pull_comp, T.pull_comp, T.pull_comp]
    apply T.pull_congr; intro x; exact (congrArg F.i (retract_include (includeCusp i v (s x)))).trans (k x).symm
  rw [z]; exact (filling_gauge F T).pull p

def boundaryTransport := T.pull (westInclusion F)

lemma gauge5 :
    GaugeEquivalent ((cuspTransport (puncturedTransport F T) portsC).pull embed5)
      ((BoundaryTransport.boundaryTransport F T).pull seam5) := by
  rw [BoundaryTransport.boundaryTransport, T.pull_comp]; exact gauge_of_comparison F T portsC cuspPiece5 embed5 _ (filledMap_piece5 F) (unfilledMap_piece5 F)

lemma gauge6 :
    GaugeEquivalent ((cuspTransport (puncturedTransport F T) portsB).pull embed6)
      (cableTransport6 (BoundaryTransport.boundaryTransport F T)) := by
  unfold cableTransport6 BoundaryTransport.boundaryTransport; rw [T.pull_comp, T.pull_comp]; exact gauge_of_comparison F T portsB cuspPiece6 embed6 _ (filledMap_piece6 F) (unfilledMap_piece6 F)

lemma gauge7 :
    GaugeEquivalent ((cuspTransport (puncturedTransport F T) portsC).pull embed7)
      (cableTransport7 (BoundaryTransport.boundaryTransport F T)) := by
  unfold cableTransport7 BoundaryTransport.boundaryTransport; rw [T.pull_comp, T.pull_comp]; exact gauge_of_comparison F T portsC cuspPiece7 embed7 _ (filledMap_piece7 F) (unfilledMap_piece7 F)

lemma solid_meridian_trivial (T : Transport SolidTorus.Space G) :
    TorusHolonomy.holonomy (T.pull (solid.collar.boundaryMap : C(Manifold.TorusModel.Torus,
            SolidTorus.Space))) (1 : Manifold.TorusModel.Torus) secondAxis = 1 := by
  erw [TorusHolonomy.holonomy, pull_eval (T := T)]
  rw [show (loopClass (1 : Manifold.TorusModel.Torus) secondAxis).map solid.collar.boundaryMap =
      .refl _ from ?_, eval_refl]
  apply fst_injective_iff.mpr
  let f : C(Circle × closedUnitDisk, Circle) := .fst
  change (((loopClass (1 : Manifold.TorusModel.Torus) secondAxis).map (solid.collar.boundaryMap :
          C(Manifold.TorusModel.Torus, _))).map f) = Path.Homotopic.Quotient.map (refl _) f
  erw [pathClass_map_refl, ←Path.Homotopic.Quotient.map_comp]
  let k : C(Manifold.TorusModel.Torus, Circle) := f.comp solid.collar.boundaryMap
  change ((loopClass (1 : Manifold.TorusModel.Torus) secondAxis).map k) = _; unfold loopClass
  suffices h : ((TorusHolonomy.torusLoop 1 secondAxis).map k.continuous)=Path.refl (k 1) from by rw [← Path.Homotopic.Quotient.mk_map,h]; rfl
  apply DFunLike.ext; intro t; change (1 : Circle)*Manifold.TorusModel.Tube.positiveCircleLoop t^(0 : ℤ) = k 1; simp; rfl

lemma cone7_trivial (T : Transport Cable7 G) (x : Manifold.TorusModel.Torus) :
    peripheral (T.pull includeProduct7) product7 (CircleProduct.parametrization 3) 0 x (1, 2) =
      1 := by
  have H :
      cable7Collar.boundaryMap = (TorusHolonomy.boundaryInclusion product7
          (CircleProduct.parametrization 3) 0).comp (inducedMap slope7) := rfl
  have e :=
    congrArg (fun (U : Transport Manifold.TorusModel.Torus G) => TorusHolonomy.holonomy U 1
        secondAxis) (pull_seam_eq cable7_pushout T)
  erw [solid_meridian_trivial] at e; rw [H, ← pull_comp (T := T.pull _), holonomy_transform] at e
  rw [show slope7.act (1 : Manifold.TorusModel.Torus) =
      1 by simp [TorusMatrix.act], show transform slope7 secondAxis = (1, 2) from by decide] at e
  exact isConj_one_right.1 ((show peripheral (T.pull includeProduct7) product7
        (CircleProduct.parametrization 3) 0 1 (1, 2) = 1 from e) ▸
      (peripheral_isConj (T := T.pull includeProduct7) (L := product7)
        (Q := CircleProduct.parametrization 3) (i := 0) (v := (1, 2)) 1 x))

lemma cone7_trivial_on_cusp (x : Manifold.TorusModel.Torus) :
    peripheral ((cuspTransport (puncturedTransport F T) portsC).pull embed7) product7
      (CircleProduct.parametrization 3) 0 x (1, 2) = 1 := by
  have k := gauge7 F T
  unfold peripheral; rw [holonomy_gauge (k.choose_spec.pull _), show TorusHolonomy.holonomy _ _ _ = _ from cone7_trivial ((BoundaryTransport.boundaryTransport F T).pull MatchRelations.seam7) x, map_one]

abbrev node6 := TorusHolonomy.boundaryInclusion product6 (AttachingRegions.shearCharts height6) 2

abbrev freePort7 :=
  TorusHolonomy.boundaryInclusion product7 (AttachingRegions.shearCharts height7) 1

lemma generators6 {p b : G} {x : Manifold.TorusModel.Torus} {v : G}
    (u : conj v (peripheral ((cuspTransport (puncturedTransport F T) portsB).pull embed6) product6
          (AttachingRegions.shearCharts height6) 2 x secondAxis) = b)
    (q : PathClass (node6 x) (node6 x)) (w : conj v
        (((cuspTransport (puncturedTransport F T) portsB).pull embed6).eval q) = p) :
    ∃ v, Generators6 p b ((BoundaryTransport.boundaryTransport F T).pull MatchRelations.seam6) x
      v := by
  let R := (BoundaryTransport.boundaryTransport F T).pull MatchRelations.seam6; let h := gauge6 F T; let k := h.choose (node6 x)
  refine ⟨v*k, ?_, ?_⟩
  · rw [cableSlope6_eq, ←u]
    unfold peripheral; erw [holonomy_gauge (h.choose_spec.pull _)]; rw [GroupTheory.ParitySubgroup.conj_comp_apply]; rfl
  have H : nodeTorus x = includeProduct6 (node6 x) := cable_embedding6 1 x
  refine ⟨(q.map includeProduct6).cast H H, ?_⟩; rw [eval_cast, GroupTheory.ParitySubgroup.conj_comp_apply, ←w]
  exact congrArg (conj v) (Eq.trans (h.choose_spec.eval q) (congrArg (conj k) (pull_eval ..)))

lemma generators7 {q y x7 : G} {x : Manifold.TorusModel.Torus} {v : G}
    (u : conj v (peripheral ((cuspTransport (puncturedTransport F T) portsC).pull embed7) product7
          (AttachingRegions.shearCharts height7) 1 x firstAxis) = x7)
    (e : conj v (peripheral ((cuspTransport (puncturedTransport F T) portsC).pull embed7) product7
          (AttachingRegions.shearCharts height7) 1 x secondAxis) = y)
    (k : ∀ p : PathClass (freePort7 x) (freePort7 x),
        conj v (((cuspTransport (puncturedTransport F T) portsC).pull embed7).eval p) ∈
        Subgroup.closure {q, y}) :
    ∃ v, Generators7 x7 q y ((BoundaryTransport.boundaryTransport F T).pull MatchRelations.seam7) x
      v := by
  let R := cableTransport7 (BoundaryTransport.boundaryTransport F T); let h := gauge7 F T; let u' := h.choose (freePort7 x)
  have j (v : BarHolonomy.Slope) :
      peripheral ((cuspTransport (puncturedTransport F T) portsC).pull embed7) product7
        (AttachingRegions.shearCharts height7) 1 x v = conj u'
        (peripheral7 (BoundaryTransport.boundaryTransport F T) 1 x v) :=
    holonomy_gauge (h.choose_spec.pull _) _
  have S : freeTorus x = includeProduct7 (freePort7 x) := cable_embedding7 0 x
  refine ⟨v*u', ?_, ?_, ?_⟩
  · rw [cableSlope7_eq, ← u, j, GroupTheory.ParitySubgroup.conj_comp_apply]
  · rw [cableSlope7_eq, ← e, j, GroupTheory.ParitySubgroup.conj_comp_apply]
  intro p; obtain ⟨z, H⟩ := cable7_surjective (freePort7 x) (p.cast S.symm S.symm)
  rw [GroupTheory.ParitySubgroup.conj_comp_apply, ← eval_cast (_ : Transport Cable7 G) p S.symm
      S.symm, ← H, ← pull_eval]
  have H' :
      ((cuspTransport (puncturedTransport F T) portsC).pull embed7).eval z =
        conj u' ((cableTransport7 (BoundaryTransport.boundaryTransport F T)).eval z) :=
    h.choose_spec.eval z
  exact (show conj v (conj u' ((cableTransport7 (BoundaryTransport.boundaryTransport F T)).eval
          z)) ∈ _ from H' ▸ k z)

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.BoundaryTransport

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.BoundaryTransport

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures FiberPath
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy BarHolonomy.MatchRelations BarHolonomy.Cable
  Generators
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G]
variable {i : Fin 3} {n : ℕ} {t : I} {s : Circle}

structure CuspFiber (t : I) (i : Fin 3) (s : Circle) (n : ℕ) where
  ports : PortIndexing i n
  base_eq : leg pants i s = connectingPath t

namespace CuspFiber
variable (D : CuspFiber t i s n)

abbrev inclusion := cuspInclusion D.ports

include D
theorem mem_plane {x : region i} (h : x.val.1 = s) : x.val.2 ∈ FiberPath.plane t := by
  have kx := (cuspInclusion_apply D.ports x).symm; have k : (leg pants i x.val.1, x.val.2) ∈ puncturedBundle := kx.symm ▸ (D.inclusion x).property
  rw [h, D.base_eq] at k; exact (show x.val.2 ∈ (FiberPath.punctures t).plane from (fiber_eq_plane t) ▸ (show x.val.2 ∈ WesternHolonomy.puncturedPlane (connectingPath t) from k))

def planeCoord (x : region i) (h : x.val.1 = s) :=
  (Subtype.mk x.val.2 (D.mem_plane h) : FiberPath.plane t)

lemma inclusion_coord (x : region i) (h : x.val.1 = s) :
    FiberPath.inclusion t (D.planeCoord x h) = D.inclusion x :=
  Subtype.ext (Eq.trans
      (show (connectingPath t, x.val.2) = (leg pants i x.val.1, x.val.2) from Prod.ext ((h.symm ▸ D.base_eq).symm) rfl) (cuspInclusion_apply D.ports x).symm)

def toPlane (f : C(X, region i)) (k : ∀ x, (f x).val.1 = s) : C(X, FiberPath.plane t) :=
  ⟨fun x => D.planeCoord (f x) (k x),
   (continuous_snd.comp (continuous_subtype_val.comp f.continuous)).subtype_mk _⟩

variable (T : Transport puncturedBundle G)

lemma pullback_eq {f : C(X, region i)} (k : ∀ x, (f x).val.1 = s) :
    (cuspTransport T D.ports).pull f = (FiberPath.fiberTransport t T).pull (D.toPlane f k) := by
  unfold cuspTransport FiberPath.fiberTransport; rw [T.pull_comp, T.pull_comp]; apply T.pull_congr; intro x; exact (D.inclusion_coord _ (k x)).symm

lemma coord_eq {u : FiberPath.plane t} {z : region i} (k : FiberPath.inclusion t u =
      D.inclusion z) :
    (u : ℂ) = z.val.2 :=
  (congrArg Prod.snd ((congrArg Subtype.val k).trans (cuspInclusion_apply ..)))

lemma read_in_halfPlane (c : Curve (region i)) (h : ∀ x, (c x).val.1 = s) {b : Bool}
    (u v : FiberPath.plane t)
    (U : FiberPath.inclusion t u = D.inclusion (c 0)) (V : FiberPath.inclusion t v =
        D.inclusion (c 1))
    (l : ∀ x, 0 ≤ sign b*((c x).val.2).im) : transportIn (FiberPath.fiberTransport t T) b u v =
      (cuspTransport T D.ports).read c := by
  let c' := D.toPlane c h
  have kx (x) : c' x ∈ (FiberPath.punctures t).slitPlane b :=
    (FiberPath.punctures t).mem_of_halfPlane b (l x)
  have i : c' 0 = u := Subtype.ext (D.coord_eq U).symm; have j : c' 1 = v := Subtype.ext (D.coord_eq V).symm
  rw [← i, ← j, transportIn_eq_walk (FiberPath.fiberTransport t T) (p := asPath c') kx]
  change T.read ((FiberPath.inclusion t).comp c') = T.read ((cuspInclusion _).comp c); exact congrArg T.read (ContinuousMap.ext fun x => D.inclusion_coord _ (h x))

lemma walk_in_halfPlane {U V : FiberPath.plane t} {p q : region i}
    (k : FiberPath.inclusion t U = D.inclusion p) (l : FiberPath.inclusion t V = D.inclusion q) {b}
    (c : Path p q)
    (h : ∀ x, (c x).val.1 = s) (r : ∀ x, 0 ≤ sign b*(c x).val.2.im) : transportIn
      (FiberPath.fiberTransport t T) b U V = (cuspTransport T D.ports).walk c :=
  D.read_in_halfPlane T _ h _ _ ((by exact k.trans (congrArg D.inclusion c.source.symm)))
    ((by exact l.trans (congrArg D.inclusion c.target.symm))) r

end CuspFiber

def fiberB : CuspFiber 0 Lattice.Pants.B 1 3 := ⟨portsB, connectingPath.source.symm⟩

def fiberC : CuspFiber 1 Lattice.Pants.C negOne 4 := ⟨portsC, connectingPath.target.symm⟩

lemma holonomy_first (T : Transport Manifold.TorusModel.Torus G) (x : Manifold.TorusModel.Torus) :
    TorusHolonomy.holonomy T x firstAxis = circleHolonomy (T.pull (leftSlice x.2)) x.1 1 :=
  walk_eq (p := TorusHolonomy.torusLoop x firstAxis) T (q := (circleLoop 1 x.1).map (leftSlice x.2 (A := Circle)).continuous) (fun t => Prod.ext rfl (by change x.2*Manifold.TorusModel.Tube.positiveCircleLoop t^(0 : ℤ) = x.2; simp))

lemma holonomy_second (T : Transport Manifold.TorusModel.Torus G) (x : Manifold.TorusModel.Torus) :
    TorusHolonomy.holonomy T x secondAxis = circleHolonomy (T.pull (rightSlice x.1)) x.2 1 :=
  walk_eq (p := TorusHolonomy.torusLoop x secondAxis) T (q := (circleLoop 1 x.2).map (rightSlice x.1 (B := Circle)).continuous) (fun t => Prod.ext (by change x.1*Manifold.TorusModel.Tube.positiveCircleLoop t^(0 : ℤ) = x.1; simp) rfl)

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.BoundaryTransport

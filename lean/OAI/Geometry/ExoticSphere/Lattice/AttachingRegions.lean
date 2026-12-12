import OAI.Geometry.ExoticSphere.Lattice.CableAction

/-!
The western boundary has eight attaching regions joined by eleven torus cylinders. Regions 0 through
5 are circle products and 6 and 7 are cable spaces.
-/

namespace OAI.Geometry.ExoticSphere.Lattice.FourthHoleFilling

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (AmbientGluing SmoothGluing)
open scoped ContDiff
noncomputable section

def freePort : Fin 3 → Fin 4 := ![portA, portB, portMinus]

lemma freePort_injective : Injective freePort := by
  intro i j; exact (show ∀ i j, freePort i = freePort j → i = j from by decide) i j

lemma filled_port_notMem : portPlus ∉ range freePort := by
  rintro ⟨i, e⟩; exact (show ∀ i, freePort i ≠ portPlus from by decide) i e

lemma port_cases (i : Fin 4) : i = portPlus ∨ i ∈ range freePort := by
  change _ ∨ ∃ j, freePort j = i; exact (show ∀ i : Fin 4, i = portPlus ∨ ∃ j, freePort j = i from by decide) i

def pants : Manifold.Surface.DiskFamily smoothStructure (Fin 3) :=
  ⟨fourHoledSphere.chart ∘ freePort, fun _ _ h => fourHoledSphere.pairwise_disjoint
      (freePort_injective.ne h)⟩

lemma regular : Pants.HolomorphicCharts pants := fun _ => DoubleCover.regular _

abbrev filledChart := fourHoledSphere.chart portPlus

abbrev diskMap (a : closedUnitDisk) := filledChart.map (filledChart.diskInclusion a)

lemma filledChart_mem (a : openDisk filledChart.radius) :
    filledChart.map a ∈ FourthHoleFilling.pants.complement := by
  intro h; obtain ⟨i, w, L, e⟩ := (show ∃ i, _ ∈ (fourHoledSphere.chart (freePort i)).openImage from mem_iUnion.mp h)
  exact filled_port_notMem ⟨_, fourHoledSphere.index_eq_of_map_eq (freePort i) portPlus e⟩

lemma unfilled_subset : fourHoledSphere.complement ⊆ FourthHoleFilling.pants.complement :=
  fun x hx k => hx (by
  obtain ⟨i, h⟩ := mem_iUnion.mp k; exact mem_iUnion.2 ⟨freePort i, h⟩)

lemma mem_filled_iff (x : FourthHoleFilling.pants.complement) :
    x.val ∉ fourHoledSphere.complement ↔ x.val ∈ filledChart.openImage := by
  constructor
  · intro k; obtain ⟨i,h⟩ := (mem_iUnion.mp (show x.val ∈ _ from Classical.not_not.1 k)); rcases port_cases i with rfl|⟨w,e⟩; exact h
    subst i; exact (x.2 (mem_iUnion.2 ⟨w, h⟩)).elim
  exact fun h e => e (mem_iUnion.2 ⟨portPlus, h⟩)

lemma cover (x : FourthHoleFilling.pants.complement) :
    x.val ∈ fourHoledSphere.complement ∨ x.val ∈ range diskMap := by
  by_cases e : x.val ∈ fourHoledSphere.complement; exact Or.inl e
  exact Or.inr (filledChart.closedImage_eq_range ▸ (filledChart.openImage_subset_closedImage
        ((mem_filled_iff x).1 e) : x.val ∈ filledChart.closedImage))

def winding : Fin 4 → ℤ := ![0, -3, 3, 0]

lemma exists_phase : ∃ f, BoundaryDegree.Realizes fourHoledSphere winding f :=
  BoundaryDegree.exists_realizes_of_sum_eq_zero DoubleCover.regular winding (by decide)

def phase : RiemannSphere → Circle := exists_phase.choose

lemma phase_spec : BoundaryDegree.Realizes fourHoledSphere winding phase := exists_phase.choose_spec

abbrev twist := phase_spec.rotation

abbrev heights : Fin 3 → ℤ := ![-1, 1, 3]

def marked :=
  (CircleProduct.parametrization 3).reparametrize (fun i => TorusMatrix.shear (heights i))

def pRoute : ComponentMap Unit (Fin 4 ⊕ Unit) := ⟨fun _ => inl portPlus, fun _ => fillingShear⟩

def qRoute : ComponentMap Unit (Fin 4 ⊕ Unit) := ComponentMap.reindex inr

def freeRoute : ComponentMap (Fin 3) (Fin 4 ⊕ Unit) :=
  ⟨inl ∘ freePort, fun i => TorusMatrix.shear (heights i - winding (freePort i))⟩

def matching : Matching (Fin 4 ⊕ Unit) Unit (Fin 3) := by
  refine ⟨FourthHoleFilling.pRoute, FourthHoleFilling.qRoute, FourthHoleFilling.freeRoute, ?_⟩; constructor
  · intro x y; exact (show ∀ x y, Sum.elim FourthHoleFilling.pRoute.index (Sum.elim FourthHoleFilling.qRoute.index FourthHoleFilling.freeRoute.index) x =
        Sum.elim FourthHoleFilling.pRoute.index (Sum.elim FourthHoleFilling.qRoute.index FourthHoleFilling.freeRoute.index) y → x = y from by decide) x y
  unfold Surjective; decide

abbrev filledBody := CircleProduct.body FourthHoleFilling.pants

abbrev pieces := coverProduct.sum solid

def gluing :=
  matching.gluing ((CircleProduct.parametrization 4).sum Parametrization.single)
    Parametrization.single marked

lemma realizes_gluing :
    matching.Realizes ((CircleProduct.parametrization 4).sum Parametrization.single)
      Parametrization.single marked gluing :=
  Matching.realizes_gluing ..

def includeProduct : CircleProduct.Space fourHoledSphere → CircleProduct.Space pants :=
  Prod.map id (_root_.Set.inclusion unfilled_subset) ∘ twist

lemma product_closedEmbedding : IsClosedEmbedding includeProduct := by
  have k : IsEmbedding (inclusion unfilled_subset) :=
    IsEmbedding.of_comp_iff (show IsEmbedding (Subtype.val : FourthHoleFilling.pants.complement →
          RiemannSphere) from IsEmbedding.subtypeVal) |>.1 IsEmbedding.subtypeVal
  exact (IsClosedEmbedding.id.prodMap (k.continuous.isClosedEmbedding k.injective)).comp
    twist.isClosedEmbedding

def includeDisk : closedUnitDisk → FourthHoleFilling.pants.complement :=
  fun x => ⟨diskMap x, filledChart_mem _⟩

def includeSolid : SolidTorus.Space → CircleProduct.Space pants := Prod.map id includeDisk

lemma solid_closedEmbedding : IsClosedEmbedding includeSolid := by
  apply IsClosedEmbedding.id.prodMap
  have k : IsEmbedding (Subtype.val ∘ includeDisk) := filledChart.isOpenEmbedding.1.comp
    (show IsEmbedding filledChart.diskInclusion from IsEmbedding.of_comp_iff
      (show IsEmbedding (Subtype.val : openDisk filledChart.radius → ℂ) from IsEmbedding.subtypeVal) |>.1 IsEmbedding.subtypeVal)
  have h : IsEmbedding includeDisk := IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.1 k
  exact h.continuous.isClosedEmbedding h.injective

abbrev PieceSpace := (CircleProduct.Space fourHoledSphere) ⊕ SolidTorus.Space

def glue := Sum.elim includeProduct includeSolid

lemma glue_quot : IsQuotientMap glue := by
  have h : Continuous glue :=
    product_closedEmbedding.continuous.sumElim solid_closedEmbedding.continuous
  refine h.isClosedMap.isQuotientMap h ?_; rintro ⟨t,x⟩; rcases cover x with e|⟨y,H⟩
  · let y := (t, Subtype.mk x.val e)
    exact ⟨inl (twist.symm y), congrArg (Prod.map id (_root_.Set.inclusion unfilled_subset))
        (twist.apply_symm_apply y)⟩
  exact ⟨inr (t, y), Prod.ext rfl (Subtype.ext H)⟩

end

end OAI.Geometry.ExoticSphere.Lattice.FourthHoleFilling

namespace OAI.Geometry.ExoticSphere.Lattice.FourthHoleFilling

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (AmbientGluing SmoothGluing)
open scoped ContDiff
noncomputable section

def inclusion (x : CircleProduct.Space FourthHoleFilling.pants) : Circle × RiemannSphere :=
  (x.1, x.2.val)

theorem inclusion_injective : Injective inclusion := injective_id.prodMap Subtype.val_injective

def seamChart (x : Manifold.TorusModel.Torus × Band) :=
  (x.1.1, filledChart.collar (x.1.2, Band.reflect x.2))

lemma inclusion_collar (i : Fin 4) (t : Half) (u : Manifold.TorusModel.Torus) :
    FourthHoleFilling.inclusion (includeProduct (collar fourHoledSphere i u t)) =
    (u.1 * u.2 ^ (winding i), (fourHoledSphere.chart i).collar (u.2, Band.pos t)) :=
  Prod.ext (congrArg (u.1*·) (phase_spec.on_collar i (u.2, Band.pos t))) rfl

lemma seamChart_neg (t : Half) (u : Manifold.TorusModel.Torus) :
    seamChart (u, Band.neg t) = FourthHoleFilling.inclusion
      (includeProduct (collar fourHoledSphere portPlus (fillingShear.act u) t)) := by
  rw [FourthHoleFilling.inclusion_collar]
  rw [show fillingShear.act u = (u.1*u.2^(3 : ℤ), u.2) from TorusMatrix.shear_act ..]
  have h : winding portPlus = -3 := rfl
  unfold seamChart; rw [show Band.reflect (u, Band.neg t).2 = Band.pos t from by rw [Prod.snd, Rounding.Band.flip_neg], h]
  simp [zpow_neg]

lemma seamChart_pos (t : Half) (u : Manifold.TorusModel.Torus) :
    seamChart (u, Band.pos t) = FourthHoleFilling.inclusion
      (includeSolid (solid.collar.map (u, t))) := rfl

lemma collar_p (x : Manifold.TorusModel.Torus) (t : Half) :
    pieces.collar.map (gluing.left x, t) = inl (collar fourHoledSphere portPlus
        (fillingShear.act x) t) :=
  congrArg (fun v => pieces.collar.map (v, t)) (realizes_gluing.src.map_chart () x)

lemma collar_q (x : Manifold.TorusModel.Torus) (t : Half) :
    pieces.collar.map (gluing.right x, t) = inr (solid.collar.map (x, t)) :=
  congrArg (fun v => pieces.collar.map (v, t)) ((realizes_gluing.dest.map_chart () x).trans
      (congrArg (((CircleProduct.parametrization 4).sum Parametrization.single).chart (inr ()))
        (TorusMatrix.one_act x)))

private lemma identified_of_eq {x y} (e : includeProduct x = includeSolid y) :
    ((gluing.collars pieces).embeddings).Paired (inl x) (inr y) := by
  have h : (includeProduct x).2.val ∈ fourHoledSphere.complement := (twist x).2.2
  rw [e] at h
  have k : ‖(filledChart.diskInclusion y.2).val‖ ≤ 1 := (mem_closedUnitDisk y.2.val).1 y.2.2
  have I : (diskMap y.2) ∈ filledChart.closedImage \ filledChart.openImage :=
    ⟨(filledChart.map_mem_closedImage _).2 k, (fun k => h (mem_iUnion.2 ⟨portPlus, k⟩))⟩
  rw [filledChart.disk_boundary_eq_range] at I; obtain ⟨w, I⟩ := I
  let W : OAI.Geometry.Manifold.TorusModel.Torus := (y.1, w)
  have K : seamChart (W, 0) = FourthHoleFilling.inclusion (includeSolid y) := by
    apply Prod.ext
    · rfl
    change filledChart.collar (w, Band.reflect 0) = _; exact Eq.trans (congrArg (fun v => filledChart.collar (w, v)) (show Band.reflect 0 = 0 from Band.neg_zero)) I
  exact ⟨W,
    (collar_p W 0).trans (congrArg inl (product_closedEmbedding.injective (inclusion_injective ((seamChart_neg 0 W).symm.trans (by rw [Band.neg_zero]; exact K.trans (congrArg FourthHoleFilling.inclusion e.symm)))))),
    (collar_q W 0).trans (congrArg inr (solid_closedEmbedding.injective (inclusion_injective ((seamChart_pos 0 W).symm.trans K))))⟩

lemma equivalent_of_eq (x y) (k : glue x = glue y) :
    ((gluing.collars pieces).embeddings).Identified x y := by
  apply (DisjointEmbeddings.identified_iff ..).2; rcases x with x|x <;> rcases y with y|y
  exact Or.inl (congrArg inl (product_closedEmbedding.injective k)); exact Or.inr (Or.inl (identified_of_eq k)); exact Or.inr (Or.inr (identified_of_eq k.symm)); exact Or.inl (congrArg inr (solid_closedEmbedding.injective k))

lemma free_collar (i : Fin 3) (u : Manifold.TorusModel.Torus) (t : Half) :
    filledBody.collar.map (marked.chart i u, t) = glue (pieces.collar.map
        (gluing.free (marked.chart i u), t)) := by
  erw [realizes_gluing.free.map_chart]; apply inclusion_injective; symm
  change FourthHoleFilling.inclusion (includeProduct (collar fourHoledSphere (freePort i)
        ((TorusMatrix.shear (heights i-winding (freePort i))).act u) t)) =
    FourthHoleFilling.inclusion (collar FourthHoleFilling.pants i
      ((TorusMatrix.shear (heights i)).act u) t)
  rw [FourthHoleFilling.inclusion_collar, show (TorusMatrix.shear
        (heights i-winding (freePort i))).act u = _ from
    (TorusMatrix.shear_act (heights i-winding (freePort i)) u.1 u.2), show (TorusMatrix.shear (heights i)).act u = _ from (TorusMatrix.shear_act (heights i) u.1 u.2)]
  refine Prod.ext ?_ rfl
  change u.1 * u.2^(heights i-winding (freePort i)) * u.2^ winding (freePort i) = u.1 *
    u.2^heights i
  rw [mul_assoc, ← zpow_add, sub_add_cancel]

abbrev ambientAtlas := circleStructure.prod RiemannSphere.smoothStructure

lemma inclusion_local :
    filledBody.inner.domain.atlas.LocalDiffeo FourthHoleFilling.ambientAtlas
      (FourthHoleFilling.inclusion ∘ filledBody.inner.f) :=
  SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    FourthHoleFilling.pants.localDiffeomorph_interior

lemma product_local :
    coverProduct.inner.domain.atlas.LocalDiffeo FourthHoleFilling.ambientAtlas
      (FourthHoleFilling.inclusion ∘ includeProduct ∘ coverProduct.inner.f) := by
  have h : coverProduct.PreservesCollar coverProduct _ twist := phase_spec.rotation_preservesCollar
  let f (x : CircleProduct.Space fourHoledSphere) : Circle ×RiemannSphere := (x.1, x.2.val)
  have k :
      coverProduct.inner.domain.atlas.LocalDiffeo FourthHoleFilling.ambientAtlas
        (f ∘ coverProduct.inner.f) :=
    SmoothStructure.LocalDiffeo.prod circleStructure.id_local
      fourHoledSphere.localDiffeomorph_interior
  rw [show FourthHoleFilling.inclusion ∘ includeProduct ∘ coverProduct.inner.f = f ∘
      coverProduct.inner.f ∘ h.innerDiffeo from funext fun x => ?_]
  · exact SmoothStructure.LocalDiffeo.comp h.innerDiffeo.isLocalDiffeomorph k
  exact congrArg f (CollaredManifold.PreservesCollar.map_innerDiffeo h x).symm

lemma solid_local :
    solid.inner.domain.atlas.LocalDiffeo FourthHoleFilling.ambientAtlas
      (FourthHoleFilling.inclusion ∘ includeSolid ∘ solid.inner.f) := by
  have k :
      thickness.collaredDisk.inner.domain.atlas.LocalDiffeo (planeStructure.restrict
          (openDisk filledChart.radius)) (filledChart.diskInclusion ∘
          thickness.collaredDisk.inner.f) := by
    intro x; exact SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) (openDisk filledChart.radius) _) Subtype.val_injective (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) thickness.oneSidedRegion.inside (show _ from x))
  exact SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    (SmoothStructure.LocalDiffeo.comp k filledChart.localDiffeomorph)

lemma seamChart_local :
    (smoothTorus.atlas.prod bandAtlas).LocalDiffeo FourthHoleFilling.ambientAtlas seamChart :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc circleStructure circleStructure
      bandAtlas).isLocalDiffeomorph (SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod circleStructure.id_local Manifold.Gluing.reflection.isLocalDiffeomorph) filledChart.localDiffeomorph_collar))

def quotient : SmoothGluing pieces gluing filledBody glue := by
  apply BoundaryPairing.AmbientGluing.smoothGluing (p := FourthHoleFilling.inclusion)
    (K := FourthHoleFilling.ambientAtlas) (j := seamChart)
  refine ⟨inclusion_injective, FourthHoleFilling.inclusion_local,
      SmoothStructure.localDiffeo_of_sum _ _ _ product_local solid_local, seamChart_local,
      fun x t => (seamChart_neg t x).trans (congrArg (FourthHoleFilling.inclusion ∘ glue) (collar_p x t).symm),
      fun x t => (seamChart_pos t x).trans (congrArg (FourthHoleFilling.inclusion ∘ glue) (collar_q x t).symm), ?_, glue_quot, equivalent_of_eq⟩
  intro x t; obtain ⟨i, x, rfl⟩ := marked.chart_cover x; exact free_collar i x t

end

end OAI.Geometry.ExoticSphere.Lattice.FourthHoleFilling

/-! ## The polygon sectors after corner filling -/

namespace OAI.Geometry.ExoticSphere.Lattice.AttachingRegions

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (AmbientGluing SmoothGluing)
open scoped ContDiff
noncomputable section

abbrev region3 := CircleProduct.body CuspA.pants

abbrev region4 := CircleProduct.body CuspB.nodePants.pants

abbrev region5 := CircleProduct.body CuspC.nodePants.pants

abbrev region6 := CableFilling.body6

abbrev region7 := CableFilling.body7

-- Sum order always by the bar, then which bar end its seam will attach to.

abbrev PortPair (n : ℕ) := Fin n ⊕ Fin n

abbrev Port := (PortPair 3) ⊕ ((PortPair 3) ⊕ ((PortPair 3) ⊕ (PortPair 2)))

abbrev port0 : Fin 3 → Port := inl ∘ inl

abbrev port3 : Fin 3 → Port := inl ∘ inr

abbrev port1 : Fin 3 → Port := inr ∘ inl ∘ inl

abbrev port2 : Fin 3 → Port := inr ∘ inl ∘ inr

abbrev port4 : Fin 3 → Port := inr ∘ inr ∘ inl ∘ inl

abbrev port5 : Fin 3 → Port := inr ∘ inr ∘ inl ∘ inr

abbrev port6 : Fin 2 → Port := inr ∘ inr ∘ inr ∘ inl

abbrev port7 : Fin 2 → Port := inr ∘ inr ∘ inr ∘ inr

abbrev height0 := FourthHoleFilling.heights

abbrev height1 : Fin 3 → ℤ := ![0, 1, 0]

abbrev height2 : Fin 3 → ℤ := ![0, 0, 1]

abbrev height3 : Fin 3 → ℤ := ![0, 0, 1]

abbrev height4 : Fin 3 → ℤ := ![0, 0, 2]

abbrev height5 : Fin 3 → ℤ := ![0, 0, 1]

abbrev pair03 := FourthHoleFilling.filledBody.sum region3

abbrev pair12 := baseProduct.sum baseProduct

abbrev pair45 := region4.sum region5

abbrev pair67 := region6.sum region7

abbrev body := pair03.sum (pair12.sum (pair45.sum pair67))

abbrev shearCharts (h : Fin 3 → ℤ) :=
  (CircleProduct.parametrization 3).reparametrize (TorusMatrix.shear ∘ h)

abbrev charts03 := (shearCharts height0).sum (shearCharts height3)

abbrev charts12 := (shearCharts height1).sum (shearCharts height2)

abbrev charts45 := (shearCharts height4).sum (shearCharts height5)

abbrev charts67 := freeCharts.sum freeCharts

abbrev charts := charts03.sum (charts12.sum (charts45.sum charts67))

abbrev Slot := Fin 11

def source : ComponentMap Slot Port :=
  ComponentMap.reindex ![port0 0, port1 A, port2 A, port0 1, port1 B, port2 B, port0 2, port1 C,
      port2 C, port6 1, port7 1]

def target : ComponentMap Slot Port := {
  index := ![port3 0, port3 1, port3 2, port6 0, port4 0, port4 1, port5 0, port7 0, port5 1,
      port4 2, port5 2]
  matrix := fun i => if i = 1 ∨ i = 2 then TorusMatrix.midpointReflection else TorusMatrix.swap }

set_option synthInstance.maxSize 4096 in
def matching : Matching AttachingRegions.Port Slot Empty := by
  refine ⟨source, target, ComponentMap.reindex Empty.elim, ?_⟩; constructor
  · unfold Injective; decide
  unfold Surjective; decide

def slotCharts : Parametrization (tori Slot) Slot := Parametrization.copies _

def gluing := matching.gluing charts slotCharts Parametrization.empty

lemma realizes_gluing : matching.Realizes charts slotCharts Parametrization.empty gluing :=
  Matching.realizes_gluing ..

end

end OAI.Geometry.ExoticSphere.Lattice.AttachingRegions

namespace OAI.Geometry.ExoticSphere.Lattice.AttachingRegions.Unfilled

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing)
open scoped ContDiff
noncomputable section

set_option synthInstance.maxSize 2048

abbrev coverCharts := CircleProduct.parametrization 4

abbrev charts12 := (CircleProduct.parametrization 3).sum (CircleProduct.parametrization 3)

abbrev nodePair := pair45

abbrev charts45 := (CircleProduct.parametrization 3).sum (CircleProduct.parametrization 3)

abbrev cuspCharts := CircleProduct.parametrization 3

abbrev charts6 := (CircleProduct.parametrization 3).sum Parametrization.single

abbrev charts7 := (CircleProduct.parametrization 3).sum Parametrization.single

abbrev charts0 := (CircleProduct.parametrization 4).sum Parametrization.single

abbrev pieces03 := FourthHoleFilling.pieces.sum region3

abbrev pieces67 := source6.sum source7

abbrev east := nodePair.sum pieces67

abbrev pieces := pieces03.sum (pair12.sum east)

abbrev charts03 := charts0.sum (CircleProduct.parametrization 3)

abbrev charts67 := charts6.sum charts7

abbrev eastCharts := Unfilled.charts45.sum Unfilled.charts67

abbrev charts := Unfilled.charts03.sum (Unfilled.charts12.sum eastCharts)

open Manifold.TorusGluing.MarkedEquiv (reassocLeft refl reassocRight swapLast swapMiddle)

def separateSolid7 :
    MarkedEquiv east eastCharts (((nodePair).sum (source6.sum product7)).sum solid)
      ((Unfilled.charts45.sum (charts6.sum (CircleProduct.parametrization 3))).sum
        Parametrization.single) := by
  exact ((MarkedEquiv.id nodePair Unfilled.charts45).sum (reassocLeft (P := source6))).trans
    reassocLeft

def moveSolid7 : MarkedEquiv (pair12.sum east) (Unfilled.charts12.sum eastCharts)
    ((pair12.sum (nodePair.sum (source6.sum product7))).sum solid)
      ((Unfilled.charts12.sum (Unfilled.charts45.sum (charts6.sum
            (CircleProduct.parametrization 3)))).sum Parametrization.single) :=
    ((MarkedEquiv.id pair12 Unfilled.charts12).sum separateSolid7).trans reassocLeft

def separateSolid0 :
    MarkedEquiv pieces03 Unfilled.charts03 ((coverProduct.sum region3).sum solid)
      ((coverCharts.sum Unfilled.cuspCharts).sum Parametrization.single) := swapLast

def cuspBC := pair45.sum (source6.sum product7)

def chartsBC := Unfilled.charts45.sum (charts6.sum (CircleProduct.parametrization 3))

def cuspPieces := ((coverProduct.sum region3).sum (pair12.sum cuspBC))

def regroupBC :
    MarkedEquiv cuspBC chartsBC (CuspB.body.sum CuspC.body)
      (CuspB.parametrization.sum CuspC.parametrization) := swapMiddle

abbrev cuspPieceCharts :=
  ((coverCharts.sum Unfilled.cuspCharts).sum (Unfilled.charts12.sum chartsBC))

def separateSolids :
    MarkedEquiv Unfilled.pieces Unfilled.charts (Unfilled.cuspPieces.sum solidEnds)
      (cuspPieceCharts.sum cutCharts) :=
  (separateSolid0.sum moveSolid7).trans swapMiddle

def regroupCusps :
    MarkedEquiv Unfilled.cuspPieces cuspPieceCharts BoundaryAssembly.pieces
      BoundaryAssembly.pieceCharts := by
  let S := CuspB.body.sum CuspC.body; let A := pair12.sum S
  exact ( ((MarkedEquiv.id (coverProduct.sum region3) (coverCharts.sum Unfilled.cuspCharts)).sum
        ((MarkedEquiv.id pair12 Unfilled.charts12).sum regroupBC)).trans MarkedEquiv.swapMiddle)

def regroup :
    MarkedEquiv Unfilled.pieces Unfilled.charts FilledBoundary.pieces FilledBoundary.pieceCharts :=
  separateSolids.trans (regroupCusps.sum (MarkedEquiv.id solidEnds cutCharts))

def unmarkedMatching (h : Fin 3 → ℤ) : Matching (Fin 3) Empty (Fin 3) := { Matching.empty (Fin 3) with freeRoute := ⟨_root_.id, TorusMatrix.shear ∘ h⟩ }

def emptyGluing : BoundaryPairing (boundary 3) (OpenManifold.empty 2) (boundary 3) :=
  BoundaryPairing.none _

lemma realizes_empty (h : Fin 3 → ℤ) :
    (unmarkedMatching h).Realizes (CircleProduct.parametrization 3) Parametrization.empty
      (shearCharts h) emptyGluing :=
  ⟨⟨fun x => x.elim⟩, ⟨fun x => x.elim⟩, ⟨fun _ _ => rfl⟩⟩

def matching :=
  (FourthHoleFilling.matching.sum (unmarkedMatching height3)).sum
    (((unmarkedMatching height1).sum (unmarkedMatching height2)).sum
      (((unmarkedMatching height4).sum (unmarkedMatching height5)).sum
        (CableFilling.matching6.sum CableFilling.matching7)))

def gluing :=
  (FourthHoleFilling.gluing.sum emptyGluing).sum ((emptyGluing.sum emptyGluing).sum
      ((emptyGluing.sum emptyGluing).sum (CableFilling.seam6.sum CableFilling.seam7)))

abbrev Seam := ((Unit⊕Empty)⊕((Empty⊕Empty)⊕((Empty⊕Empty)⊕(Unit⊕Unit))))

def seamCharts :=
  (Parametrization.single.sum Parametrization.empty).sum
    ((Parametrization.empty.sum Parametrization.empty).sum
      ((Parametrization.empty.sum Parametrization.empty).sum
        (Parametrization.single.sum Parametrization.single)))

lemma realizes_gluing :
    Unfilled.matching.Realizes Unfilled.charts Unfilled.seamCharts AttachingRegions.charts gluing :=
  (FourthHoleFilling.realizes_gluing.sum (realizes_empty height3)).sum
    (((realizes_empty height1).sum (realizes_empty height2)).sum
      (((realizes_empty height4).sum (realizes_empty height5)).sum
        (realizes_seam6.sum realizes_seam7)))

abbrev FilledSpace :=
  (CircleProduct.Space FourthHoleFilling.pants ⊕ CircleProduct.Space CuspA.pants) ⊕
    ((CircleProduct.Space pants ⊕ CircleProduct.Space pants) ⊕
      ((CircleProduct.Space CuspB.nodePants.pants ⊕ CircleProduct.Space CuspC.nodePants.pants) ⊕
        (CableFilling.Cable6 ⊕ CableFilling.Cable7)))

abbrev PieceSpace :=
  (FourthHoleFilling.PieceSpace ⊕ CircleProduct.Space CuspA.pants) ⊕
    ((CircleProduct.Space pants ⊕ CircleProduct.Space pants) ⊕
      ((CircleProduct.Space CuspB.nodePants.pants ⊕ CircleProduct.Space CuspC.nodePants.pants) ⊕
        ((CircleProduct.Space CuspB.cableProfile.pants ⊕ SolidTorus.Space) ⊕
          (CircleProduct.Space CuspC.innerPants ⊕ SolidTorus.Space))))

def projection : Unfilled.PieceSpace → FilledSpace :=
  Sum.map (Sum.map FourthHoleFilling.glue _root_.id) (Sum.map (Sum.map _root_.id _root_.id)
      (Sum.map (Sum.map _root_.id _root_.id) (Sum.map CableFilling.project6 CableFilling.project7)))

def quotient : SmoothGluing Unfilled.pieces Unfilled.gluing AttachingRegions.body projection :=
  (FourthHoleFilling.quotient.sum (BoundaryPairing.identityGluing region3)).sum
    (((BoundaryPairing.identityGluing baseProduct).sum
        (BoundaryPairing.identityGluing baseProduct)).sum
     (((BoundaryPairing.identityGluing region4).sum (BoundaryPairing.identityGluing region5)).sum (quotient6.sum quotient7)))

end

end OAI.Geometry.ExoticSphere.Lattice.AttachingRegions.Unfilled

/-! ## The marking on the framed seams of Y -/

namespace OAI.Geometry.ExoticSphere.Lattice.AttachingRegions.BoundaryGluing

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition SolidTorus Surgery CableFilling BoundaryAssembly
  Surgery.FilledBoundary
open Unfilled
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 2048

abbrev FilledSeam := ((Fin 12) ⊕ Empty) ⊕ CutPort

def gluing := Unfilled.gluing.thenPair AttachingRegions.gluing

def matching := Unfilled.matching.extend AttachingRegions.matching

lemma realizes_gluing :
    BoundaryGluing.matching.Realizes Unfilled.charts (Unfilled.seamCharts.sum slotCharts)
      Parametrization.empty gluing :=
  Unfilled.realizes_gluing.extend AttachingRegions.realizes_gluing

def seamIndex : (Unfilled.Seam ⊕ Slot) → FilledSeam := Sum.elim
  (Sum.elim (Sum.elim (fun (_ : Unit) => inr (inl ())) Empty.elim)
      (Sum.elim (Sum.elim Empty.elim Empty.elim) (Sum.elim
      (Sum.elim Empty.elim Empty.elim) (Sum.elim (fun (_ : Unit) => inl (inl 11)) (fun (_ : Unit) => inr (inr ()))))))
  (fun i : Slot => inl (inl i.castSucc))

lemma seamIndex_bijective : Bijective seamIndex := by
  constructor
  · intro i j; exact (show ∀ i j, seamIndex i = seamIndex j → i = j from by decide) i j
  unfold Surjective; decide

def seamMap :=
  BoundaryGluing.matching.inducedMap FilledBoundary.matching regroup.componentMap seamIndex
    fun _ => true

set_option maxRecDepth 12288 in
lemma compatible :
    BoundaryGluing.matching.Compatible FilledBoundary.matching regroup.componentMap
      BoundaryGluing.seamMap (ComponentMap.id Empty) := by
  decide

def seamEquiv :=
  (Unfilled.seamCharts.sum slotCharts).diffeomorph FilledBoundary.seamCharts BoundaryGluing.seamMap
    seamIndex_bijective

lemma gluingEquiv :
    BoundaryPairing.Compatible BoundaryGluing.gluing FilledBoundary.gluing regroup.boundaryEquiv
      seamEquiv (reflDiffeo _) :=
  BoundaryGluing.realizes_gluing.transport_of_bijective FilledBoundary.realizes_gluing
    regroup.realizes (Parametrization.Realizes.id Parametrization.empty) seamIndex_bijective
    compatible

variable {Y0 M X : Type} [TopologicalSpace Y0] {Z : SmoothStructure Y0 3}
  {S : CollarGluing vertical.collar horizontal.collar Y0}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace X] (F : HandleAttachment D M X)

def piecesQuotient :
    SmoothGluing Unfilled.pieces BoundaryGluing.gluing
      (CollaredManifold.ofBoundaryless F.boundaryAtlas) (FilledBoundary.projection F ∘
        regroup.homeomorph) :=
  gluingEquiv.transfer
    regroup.preservesCollar (FilledBoundary.quotient F) (CollaredManifold.PreservesCollar.refl _)

def projection : FilledSpace → X := Unfilled.quotient.factorMap (piecesQuotient F)

def quotient :
    SmoothGluing AttachingRegions.body AttachingRegions.gluing
      (CollaredManifold.ofBoundaryless F.boundaryAtlas) (BoundaryGluing.projection F) :=
  Unfilled.quotient.factorGluing (piecesQuotient F)

lemma projection_apply (x) :
    BoundaryGluing.projection F (Unfilled.projection x) = FilledBoundary.projection F
      (regroup.homeomorph x) :=
  BoundaryPairing.SmoothGluing.factorMap_apply ..

end

end OAI.Geometry.ExoticSphere.Lattice.AttachingRegions.BoundaryGluing

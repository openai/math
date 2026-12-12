import OAI.Geometry.ExoticSphere.Decomposition.OrientedTransport
import OAI.Geometry.Manifold.Collars.PrismBicollar

/-!
The dividing curve and transport of the punctured page give a separating prism bicollar in the
unfilled western piece.
-/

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
open OAI.Geometry.ExoticSphere.Decomposition.Seams hiding latticeRegion
open Sum (inl inr)
open Lattice.WestDecomposition Lattice.HorizontalFace Lattice.Pants Lattice.Surgery
  Lattice.SolidTorus Filling

attribute [local instance] Manifold.Collars.RoundedPrism.shortenedPrism_cornerTori

variable {b : Manifold.Collars.PrismBicollar middlePage lattice} {s : b.Shortening}

structure PrismSplitting (s : b.Shortening) where
  half : ∀ c, Manifold.Collars.PrismParametrization s c (unfilledPage c)

namespace PrismSplitting
variable (g : PrismSplitting s)

def unfilledCut : UnfilledCut (seamPrism s.collarScale) :=
  (s.compatible.cornerSplitting (T := fun c => Manifold.Collars.RoundedPrism.prism (unfilledPage c))
    (Manifold.Collars.Rounding.collarChange lattice s.collarScale).symm (fun c => (g.half c).roundedEquiv)).swap

lemma seamCollar_eq (c x t) :
    (unfilledSide g.unfilledCut c).seamCollar x t = b.bicollar (x, s.scaledHeight c t) := by
  cases c
  · exact s.via false x t
  exact s.via true x t

lemma inclusion (c x) :
    (unfilledSide g.unfilledCut c).inclusion x = ((g.half c).roundedEquiv.homeomorph x).val := by
  cases c <;> rfl

lemma range_inclusion (c) : range (unfilledSide g.unfilledCut c).inclusion = b.side c := by
  rw [show (unfilledSide g.unfilledCut c).inclusion = Subtype.val ∘
      (g.half c).roundedEquiv.homeomorph from
    funext (g.inclusion c), (g.half c).roundedEquiv.homeomorph.surjective.range_comp, Subtype.range_val]
  rfl

lemma seam_read (c x) (h : x ∈ (g.half c).fixedSet)
    (r : x ∈ range (Manifold.Collars.RoundedPrism.prism
          (unfilledPage c)).manifold.collar.boundary) :
    (unfilledSide g.unfilledCut c).inclusion x = ((g.half c).point x).val :=
  (g.inclusion c x).trans (congrArg _ ((g.half c).roundedEquiv_read x h r))

end PrismSplitting
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western.PrismCut
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.CollarWidth
open scoped _root_.Manifold ContDiff

open Lattice.HorizontalFace PlanarSection Transport Manifold.Collars.CollarCoordinate
open Filling (lattice)

section

def basePoint (x : Exterior) : BasePants := x.val.1

def fiberCoord (x : Exterior) : ℂ := affineCoord x.val.2

lemma no_peak (x : Exterior) : x.val.2 ≠ infty :=
  fun e => HorizontalFace.infinity_notMem (basePoint x) ((show (basePoint x, infty) =
        x.val from Prod.ext rfl e.symm) ▸ x.prop)

lemma fiberCoord_land (x) : ofComplex (fiberCoord x) = x.val.2 := ofComplex_affineCoord (no_peak x)

lemma mem_fiber (x) : inFiber (basePoint x) (fiberCoord x) := by
  rw [inFiber, fiberCoord_land]; exact x.prop

lemma basePoint_con : Continuous basePoint := continuous_subtype_val.fst

lemma fiberCoord_con : Continuous fiberCoord := by
  apply isOpenEmbedding_ofComplex.isEmbedding.continuous_iff.mpr
  rw [show ofComplex ∘ fiberCoord = Prod.snd ∘ Subtype.val from funext fiberCoord_land]
  exact continuous_subtype_val.snd

lemma coords_ext {x y} (b : basePoint x = basePoint y) (p : fiberCoord x = fiberCoord y) : x = y :=
  Subtype.ext (Prod.ext b (by rw [← fiberCoord_land, ← fiberCoord_land, p]))

def coords (x) := (baseCoord (basePoint x), fiberCoord x)

lemma coords_emb : IsClosedEmbedding coords :=
  ((baseCoord_closedEmbedding.continuous.comp basePoint_con).prodMk
      fiberCoord_con).isClosedEmbedding
    fun _ _ h => coords_ext (baseCoord_closedEmbedding.injective (congrArg Prod.fst h))
      (congrArg Prod.snd h)

abbrev coordsInside := coords ∘ lattice.manifold.inner.f

lemma coords_local :
    lattice.manifold.inner.domain.atlas.LocalDiffeo (smoothPlane.prod smoothPlane).atlas
      coordsInside := by
  intro x
  exact SmoothStructure.LocalDiffeoAt.comp
    (SmoothStructure.localDiffeoAt_inclusion (A := (Manifold.PuncturedBundle.DiskFamily.productPatch (P := pantsBody)).domain.atlas)
      (diskFamily.innerDomain diskWidth) x)
    (SmoothStructure.LocalDiffeoAt.prod (pantsCoords_pos.regular _) (localDiffeomorphAt_affineCoord _ (no_peak (lattice.manifold.inner.f x))))

lemma coords_inj : Injective coordsInside :=
  coords_emb.injective.comp lattice.manifold.inner.open_emb.injective

abbrev horizontalCollar := corner.blue

abbrev verticalCollar := corner.red

abbrev horizontalDepth := Manifold.Collars.Rounding.collarCoord horizontalCollar

abbrev verticalDepth := Manifold.Collars.Rounding.collarCoord verticalCollar

lemma roundsPair :
    RoundsPair horizontalDepth verticalDepth (Manifold.Collars.Rounding.collarOf lattice) :=
  Manifold.Collars.Rounding.round_roundsPair West.decomposition corner

lemma clear {x} (h : ¬horizontalDepth.IsZero x) (v : ¬verticalDepth.IsZero x) :
    x ∈ range lattice.manifold.inner.f := by
  rw [lattice.manifold.mem_inner_iff, ← Manifold.Collars.Rounding.collarCoord_hit]
  exact mt (roundsPair.zero_iff _).mp (not_or.mpr ⟨h, v⟩)

lemma basePoint_preservesCollar {w} (x) :
    PreservesCollar w horizontalDepth (Manifold.Collars.Rounding.collarOf pantsRegion) basePoint
      x := by
  by_cases h : horizontalDepth.IsZero x
  · obtain ⟨y, rfl⟩ := (Manifold.Collars.Rounding.collarCoord_hit ..).mp h
    exact Manifold.Collars.Rounding.collarCoord_preservesCollar _ _ basePoint_con.continuousAt
      (Eventually.of_forall fun _ => ⟨_, rfl, rfl⟩)
  exact .away basePoint_con.continuousAt h (mt (fun a =>
    (Manifold.Collars.Rounding.collarCoord_hit ..).mpr ((diskFamily.mem_range_liftBoundary x).mpr ((Manifold.Collars.Rounding.collarCoord_hit ..).mp a))) h)

lemma horizontal {x y j t}
    (a : basePoint x = pantsBody.collar.boundary j) (b : basePoint y = pantsBody.collar.map (j, t))
    (p : fiberCoord y = fiberCoord x) :
    ∃ z, x = horizontalCollar.boundary z ∧ y = horizontalCollar.map (z, t) := by
  obtain ⟨z, rfl⟩ := (diskFamily.mem_range_liftBoundary x).mpr ⟨j, a.symm⟩
  obtain rfl : z.val.1 = j := pantsBody.collar.isClosedEmbedding_boundary.injective a
  exact ⟨z, rfl, coords_ext b p⟩

structure FiberEmbedding (w : PageParameter) (p : BasePants) (f : ℂ → ℂ)
    (g : (pageOf w).X → Exterior) :
    Prop where
  transportsPage : TransportsPage (project w) p f
  base (x) : basePoint (g x) = p
  page (x) : fiberCoord (g x) = f (pageCoords w x)

variable {w : PageParameter} {p : BasePants} {f : ℂ → ℂ} {g : (pageOf w).X → Exterior}

lemma FiberEmbedding.inj (h : FiberEmbedding w p f g) : Injective g :=
  fun x y e => (pageCoords_emb _).injective
    (h.transportsPage.bij.1 ((h.page x).symm.trans ((congrArg fiberCoord e).trans (h.page y))))

lemma FiberEmbedding.cover (h : FiberEmbedding w p f g) {y} (e : basePoint y = p) :
    y ∈ range g := by
  obtain ⟨z, ez⟩ := h.transportsPage.bij.2 (fiberCoord y)
  obtain ⟨x, ex⟩ := inFiber_leaf w z ((h.transportsPage.carries z).mp (by rw [ez, ← e]; exact mem_fiber _))
  exact ⟨x, coords_ext ((h.base x).trans e.symm) (by rw [h.page, ex, ez])⟩

lemma FiberEmbedding.cuff (h : FiberEmbedding w p f g) {v} (k : MovesHoles w v f)
    (hv : project v = p)
    (i x t) :
    g ((pageOf w).body.collar.map ((i, x), t)) =
      verticalCollar.map ((x, Western.holeCenter v i), t) := by
  refine coords_ext ((h.base _).trans ((holeCenter_base v i).trans hv).symm) ?_
  rw [h.page]
  apply isOpenEmbedding_ofComplex.injective
  rw [fiberCoord_land]
  exact k.mark_fwd _ i _ (pageCoords_land ..)

lemma FiberEmbedding.through (h : FiberEmbedding w p f g) (y) :
    ∃ z, ∀ t, g ((pageOf w).body.collar.map (y, t)) = verticalCollar.map (z, t) := by
  obtain ⟨_, e, k⟩ := h.transportsPage.follow w rfl
  exact ⟨_, h.cuff k e y.1 y.2⟩

lemma FiberEmbedding.mem_boundary_of_zero_verticalDepth (h : FiberEmbedding w p f g) {x}
    (m : verticalDepth.IsZero (g x)) :
    x ∈ range (pageOf w).body.collar.boundary := by
  obtain ⟨v, hv, k⟩ := h.transportsPage.follow w rfl
  obtain ⟨⟨α, j⟩, e⟩ := (Manifold.Collars.Rounding.collarCoord_hit ..).mp m
  obtain ⟨i, rfl⟩ := holeCenter_all v j
    ((congrArg basePoint e).trans ((h.base x).trans hv.symm))
  exact ⟨(i, α), h.inj ((h.cuff k hv i α 0).trans e)⟩

end

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure IsCollarChart (p : Manifold.Collars.CollarCoordinate X) (g : Y × Half → X) : Prop where
  emb : IsOpenEmbedding g
  time (y t) : p.depth (g (y, t)) = t
  setDepth_eq (y t u) : p.setDepth (g (y, t)) u = g (y, u)

variable {p : Manifold.Collars.CollarCoordinate X} {g : Y × Half → X}

def productChart (g : Y × Half → X) (z : (Y × Z) × Half) := (g (z.1.1, z.2), z.1.2)

lemma IsCollarChart.productChart (h : IsCollarChart p g) :
    IsCollarChart (p.param Z) (productChart g) where
  emb :=
    (h.emb.prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp
        ((IsOpenEmbedding.id.prodMap (Homeomorph.prodComm _ _).isOpenEmbedding).comp
          (Homeomorph.prodAssoc _ _ _).isOpenEmbedding))
  time _ _ := h.time ..
  setDepth_eq _ _ _ := Prod.ext (h.setDepth_eq ..) rfl

lemma isCollarChart (a : Collar Y X) :
    IsCollarChart (Manifold.Collars.Rounding.collarCoord a) a.map :=
  ⟨a.emb, Manifold.Collars.Rounding.collarCoord_at _, Manifold.Collars.Rounding.collarCoord_set _⟩

lemma IsCollarChart.preservesCollar {W : Type} [TopologicalSpace W] (h : IsCollarChart p g)
    (b : Collar W Z)
    {w : Prop} {f : X → Z} (y : Y) (c : ContinuousAt f (g (y, 0)))
    (d : ∀ᶠ z in 𝓝 (y, (0 : Half)), ∃ m, f (g (z.1, 0)) = b.boundary m ∧
      f (g z) = b.map (m, z.2)) :
    PreservesCollar w p (Manifold.Collars.Rounding.collarCoord b) f (g (y, 0)) := by
  refine .ofGerm c ?_ (fun _ => ?_)
  · apply h.emb.isOpenMap.nhds_le
    rw [mem_map]
    filter_upwards [d] with ⟨x, t⟩ e
    obtain ⟨_, -, e⟩ := e
    change (Manifold.Collars.Rounding.collarCoord b).depth (f (g _)) = _
    rw [e, Manifold.Collars.Rounding.collarCoord_at, h.time]
  apply (h.emb.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le ((y, 0), (0 : Half))
  rw [mem_map]
  have l : Tendsto (Prod.map Prod.fst id)
      (𝓝 ((y, (0 : Half)), (0 : Half))) (𝓝 (y, 0)) :=
    continuousAt_fst.prodMap_nhds tendsto_id
  filter_upwards [continuousAt_fst.eventually d, l.eventually d]
    with ⟨⟨x, t⟩, u⟩ et eu
  obtain ⟨m, a, e⟩ := et
  obtain ⟨n, v, k⟩ := eu
  obtain rfl := b.isClosedEmbedding_boundary.injective (a.symm.trans v)
  change (Manifold.Collars.Rounding.collarCoord b).setDepth (f (g (x, t))) u =
    f (p.setDepth (g (x, t)) u)
  rw [e, Manifold.Collars.Rounding.collarCoord_set, h.setDepth_eq]
  exact k.symm

variable {n : ℕ} (S : Manifold.Collars.CompactPiece n)

def endCollar (b : Bool) : S.X × Half → (Manifold.Collars.RoundedPrism.prism S).X :=
  Prod.map id (intervalCollar b)

lemma at_endCollar (b) :
    IsCollarChart (Manifold.Collars.RoundedPrism.radialDepth S) (endCollar S b) where
  emb := IsOpenEmbedding.id.prodMap (intervalCollar_emb b)
  time x t := by
    cases b
    · exact Manifold.Collars.Rounding.collarCoord_at (Manifold.Collars.RoundedPrism.prismCorner
          S).blue (inl x) t
    exact Manifold.Collars.Rounding.collarCoord_at (Manifold.Collars.RoundedPrism.prismCorner
        S).blue (inr x) t
  setDepth_eq x t u := by
    cases b
    · exact Manifold.Collars.Rounding.collarCoord_set (Manifold.Collars.RoundedPrism.prismCorner
          S).blue (inl x) t u
    exact Manifold.Collars.Rounding.collarCoord_set (Manifold.Collars.RoundedPrism.prismCorner
        S).blue (inr x) t u

lemma endCollar_ends (r : ClosedBand) :
    (∃ b, intervalCollar b 0 = r) ∨ r ∈ range ClosedBand.into := by
  rw [ClosedBand.mem_range_into]
  by_cases h : r = ClosedBand.left 0
  · exact Or.inl ⟨false, h.symm⟩
  by_cases k : r = ClosedBand.right 0
  · exact Or.inl ⟨true, k.symm⟩
  exact Or.inr ⟨h, k⟩

lemma radialDepth_free (x r) :
    ¬(Manifold.Collars.RoundedPrism.radialDepth S).IsZero (x, ClosedBand.into r) :=
  fun h => (CollaredCylinder.endCollar_boundary ..).mp
    ((Manifold.Collars.Rounding.collarCoord_hit ..).mp h) (mem_range_self r)

lemma page_edge {x r} :
    (Manifold.Collars.RoundedPrism.pageDepth S).IsZero (x, r) ↔ x ∈ range S.body.collar.boundary :=
  (Manifold.Collars.Rounding.collarCoord_hit ..).trans (Collar.prodRight_boundary ..)

lemma under_anchor (b t) : ClosedBand.neg (intervalCollar b t) = intervalCollar (!b) t := by
  cases b
  · rfl
  exact ClosedBand.neg.left_inv _

def orientHeight : Bool → (ClosedBand : Type) ≃ₜ ClosedBand
  | false => ClosedBand.neg
  | true => Homeomorph.refl _

def orientBand : Bool → Band → Band
  | false => Band.reflect
  | true => id

def orientEnd : Bool → Bool → Bool
  | false => not
  | true => id

lemma orientHeight_tip (c b t) :
    orientHeight c (intervalCollar b t) = intervalCollar (orientEnd c b) t := by
  cases c
  · exact under_anchor ..
  rfl

lemma orientHeight_into (c x) :
    orientHeight c (ClosedBand.into x) = ClosedBand.into (orientBand c x) := by
  cases c <;> rfl

lemma orientHeight_local (c) : bandAtlas.LocalDiffeo bandAtlas (orientBand c) := by
  cases c
  · exact Manifold.Gluing.reflection.isLocalDiffeomorph
  exact bandAtlas.id_local

lemma orientHeight_involutive (c r) : orientHeight c (orientHeight c r) = r := by
  cases c
  · exact ClosedBand.neg.left_inv r
  rfl

end

private lemma narrow :
    ∃ e : CollarRescaling, ∀ x v, TransportsPage (project middle)
      (bicollar (v, e.band x)) (transportAcrossCurve (v, e.band x)) := by
  obtain ⟨s, hs, sub⟩ := (mem_nhds_subtype Band 0 _).mp transportAcrossCurve_transportsPage
  obtain ⟨e, k⟩ := exists_rescaling hs
  exact ⟨e, fun x v => sub (k x) v trivial⟩

def normalScale := narrow.choose

abbrev scaledNormal := PrismCut.normalScale.band

lemma scaledNormal_transportsPage (x v) :
    TransportsPage (project middle) (bicollar (v, scaledNormal x))
      (transportAcrossCurve (v, scaledNormal x)) :=
  narrow.choose_spec x v

lemma scaledNormal_con : Continuous scaledNormal :=
  (IsLocalDiffeomorph.contMDiff (rescale_positive PrismCut.normalScale).regular).continuous

abbrev CutDomain := (Manifold.Collars.RoundedPrism.prism middlePage).X × Band

def cutCoords (x : CutDomain) := (ClosedBand.neg x.1.2, scaledNormal x.2)

def fiber (x : CutDomain) := transportAcrossCurve (cutCoords x) (pageCoords middle x.1.1)

def cut (x : CutDomain) : Exterior :=
  ⟨(bicollar (cutCoords x), ofComplex (fiber x)),
    ((scaledNormal_transportsPage _ _).carries _).mpr (leaf_inFiber _ _)⟩

lemma fiberCoord_cut (x) : fiberCoord (cut x) = fiber x := affineCoord_ofComplex _

lemma cut_fiberEmbedding (r x) :
    FiberEmbedding middle (bicollar (ClosedBand.neg r, scaledNormal x))
      (transportAcrossCurve (ClosedBand.neg r, scaledNormal x))
      (fun y => cut ((y, r), x)) :=
  ⟨scaledNormal_transportsPage x _, fun _ => rfl, fun _ => fiberCoord_cut _⟩

lemma cut_con : Continuous cut := by
  have c : Continuous cutCoords :=
    (ClosedBand.neg.continuous.comp continuous_fst.snd).prodMk (scaledNormal_con.comp continuous_snd)
  have f : Continuous fiber :=
    transportAcrossCurve_con c ((pageCoords_emb _).continuous.comp continuous_fst.fst)
  exact ((bicollar_con.comp c).prodMk (isOpenEmbedding_ofComplex.continuous.comp f)).subtype_mk _

lemma cut_inj : Injective cut := by
  rintro ⟨⟨y, r⟩, x⟩ ⟨⟨z, s⟩, w⟩ e
  obtain ⟨a, b⟩ := Prod.mk.inj (bicollar_inj (congrArg basePoint e))
  obtain rfl := ClosedBand.neg.injective a
  obtain rfl := (Manifold.Collars.Rounding.collarReparam_strict PrismCut.normalScale).injective b
  exact Prod.ext (Prod.ext ((cut_fiberEmbedding r x).inj e) rfl) rfl

lemma cut_page (p) :
    PreservesCollar True ((Manifold.Collars.RoundedPrism.pageDepth middlePage).param Band)
      verticalDepth cut p := by
  obtain ⟨⟨y, r⟩, x⟩ := p
  by_cases h : y ∈ range middlePage.body.collar.boundary
  · obtain ⟨y, rfl⟩ := h
    refine (isCollarChart (Manifold.Collars.RoundedPrism.prismCorner
          middlePage).red).productChart.preservesCollar verticalCollar ((y, r), x)
      cut_con.continuousAt (Eventually.of_forall ?_)
    rintro ⟨⟨⟨z, s⟩, w⟩, t⟩
    obtain ⟨m, e⟩ := (cut_fiberEmbedding s w).through z
    exact ⟨m, e 0, e t⟩
  exact .away cut_con.continuousAt (mt (page_edge _).mp h)
    (mt (cut_fiberEmbedding r x).mem_boundary_of_zero_verticalDepth h)

lemma cut_radialDepth (p) :
    PreservesCollar True ((Manifold.Collars.RoundedPrism.radialDepth middlePage).param Band)
      horizontalDepth cut p := by
  obtain ⟨⟨y, r⟩, x⟩ := p
  rcases endCollar_ends r with ⟨b,rfl⟩ | ⟨r,rfl⟩
  · refine (at_endCollar middlePage b).productChart.preservesCollar horizontalCollar
      (y, x) cut_con.continuousAt ?_
    have c : Continuous (fun z : (middlePage.X × Band) × Half => (z.2, scaledNormal z.1.2)) :=
      continuous_snd.prodMk (scaledNormal_con.comp continuous_fst.snd)
    have k := c.continuousAt (x := ((y, x), 0))
    filter_upwards [k.eventually (bicollar_tip (!b) (scaledNormal x)),
      k.eventually (transportAcrossCurve_lift (!b) (scaledNormal x))] with ⟨⟨z, w⟩, t⟩ a d
    refine PrismCut.horizontal (j := (A, endAngle (!b) (scaledWidth (scaledNormal w)))) ?_ ?_ ?_
    · change bicollar (ClosedBand.neg (intervalCollar b 0), scaledNormal w) = _
      rw [under_anchor]
      exact (bicollar_tip ..).self_of_nhds
    · change bicollar (ClosedBand.neg (intervalCollar b t), scaledNormal w) = _
      rw [under_anchor]
      exact a
    rw [fiberCoord_cut, fiberCoord_cut]
    change transportAcrossCurve (ClosedBand.neg (intervalCollar b t), scaledNormal w) _ =
      transportAcrossCurve (ClosedBand.neg (intervalCollar b 0), scaledNormal w) _
    rw [under_anchor, under_anchor]
    exact congrFun d _
  refine .away cut_con.continuousAt (radialDepth_free middlePage y r) ?_
  rw [← (basePoint_preservesCollar (w := True) _).zero_iff]
  exact mt (Manifold.Collars.Rounding.collarCoord_hit ..).mp ((pantsBody.mem_inner_iff _).mp
      (bicollar_in (Band.reflect r) (scaledNormal x)))

abbrev CutInterior :=
  (Manifold.Collars.RoundedPrism.prism middlePage).manifold.inner.domain.prod openBand

def enter (x : CutInterior.X) : CutDomain :=
  ((Manifold.Collars.RoundedPrism.prism middlePage).manifold.inner.f x.1, x.2)

lemma cut_inner (x) : cut (enter x) ∈ range lattice.manifold.inner.f :=
  clear
    (mt (cut_radialDepth _).zero_iff.mp (radialDepth_free middlePage _ _))
    (mt (cut_page _).zero_iff.mp (mt (page_edge middlePage).mp
          (middlePage.body.inner_not_boundary _)))

def cutIn := lattice.manifold.inner.pull _ cut_inner

lemma cutIn_hit (x) : lattice.manifold.inner.f (cutIn x) = cut (enter x) :=
  lattice.manifold.inner.map_pull ..

lemma skew_local {n} {S : OpenManifold n} (u : Orientation.Field S)
    {D : OpenManifold 4} {g : D.X → lattice.manifold.inner.domain.X}
    (j : D.X → S.X × ℂ) (jm : D.atlas.LocalDiffeo (S.prod smoothPlane).atlas j)
    (p : S.X → ℂ) (pm : S.atlas.LocalDiffeo smoothPlane.atlas p)
    (f : S.X → ℂ → ℂ)
    (fm : ∀ z, SmoothComplexAt (S.prod smoothPlane) (uncurry f) z)
    (pos : ∀ y, Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
        Manifold.Orientation.complexOrientation (f y))
    (e : ∀ x, coordsInside (g x) = (p (j x).1, f (j x).1 (j x).2)) :
    D.atlas.LocalDiffeo lattice.manifold.inner.domain.atlas g := by
  have eq : coordsInside ∘ g = (Prod.map p id ∘ Skein.FramedFamily.over (uncurry f)) ∘ j := funext e
  intro x
  apply SmoothStructure.cancel_left (coords_local _) coords_inj
  rw [eq]
  exact jm.comp ((ValidWidth.over_pos u _ fm pos).regular.comp (pm.prod smoothPlane.atlas.id_local))
    x

lemma cut_local : CutInterior.atlas.LocalDiffeo lattice.manifold.inner.domain.atlas cutIn := by
  refine skew_local (D := CutInterior) (Manifold.Orientation.rightFirst
      Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation)
    (fun x => ((Band.reflect x.1.2, x.2), pageInteriorCoords middle x.1.1)) ?_
    (fun z => baseCoord (bicollar (ClosedBand.into z.1, scaledNormal z.2))) ?_
    (fun z => transportAcrossCurve (ClosedBand.into z.1, scaledNormal z.2)) ?_ (fun z => (scaledNormal_transportsPage ..).pos) ?_
  · exact SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.prodAssoc middlePage.body.inner.domain.atlas bandAtlas bandAtlas).isLocalDiffeomorph
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodComm ..).isLocalDiffeomorph
        (SmoothStructure.LocalDiffeo.prod (SmoothStructure.LocalDiffeo.prod Manifold.Gluing.reflection.isLocalDiffeomorph bandAtlas.id_local)
          (page_positive _).regular))
  · exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod bandAtlas.id_local
        (rescale_positive PrismCut.normalScale).regular)
      bicollar_pos.regular
  · intro x
    refine transportAcrossCurve_smooth (S := (openBand.prod openBand).prod smoothPlane)
      (v := fun x => ClosedBand.into x.1.1) (x := fun x => scaledNormal x.1.2)
      (z := Prod.snd) ?_ ?_ Skein.FramedFamily.smoothAt_snd.atPoint
    · exact (IsLocalDiffeomorphAt.contMDiffAt (Manifold.Orientation.positive_band_val.regular
            _)).comp x
        ((Skein.FramedFamily.smoothAt_fst (A := openBand) (B := openBand)).atPoint.comp x
          (Skein.FramedFamily.smoothAt_fst (B := smoothPlane)).atPoint)
    · exact (IsLocalDiffeomorphAt.contMDiffAt ((rescale_positive PrismCut.normalScale).regular
            _)).comp x
        ((Skein.FramedFamily.smoothAt_snd (A := openBand) (B := openBand)).atPoint.comp x
          (Skein.FramedFamily.smoothAt_fst (B := smoothPlane)).atPoint)
  intro x
  unfold coordsInside
  rw [comp_apply, cutIn_hit]
  exact Prod.ext rfl (fiberCoord_cut _)

def halfLattice (c) := basePoint ⁻¹' halfRegion c

lemma cut_range (y) :
    y ∈ range (fun x => cut (x, 0)) ↔ basePoint y ∈ range Transport.centralCurve := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨ClosedBand.neg x.2, congrArg bicollar (Prod.ext rfl
          (Manifold.Collars.Rounding.collarReparam_zero PrismCut.normalScale).symm)⟩
  rintro ⟨v, h⟩
  obtain ⟨r, rfl⟩ := ClosedBand.neg.surjective v
  obtain ⟨x, e⟩ := (cut_fiberEmbedding r 0).cover
    (h.symm.trans (congrArg bicollar (Prod.ext rfl (Manifold.Collars.Rounding.collarReparam_zero PrismCut.normalScale).symm)))
  exact ⟨_, e⟩

def prismBicollar : Manifold.Collars.PrismBicollar middlePage lattice where
  radialCoord := horizontalDepth
  pageCoord := verticalDepth
  ambient := roundsPair
  bicollar := cut
  inj := cut_inj
  side := halfLattice
  closed c := (separatingCut.closed c).preimage basePoint_con
  cover := by
    change basePoint ⁻¹' (separatingCut.side false ∪ separatingCut.side true) = univ
    rw [separatingCut.cover, preimage_univ]
  meet := by
    change basePoint ⁻¹' (separatingCut.side false ∩ separatingCut.side true) = _
    rw [separatingCut.meet]
    exact (Set.ext cut_range).symm
  left x t := (separatingCut.left _ (scaledNormal t)).trans (by
    change scaledNormal t ≤ 0 ↔ t ≤ 0
    exact (iff_of_eq (congrArg _ (Manifold.Collars.Rounding.collarReparam_zero
            PrismCut.normalScale).symm)).trans
      (Manifold.Collars.Rounding.collarReparam_strict PrismCut.normalScale).le_iff_le)
  right x t := (separatingCut.right _ (scaledNormal t)).trans (by
    change 0 ≤ PrismCut.normalScale.band t ↔ 0 ≤ t
    simpa only [Manifold.Collars.Rounding.collarReparam_zero] using
      ((Manifold.Collars.Rounding.collarReparam_strict PrismCut.normalScale).le_iff_le (a := 0) (b := t)))
  interiorMap := cutIn
  interior_local := cut_local
  read _ _ := cutIn_hit _
  radial := cut_radialDepth
  page := cut_page

lemma exists_shortening : Nonempty prismBicollar.Shortening :=
  let ⟨p, h⟩ := CollarRescaling.exists_short 1 one_pos le_rfl
  let ⟨s, _⟩ := prismBicollar.shortening p h
  ⟨s⟩

def shortening := exists_shortening.some

end Decomposition.Western.PrismCut

end

end OAI.Geometry.ExoticSphere

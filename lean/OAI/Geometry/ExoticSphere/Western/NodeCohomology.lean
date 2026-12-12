import OAI.Geometry.ExoticSphere.Decomposition.PageBoundaries
import OAI.Geometry.ExoticSphere.VertexCharge.ProductFraming
import OAI.Geometry.ExoticSphere.VertexCharge.RibbonNormalForm
import OAI.Geometry.ExoticSphere.Western.PageBounds

/-!
The exact sequence at the node torus gives a decomposition in degree one and rules out two-torsion
in degree two of compactly supported cohomology.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts
open Decomposition Skein.EnhancedSewing AnnularWords Skein.FramedCurve _root_.OAI.Geometry.ExoticSphere.Western.Cap Pages
open Decomposition.Western
open Set Function

def productEmbedding (c : Bool) :
    Manifold.Collars.OrientedEmbedding (pantsVertex c).toCollaredPiece.inside
      (filledPage c).toCollaredPiece.inside where
  f := (vertexGluing c).L.inside
  inj := (vertexGluing c).L.openEmb.injective
  preservesOrientation := vertexGluingPosL c

def cableEmbedding (c : Bool) :
    Manifold.Collars.OrientedEmbedding (cablePiece c).toCollaredPiece.inside
      (filledPage c).toCollaredPiece.inside where
  f := (vertexGluing c).R.inside
  inj := (vertexGluing c).R.openEmb.injective
  preservesOrientation := vertexGluingPosR c

theorem disjoint_pieces (c : Bool) :
    Disjoint (range (productEmbedding c).f) (range (cableEmbedding c).f) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  obtain ⟨z, g, -⟩ := ((vertexGluing c).intersect_iff _ _).mp
    (((vertexGluing c).L.formula x).symm.trans ((congrArg _ h.symm).trans ((vertexGluing c).R.formula y)))
  exact ((pantsVertex c).body.mem_inner_iff _).mp (mem_range_self x) ⟨_, g⟩

abbrev ProductLink (c : Bool) := Ribbon (pantsVertex c).toCollaredPiece.inside.toOpenManifold

abbrev CableLink (c : Bool) := Ribbon (cablePiece c).toCollaredPiece.inside.toOpenManifold

abbrev PageLink (c : Bool) := Ribbon (filledPage c).toCollaredPiece.inside.toOpenManifold

def joinLinks (c : Bool) (x : ProductLink c) (y : CableLink c) : PageLink c :=
  (x.place (productEmbedding c)).union (y.place (cableEmbedding c))
    ((disjoint_pieces c).mono (image_subset_range _ _) (image_subset_range _ _))

abbrev VertexModels := ∀ i, VertexCharge.SeamModel Seams.decomposition i

def IsSplitLink (T : VertexModels) (c flag : Bool) (a : PageLink c) : Prop :=
  ∃ (x : ProductLink c) (y : CableLink c),
    (T (pantsIndex c)).NormalForm false x ∧
    (T (Seams.cableVertex c)).NormalForm flag y ∧
    a = joinLinks c x y

variable {h : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}

def ofEmbedding (T : VertexModels) (c : Bool)
    (e : Manifold.Collars.OrientedEmbedding s.surface.cylinder.inside
        (filledPage c).toCollaredPiece.inside)
    (n : s.Label → ℕ)
    (nh : WritheCorrection.HasPhaseLift (filledPage c).toCollaredPiece) :
      PageBounds (filledPage c).toCollaredPiece s where
  emb := e
  num := n
  elem t := ∃ f a, IsSplitLink T c f a ∧ a.CompatibleFrame t.w
  elementaryPicture t := ∃ a, IsSplitLink T c true a ∧ a.CompatibleFrame t.w
  elementary _ ht := ⟨_, ht⟩
  noHalves := nh

end Western.PageCharts

end

end OAI.Geometry.ExoticSphere

/-!
## W topology

Our calculation, as elsewhere, uses compact cohomology (no duality needed).
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts
open Set Function Filter _root_.Topology OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
  Decomposition Skein.FramedCurve
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation Manifold.TorusGluing
open Incidence Decomposition.Western Decomposition.Seams
open scoped VertexCharge.CohomologyCharts

variable (c : Bool)

abbrev PageInterior := (filledPage c).toCollaredPiece.inside.X

abbrev ProductInterior := (pantsVertex c).toCollaredPiece.inside.X

abbrev CableInterior := (cablePiece c).toCollaredPiece.inside.X

local instance (M : Manifold.Collars.CompactPiece 2) : LocallyCompactSpace M.toCollaredPiece.inside.X :=
  M.body.inner.open_emb.locallyCompactSpace

def nodeTorus (x : Angles) : PageInterior c := (vertexGluing c).bicollar (x, 0)

lemma nodeTorus_product x :
    (filledPage c).body.inner.f (nodeTorus c x) =
      (vertexGluing c).L.point ((pantsVertex c).body.collar.boundary (pantsGluingChart c x)) := by
  rw [nodeTorus, ← Band.neg_zero, (vertexGluing c).neg]
  rfl

lemma nodeTorus_cable x :
    (filledPage c).body.inner.f (nodeTorus c x) =
      (vertexGluing c).R.point ((cablePiece c).body.collar.boundary (cableGluingChart c x)) := by
  rw [nodeTorus, ← Band.pos_zero, (vertexGluing c).pos]
  rfl

lemma productLeg_cases : ∀ c j, j = pantsGluingLeg c ∨ ∃ k, pantsOuterLeg c k = j := by decide

lemma cableLeg_cases : ∀ c j, j = cableGluingLeg c ∨ j = cableOuterLeg c := by decide

lemma relativePair :
    OpenClosedPair (Sum.elim (productEmbedding c).f (cableEmbedding c).f) (nodeTorus c) := by
  constructor
  · exact (productEmbedding c).embedding.sumElim (cableEmbedding c).embedding
      (Sum.elim_injective.mpr
      ⟨(productEmbedding c).inj, (cableEmbedding c).inj, fun x y h =>
        disjoint_left.mp (disjoint_pieces c) (mem_range_self x) ⟨y, h.symm⟩⟩)
  · exact ((vertexGluing c).bicollarEmb.continuous.comp
      (continuous_id.prodMk continuous_const)).isClosedEmbedding
      fun _ _ h => congrArg Prod.fst ((vertexGluing c).bicollarEmb.injective h)
  ext z
  constructor
  · rintro ⟨x|x,rfl⟩ ⟨y,h⟩
    · apply ((pantsVertex c).body.mem_inner_iff _).mp (mem_range_self x)
      exact ⟨_, (vertexGluing c).L.emb.injective
        (((nodeTorus_product c y).symm.trans (congrArg _ h)).trans ((vertexGluing c).L.formula x))⟩
    · apply ((cablePiece c).body.mem_inner_iff _).mp (mem_range_self x)
      exact ⟨_, (vertexGluing c).R.emb.injective
        (((nodeTorus_cable c y).symm.trans (congrArg _ h)).trans ((vertexGluing c).R.formula x))⟩
  intro hz
  rcases (vertexGluing c).cover ((filledPage c).body.inner.f z) with ⟨x,h⟩ | ⟨x,h⟩
  · by_cases g : x ∈ range (pantsVertex c).body.collar.boundary
    swap
    · obtain ⟨a, rfl⟩ := ((pantsVertex c).body.mem_inner_iff _).mpr g
      exact ⟨.inl a, (filledPage c).body.inner.open_emb.injective
        (((vertexGluing c).L.formula a).trans h)⟩
    exfalso
    obtain ⟨b, rfl⟩ := g
    obtain ⟨⟨i, y⟩, rfl⟩ := (legCharts (pantsIndex c)).equiv.surjective b
    rcases productLeg_cases c i with rfl | ⟨j,rfl⟩
    · obtain ⟨a, rfl⟩ := (TorusMatrix.shear (-fiberTwist c)).diffeomorph.surjective y
      exact hz ⟨a, (filledPage c).body.inner.open_emb.injective ((nodeTorus_product c a).trans h)⟩
    · exact ((filledPage c).body.mem_inner_iff _).mp (mem_range_self z)
        ⟨_, (cuffP c j y 0).symm.trans h⟩
  · by_cases g : x ∈ range (cablePiece c).body.collar.boundary
    swap
    · obtain ⟨a, rfl⟩ := ((cablePiece c).body.mem_inner_iff _).mpr g
      exact ⟨.inr a, (filledPage c).body.inner.open_emb.injective
        (((vertexGluing c).R.formula a).trans h)⟩
    exfalso
    obtain ⟨b, rfl⟩ := g
    obtain ⟨⟨i, y⟩, rfl⟩ := (legCharts (cableVertex c)).equiv.surjective b
    rcases cableLeg_cases c i with rfl | rfl
    · obtain ⟨a, rfl⟩ := (cableMatrix c).diffeomorph.surjective y
      exact hz ⟨a, (filledPage c).body.inner.open_emb.injective ((nodeTorus_cable c a).trans h)⟩
    · exact ((filledPage c).body.mem_inner_iff _).mp (mem_range_self z)
        ⟨_, (cuffQ c y 0).symm.trans h⟩

lemma push_factors {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space X] [T2Space Y] [T2Space Z]
    {f : X → Z} {g : Y → Z}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (le : range f ⊆ range g)
    {k : ℕ} (x : Hc X k) :
    ∃ y, push hg k y = push hf k x := by
  choose h e using fun x => le (mem_range_self x)
  have eq : f = g ∘ h := (funext e).symm
  exact ⟨_, (VertexCharge.push_comp_eq (hg.of_comp h (eq ▸ hf)) hg eq x).symm⟩

lemma nodePush_factors_through_cable {k : ℕ} (x : Hc VertexCharge.TorusBand k) :
    ∃ y, push (cableEmbedding c).embedding k y = push (vertexGluing c).bicollarEmb k x := by
  have a : VertexCharge.OrientedBandEmbedding (posBand ∘ VertexCharge.SeamModel.shallow) (-1) :=
    VertexCharge.orientedBandEmbedding_neg
    ((continuous_subtype_val.comp VertexCharge.SeamModel.shallow_cts).subtype_mk _)
    (fun _ _ e => VertexCharge.SeamModel.shallow_anti e)
  have b := VertexCharge.band_push a (-x)
  rw [neg_one_smul, neg_neg] at b
  refine (show push (vertexGluing c).bicollarEmb k x =
      push ((vertexGluing c).bicollarEmb.comp (.prodMap .id a.emb)) k (-x) from
      ((push_comp (.prodMap .id a.emb) (vertexGluing c).bicollarEmb _).trans
        (congrArg _ b)).symm) ▸ ?_
  refine push_factors _ _ ?_ _
  rintro _ ⟨z, rfl⟩
  exact ⟨_, ((vertexGluing c).bicollar_upper z.1 (VertexCharge.SeamModel.shallow z.2)).symm⟩

abbrev productLeg : IncidentSlots (pantsIndex c) := (legIndex _).symm (pantsGluingLeg c)

lemma productLegPush_factors_through_cable (T : VertexModels) (x : Hc VertexCharge.TorusBand 2) :
    ∃ y, push (cableEmbedding c).embedding 2 y =
    push (productEmbedding c).embedding 2
      (push ((T _).leg_open (productLeg c) VertexCharge.SeamModel.shallow_cts
          VertexCharge.SeamModel.shallow_anti) 2 x) := by
  have h :=
    (T _).leg_open (productLeg c) VertexCharge.SeamModel.shallow_cts
      VertexCharge.SeamModel.shallow_anti
  have sub :
      range ((productEmbedding c).f ∘ VertexCharge.SeamModel.leg decomposition
          (productLeg c) VertexCharge.SeamModel.shallow) ⊆
      range (vertexGluing c).bicollar := by
    rintro _ ⟨⟨z, w⟩, rfl⟩
    obtain ⟨a, rfl⟩ := (TorusMatrix.shear (-fiberTwist c)).diffeomorph.surjective z
    exact ⟨_, ((vertexGluing c).bicollar_under a (VertexCharge.SeamModel.shallow w)).trans
      (congrArg (fun b => (productEmbedding c).f ((pantsVertex c).body.innerCollar (b, VertexCharge.SeamModel.shallow w)))
        (boundaryCharts_chart (pantsIndex c) (pantsGluingLeg c) _).symm)⟩
  obtain ⟨z, e⟩ :=
    push_factors ((productEmbedding c).embedding.comp h) (vertexGluing c).bicollarEmb sub x
  obtain ⟨y, f⟩ := nodePush_factors_through_cable c z
  exact ⟨y, (f.trans e).trans (push_comp h (productEmbedding c).embedding x)⟩

local instance : LocallyCompactSpace (ProductInterior c ⊕ CableInterior c) :=
  (relativePair c).openEmbedding.locallyCompactSpace

def cohomologySum (k : ℕ) :
    (Hc (ProductInterior c) k × Hc (CableInterior c) k) ≃+ Hc (ProductInterior c ⊕ CableInterior c)
      k :=
  OpenClosedPair.disjoint_sum ⟨.inl,.inr,by ext (_|_) <;> simp⟩ .inr k

lemma push_cohomologySum {k : ℕ} (x y) :
    push (relativePair c).openEmbedding k (cohomologySum c k (x, y)) =
      push (productEmbedding c).embedding k x + push (cableEmbedding c).embedding k y :=
  (map_add (push (relativePair c).openEmbedding k) _ _).trans (congrArg₂ (· + ·)
    (push_comp .inl (relativePair c).openEmbedding x).symm
    (push_comp .inr (relativePair c).openEmbedding y).symm)

lemma leg_plane {r : HeightSplitting} {p : SeamDecomposition r} {i : Seam}
    (T : VertexCharge.SeamModel p i)
    (h : VertexCharge.cable i = false) (j : IncidentSlots i) :
    ∃ f : Hc (VertexCharge.piece p i).inside.X 2 →+ ℤ × ℤ,
      Surjective (f ∘ push (T.leg_open j VertexCharge.SeamModel.shallow_cts
            VertexCharge.SeamModel.shallow_anti) 2) := by
  have dual (ℓ : VertexCharge.Label) :
      ∃ g : VertexCharge.Charges 2 →+ ℤ, g (VertexCharge.edge ℓ) = 1 := by
    cases ℓ with
    | none => exact ⟨-(Pi.evalAddMonoidHom _ 0),rfl⟩
    | some k => exact ⟨Pi.evalAddMonoidHom _ k, Pi.single_eq_same ..⟩
  obtain ⟨g, hg⟩ := dual (T.freeBoundaries j).val
  refine ⟨((AddMonoidHom.id _).prodMap g).comp (T.prodChargeClass h).toAddMonoidHom, ?_⟩
  rintro ⟨x, y⟩
  refine ⟨VertexCharge.torusBandChargeClass.symm (x + T.height j * y, -y), ?_⟩
  simp only [Function.comp_apply,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [T.leg_chargeClass j VertexCharge.SeamModel.shallow_cts VertexCharge.SeamModel.shallow_anti,
      AddEquiv.apply_symm_apply]
  rw [map_sub, map_zsmul, map_zsmul, T.prodChargeClass_fiber, T.prodChargeClass_peripheral]
  exact Prod.ext (by simp) (by simp [hg, -zsmul_eq_mul])

variable (T : VertexModels)
include T

lemma delta_has_leftInverse :
    ∃ f : Hc (ProductInterior c ⊕ CableInterior c) 2 →+ Hc Angles 1,
      LeftInverse f ((relativePair c).delta (by decide)) := by
  obtain ⟨f, hf⟩ := leg_plane (T (pantsIndex c)) (by cases c <;> rfl) (productLeg c)
  let δ := (relativePair c).delta (by decide : 1 < 2)
  let g := (f.comp (AddMonoidHom.fst (Hc (ProductInterior c) 2) _)).comp
    (cohomologySum c 2).symm.toAddMonoidHom
  have sur : Surjective (g ∘ δ) := by
    intro z
    obtain ⟨x, rfl⟩ := hf z
    obtain ⟨y, h⟩ := productLegPush_factors_through_cable c T x
    let x' : Hc (ProductInterior c) 2 := push ((T _).leg_open (productLeg c)
      VertexCharge.SeamModel.shallow_cts VertexCharge.SeamModel.shallow_anti) 2 x
    obtain ⟨a, e⟩ := ((relativePair c).exact_push (by decide : 1 < 2)
      (cohomologySum c 2 (x',-y))).mp (by rw [push_cohomologySum,_root_.map_neg,h]; exact add_neg_cancel _)
    refine ⟨a, (congrArg g e).trans ?_⟩
    exact congrArg (fun p => f p.1) ((cohomologySum c 2).symm_apply_apply _)
  have inj : Injective (g ∘ δ) := by
    have i := Module.End.injective_of_surjective ℤ (ℤ × ℤ)
      (f := ((g.comp δ).comp VertexCharge.torusPhaseClass.symm.toAddMonoidHom).toIntLinearMap)
      (sur.comp VertexCharge.torusPhaseClass.symm.surjective)
    intro a b
    obtain ⟨x, rfl⟩ := VertexCharge.torusPhaseClass.symm.surjective a
    obtain ⟨y, rfl⟩ := VertexCharge.torusPhaseClass.symm.surjective b
    exact fun e => congrArg _ (i e)
  let e := AddEquiv.ofBijective (g.comp δ) ⟨inj, sur⟩
  exact ⟨e.symm.toAddMonoidHom.comp g, e.symm_apply_apply⟩

theorem degreeOne_decomposes (x : Hc (PageInterior c) 1) :
    ∃ y z, push (productEmbedding c).embedding 1 y + push (cableEmbedding c).embedding 1 z = x := by
  obtain ⟨f, hf⟩ := delta_has_leftInverse c T
  obtain ⟨a,rfl⟩ := ((relativePair c).exact_pull 1 x).mp (hf.injective <|
    ((relativePair c).exact_delta (by decide)).apply_apply_eq_zero x |>.trans (map_zero _).symm)
  obtain ⟨⟨y, z⟩, rfl⟩ := (cohomologySum c 1).surjective a
  exact ⟨_, _, (push_cohomologySum c y z).symm⟩

omit T in
theorem degreeTwo_decomposes_of_double (x : Hc (PageInterior c) 2)
    {y z} (h : push (productEmbedding c).embedding 2 y + push (cableEmbedding c).embedding 2 z =
        x+x) :
    ∃ y z, push (productEmbedding c).embedding 2 y + push (cableEmbedding c).embedding 2 z = x := by
  rw [← push_cohomologySum] at h
  obtain ⟨a,rfl⟩ := ((relativePair c).exact_pull 2 x).mp (VertexCharge.twiceFree_of_coords VertexCharge.torusChargeClass _ <| by
    rw [← map_add, ← h]
    exact ((relativePair c).exact_pull 2).apply_apply_eq_zero _)
  obtain ⟨⟨y, z⟩, rfl⟩ := (cohomologySum c 2).surjective a
  exact ⟨_, _, (push_cohomologySum c y z).symm⟩

theorem noTwoTorsion : NoTwoTorsion (PageInterior c) := by
  have free : NoTwoTorsion (ProductInterior c ⊕ CableInterior c) := by
    intro x hx
    let e := (cohomologySum c 2).symm
    have h := (map_add e _ _).symm.trans ((congrArg e hx).trans (map_zero _))
    exact e.injective ((Prod.ext
      ((T (pantsIndex c)).twiceFree _ (congrArg Prod.fst h))
      ((T (cableVertex c)).twiceFree _ (congrArg Prod.snd h))).trans (map_zero _).symm)
  obtain ⟨f, hf⟩ := delta_has_leftInverse c T
  intro x hx
  obtain ⟨y, z, e⟩ :=
    degreeTwo_decomposes_of_double c x (y := 0) (z := 0) (by rw [hx, map_zero, map_zero, add_zero])
  rw [← push_cohomologySum] at e
  set a := cohomologySum c 2 (y, z)
  obtain ⟨p, hp⟩ := ((relativePair c).exact_push (by decide : 1 < 2) (a+a)).mp
    ((map_add _ _ _).trans ((congrArg (fun t => t+t) e).trans hx))
  rw [show p = f a + f a from
    (hf p).symm.trans ((congrArg f hp).trans (map_add _ _ _)), map_add] at hp
  refine e.symm.trans (((relativePair c).exact_push (by decide : 1 < 2) _).mpr ⟨f a, ?_⟩)
  exact sub_eq_zero.mp (free _ (by rw [sub_add_sub_comm, hp, sub_self]))

end Western.PageCharts

end

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.Lattice.CuspC

/-!
Cut the lattice boundary along the torus between regions 0 and 7 and attach a solid torus times an
interval. In angle coordinates the gluing sends (x, y) to (x + 3y, y).
-/

namespace OAI.Geometry.ExoticSphere.Lattice.CuspB

open Set Filter Function Metric TopologicalSpace _root_.Topology _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.TorusGluing HorizontalFace Manifold.Surface.PolarCoordinates
  CircleProduct RotatingPants PunctureCenters
open scoped ContDiff
noncomputable section
open Manifold.Gluing.BoundaryPairing (SmoothGluing AmbientGluing)
open Sum (inl inr)

def nodePants : NodePants := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

def cableProfile : Profile :=
  ⟨radiusB, nodeRadius, le_rfl, by dsimp [radiusB, nodeRadius]; norm_num⟩

abbrev Pieces := (Space nodePants.pants) ⊕ ((Space cableProfile.pants) ⊕ SolidTorus.Space)

abbrev body :=
  (CircleProduct.body nodePants.pants).sum ((CircleProduct.body cableProfile.pants).sum
      SolidTorus.solid)

def includeOuter := planeInclusion nodePants.pants

def includeCable := cableProfile.embed true

def includeSolid := SolidTorus.inclusion

def inclusion : Pieces → CirclePlane := Sum.elim includeOuter (Sum.elim includeCable includeSolid)

def outerCharts : Parametrization (boundary 3) (Fin 3) := CircleProduct.parametrization 3

def cableCharts : Parametrization (boundary 3) (Fin 3) := CircleProduct.parametrization 3

abbrev Port := Fin 3 ⊕ ((Fin 3) ⊕ Unit)

abbrev parametrization := outerCharts.sum (cableCharts.sum Parametrization.single)

lemma outer_range (x : CirclePlane) :
    x ∈ range includeOuter ↔ x ∈ region B ∧ nodeRadius ≤ ‖x.2‖ := by
  have h := nodePants.mem_range_iff x; apply h.trans; rw [region_B]
  change (epsilon ≤ ‖x.2-1‖ ∧ ‖x.2‖ ≤ _ ∧ nodeRadius ≤ ‖x.2-0‖) ↔ _; rw [sub_zero]
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨⟨a, b, fun u _ => ?_⟩, c⟩
    apply le_trans _ (norm_sub_norm_le ..); change _ ≤ _ - ‖radiusB • (u : ℂ)‖; rw [Manifold.Surface.norm_ray, abs_of_pos (by norm_num [radiusB])]
    dsimp only [epsilon, radiusB, nodeRadius] at *; linarith
  exact fun ⟨⟨a, b, c⟩, w⟩ => ⟨a, b, w⟩

private theorem outside_fixed_disk (x : ℂ) (h : ‖x‖ ≤ nodeRadius) : epsilon ≤ ‖x-1‖ := by
  rw [norm_sub_rev]; apply le_trans _ (norm_sub_norm_le ..); rw [norm_one]; dsimp only [epsilon, nodeRadius] at *; linarith

lemma cable_range (x : CirclePlane) :
    x ∈ range includeCable ↔ x ∈ region B ∧ (epsilon ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ nodeRadius) := by
  apply (cableProfile.mem_range_embed true x).trans; rw [region_B]; constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨outside_fixed_disk _ b, le_trans (show _ ≤ nodeRadius from b) (by norm_num [nodeRadius]), c⟩, a, b⟩
  exact fun ⟨⟨a, b, c⟩, u, v⟩ => ⟨u, v, c⟩

lemma solid_range (x : CirclePlane) : x ∈ range includeSolid ↔ ‖x.2‖ ≤ epsilon :=
  SolidTorus.mem_range_iff x

lemma solid_mem (x) (h : x ∈ range includeSolid) : x ∈ region B := by
  rw [solid_range] at h; rw [region_B]; refine ⟨outside_fixed_disk _ (h.trans (by norm_num [epsilon, nodeRadius])), h.trans (by norm_num [epsilon]), fun u _ => ?_⟩
  rw [norm_sub_rev]; apply le_trans _ (norm_sub_norm_le ..); rw [centerB, Manifold.Surface.norm_ray, abs_of_pos (by norm_num [radiusB])]; dsimp only [epsilon, radiusB] at *; linarith

lemma inclusion_mem (x : Pieces) : CuspB.inclusion x ∈ region B := by
  rcases x with x|(x|x)
  · exact ((outer_range _).1 (mem_range_self x)).1
  · exact ((cable_range _).1 (mem_range_self x)).1
  exact solid_mem _ (mem_range_self x)

def projection (x : Pieces) : region B := ⟨CuspB.inclusion x, inclusion_mem x⟩

lemma isQuotientMap : IsQuotientMap projection := by
  have h : Continuous inclusion :=
    (planeInclusion_closedEmbedding _ nodePants.infinity_notMem).continuous.sumElim
      ((cableProfile.embed_closedEmbedding true).continuous.sumElim
        SolidTorus.inclusion_closedEmbedding.continuous)
  have l : Continuous projection := h.subtype_mk _; refine l.isClosedMap.isQuotientMap l ?_
  intro x; rcases le_or_gt nodeRadius ‖x.val.2‖ with t|t
  · obtain ⟨u, H⟩ := (outer_range _).2 ⟨x.2, t⟩; exact ⟨inl u, Subtype.ext H⟩
  rcases le_or_gt epsilon ‖x.val.2‖ with a|a
  · obtain ⟨u, H⟩ := (cable_range _).2 ⟨x.2, a, t.le⟩; exact ⟨inr (inl u), Subtype.ext H⟩
  obtain ⟨u, H⟩ := (solid_range _).2 a.le; exact ⟨inr (inr u), Subtype.ext H⟩

def nodeMatrix : TorusMatrix := ⟨0, 1, 1, -2, rfl⟩

def coneMatrix : TorusMatrix := ⟨0, 1, -1, 2, rfl⟩

def coverMatrix : TorusMatrix := ⟨0, 1, 1, -1, rfl⟩

def pRoute : ComponentMap (Fin 2) Port := ⟨![inr (inl 2), inr (inr ())], ![nodeMatrix, 1]⟩

def qRoute : ComponentMap (Fin 2) Port := ⟨![inl 2, inr (inl 1)], ![1, coneMatrix]⟩

def freeRoute : ComponentMap (Fin 3) Port :=
  ⟨![inr (inl 0), inl 0, inl 1], ![coverMatrix, TorusMatrix.swap, TorusMatrix.swap]⟩

def matching : Matching CuspB.Port (Fin 2) (Fin 3) := by
  refine ⟨pRoute, qRoute, freeRoute, ?_⟩
  constructor
  · intro x y; exact (show ∀ x y : (Fin 2 ⊕ (Fin 2 ⊕ Fin 3)), Sum.elim pRoute.index (Sum.elim qRoute.index freeRoute.index) x =
                Sum.elim pRoute.index (Sum.elim qRoute.index freeRoute.index) y → x=y from by decide) x y
  unfold Surjective; decide

def gluing :=
  matching.gluing CuspB.parametrization (Parametrization.copies _) (Parametrization.copies _)

-- Collar frame equations.
abbrev outerCollar (w) (t) := collar nodePants.pants 2 w t

abbrev cableCollar (w) (t) := collar cableProfile.pants 2 w t

abbrev coneCollar (w t) := collar cableProfile.pants 1 w t

abbrev solidCollar (w : Manifold.TorusModel.Torus) (t : Half) := SolidTorus.solid.collar.map (w, t)

lemma collar_p_node (w t) :
    CuspB.body.collar.map (gluing.left (0, w), t) = inr (inl (cableCollar (nodeMatrix.act w) t)) :=
  congrArg (fun z => CuspB.body.collar.map (z, t)) (Matching.realizes_gluing matching _ _
      _ |>.src.map_chart 0 w)

lemma collar_q_node (w : Manifold.TorusModel.Torus) (t : Half) :
    CuspB.body.collar.map (gluing.right (0, w), t) = inl (outerCollar w t) := by
  have h :=
    Matching.realizes_gluing matching CuspB.parametrization (Parametrization.copies _)
      (Parametrization.copies _) |>.dest.map_chart 0 w
  have A :=
    (show gluing.right (0, w) = (CuspB.parametrization).chart (inl 2) w from h.trans
        (congrArg (CuspB.parametrization.chart (inl 2)) (TorusMatrix.one_act _)))
  erw [A]; rfl

lemma collar_p_cone (w t) :
    CuspB.body.collar.map (gluing.left (1, w), t) = inr (inr (solidCollar w t)) := by
  have h :=
    Matching.realizes_gluing matching CuspB.parametrization (Parametrization.copies _)
      (Parametrization.copies _) |>.src.map_chart 1 w
  exact congrArg (fun z => CuspB.body.collar.map (z, t))
    (h.trans (congrArg (CuspB.parametrization.chart (inr (inr ()))) (TorusMatrix.one_act _)))

lemma collar_q_cone (w t) :
    CuspB.body.collar.map (gluing.right (1, w), t) = inr (inl (coneCollar (coneMatrix.act w) t)) :=
  congrArg (fun z => CuspB.body.collar.map (z, t)) (Matching.realizes_gluing matching
      CuspB.parametrization _ _ |>.dest.map_chart 1 w)

-- Physical axis along the node. ext supports at B-phase height.
lemma nodeChart_apply (x : Manifold.TorusModel.Torus) (t : Band) :
    nodePants.nodeBicollar (x, t) = (x.1, scaledCollar thickness nodeRadius x.2 t) :=
  Prod.ext rfl (zero_add _)

lemma includeCable_node (x t) :
    includeCable (cableCollar (nodeMatrix.act x) t) = nodePants.nodeBicollar (x, Band.neg t) := by
  apply Eq.trans (Profile.embed_outer ..); rw [nodeChart_apply]
  have e : nodeMatrix.act x = (x.2,x.1*x.2⁻¹*x.2⁻¹) := by simp [nodeMatrix,TorusMatrix.act,zpow_neg,zpow_ofNat,pow_two,mul_assoc]
  rw [e]; refine Prod.ext ?_ rfl; change Profile.baseAngle true (orientedEquiv true x.2) _ = _; simp [Profile.baseAngle, Squaring.circleSquare, mul_comm, mul_assoc, mul_left_comm]

lemma includeOuter_node (x t) :
    includeOuter (outerCollar x t) = nodePants.nodeBicollar (x, Band.pos t) :=
  nodePants.node_collar ..

lemma includeCable_cone (x t) :
    includeCable (coneCollar (coneMatrix.act x) t) = SolidTorus.bicollar (x, Band.pos t) := by
  apply Eq.trans (Profile.embed_inner ..)
  have e : coneMatrix.act x = (x.2,x.1⁻¹*x.2*x.2) := by simp [coneMatrix,TorusMatrix.act,zpow_ofNat,pow_two, mul_assoc]
  rw [e]; refine Prod.ext ?_ rfl; change Profile.baseAngle true (orientedEquiv true x.2) _ = x.1 ; simp [Profile.baseAngle, Squaring.circleSquare, mul_comm, mul_assoc, mul_left_comm]

lemma includeSolid_collar (x t) :
    includeSolid (solidCollar x t) = SolidTorus.bicollar (x, Band.neg t) :=
  SolidTorus.inclusion_collar ..

end

end OAI.Geometry.ExoticSphere.Lattice.CuspB

namespace OAI.Geometry.ExoticSphere.Lattice.CuspB

open Function Set Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct RotatingPants RotatingPants.Profile
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing AmbientGluing)

variable {x : Space nodePants.pants} {y : Space cableProfile.pants} {z : SolidTorus.Space}

private lemma norm_outer : nodeRadius ≤ ‖(includeOuter x).2‖ :=
  ((outer_range _).1 (mem_range_self x)).2

private lemma norm_cable : epsilon ≤ ‖(includeCable y).2‖ ∧ ‖(includeCable y).2‖ ≤ nodeRadius :=
  ((cable_range _).1 (mem_range_self y)).2

private lemma norm_solid : ‖(includeSolid z).2‖ ≤ epsilon := (solid_range _).1 (mem_range_self z)

abbrev identification := (gluing.collars CuspB.body).embeddings

private lemma identified_node (e : includeOuter x = includeCable y) :
    (identification).Paired (inr (inl y)) (inl x) := by
  have p : ‖(includeCable y).2- nodePants.nodeCenter‖ = nodeRadius := by
    rw [show nodePants.nodeCenter = 0 from rfl, sub_zero]
    exact le_antisymm norm_cable.2 (e ▸ (norm_outer (x := x)))
  obtain ⟨w, h⟩ := (nodePants.node_boundary_iff (includeCable y)).2 p
  have H := (show Injective includeCable from (cableProfile.embed_closedEmbedding true).injective)
  have K :=
    (show Injective includeOuter from (planeInclusion_closedEmbedding _
          nodePants.infinity_notMem).injective)
  exact ⟨(0, w), (collar_p_node w 0).trans (congrArg (inr ∘ inl) (H ((includeCable_node w 0).trans (by rw [Band.neg_zero]; exact h)))),
    (collar_q_node w 0).trans (congrArg inl (K ((includeOuter_node w 0).trans (h.trans e.symm))))⟩

private lemma identified_cone (e : includeCable y = includeSolid z) :
    (identification).Paired (inr (inr z)) (inr (inl y)) := by
  have p : ‖(includeSolid z).2‖ = epsilon := le_antisymm norm_solid (e ▸ (norm_cable (y := y)).1)
  obtain ⟨w, h⟩ := (SolidTorus.mem_boundary_iff _).2 p
  have H := (show Injective includeSolid from SolidTorus.inclusion_closedEmbedding.injective)
  have K := (show Injective includeCable from (cableProfile.embed_closedEmbedding true).injective)
  exact ⟨(1, w), (collar_p_cone w 0).trans (congrArg (inr ∘ inr) (H ((includeSolid_collar w 0).trans (by rw [Band.neg_zero]; exact h)))),
    (collar_q_cone w 0).trans (congrArg (inr ∘ inl) (K ((includeCable_cone w 0).trans (h.trans e.symm))))⟩

private lemma outer_ne_solid : includeOuter x ≠ includeSolid z := fun h =>
  (not_le_of_gt (by norm_num [epsilon, nodeRadius] : epsilon < nodeRadius))
    ((h ▸ (norm_outer (x := x)) : nodeRadius ≤ ‖(includeSolid z).2‖).trans norm_solid)

lemma equivalent_of_eq (x y) (k : projection x = projection y) :
    (identification).Identified x y := by
  have h : CuspB.inclusion x = CuspB.inclusion y := congrArg Subtype.val k
  apply (DisjointEmbeddings.identified_iff ..).2
  rcases x with x|(x|x) <;> rcases y with y|(y|y)
  · exact Or.inl (congrArg inl ((planeInclusion_closedEmbedding _
            nodePants.infinity_notMem).injective h))
  · exact Or.inr (Or.inr (identified_node h))
  · exact (outer_ne_solid h).elim
  · exact Or.inr (Or.inl (identified_node h.symm))
  · exact Or.inl (congrArg (inr ∘ inl) ((cableProfile.embed_closedEmbedding true).injective h))
  · exact Or.inr (Or.inr (identified_cone h))
  · exact (outer_ne_solid h.symm).elim
  · exact Or.inr (Or.inl (identified_cone h.symm))
  exact Or.inl (congrArg (inr ∘ inr) (SolidTorus.inclusion_closedEmbedding.injective h))

lemma free_collar_val (t : Half) (x : Manifold.TorusModel.Torus) (i : Fin 3) :
    (portsB.body.collar.map ((i, x), t)).val = CuspB.inclusion (CuspB.body.collar.map
        (CuspB.parametrization.chart (matching.freeRoute.index i)
          ((matching.freeRoute.matrix i).act x), t)) := by
  have M : TorusMatrix.swap.act x = (x.2,x.1) := by simp [TorusMatrix.act,TorusMatrix.swap]
  have Q : coverMatrix.act x = (x.2,x.1*x.2⁻¹) := by simp [TorusMatrix.act,coverMatrix]
  let u := Band.pos t
  symm; fin_cases i
  · change cableProfile.embed true (collar _ 0 (coverMatrix.act x) t) = portsB.collarChart
      ((0, x), u)
    rw [Q, Profile.embed_puncture, collarB_double]; change (circleSquare x.2, finiteCoord (centerB _) (x.1*x.2⁻¹*x.2) u) = _
    rw [mul_assoc, inv_mul_cancel, mul_one]; rfl
  · change planeInclusion nodePants.pants (collar _ 0 (TorusMatrix.swap.act x) t) =
      portsB.collarChart ((1, x), u)
    rw [M, nodePants.fixed_collar, collarB_one]; rfl
  · change planeInclusion nodePants.pants (collar _ 1 (TorusMatrix.swap.act x) t) =
      portsB.collarChart ((2, x), u)
    rw [M, nodePants.infinity_collar, collarB_infinity]

lemma free_collar (t : Half) (x : Fin 3 × Manifold.TorusModel.Torus) :
    portsB.body.collar.map (x, t) = projection (CuspB.body.collar.map (gluing.free x, t)) := by
  apply Subtype.ext; obtain ⟨i, x⟩ := x
  have k :=
    ((show Matching.Realizes matching CuspB.parametrization (Parametrization.copies _)
          (Parametrization.copies _) gluing from Matching.realizes_gluing ..).free.map_chart i x)
  exact (free_collar_val t x i).trans (congrArg (fun w => CuspB.inclusion
        (CuspB.body.collar.map (w, t))) k.symm)

def seamChart : (Fin 2 × Manifold.TorusModel.Torus) × Band → CirclePlane :=
  fun x => ![nodePants.nodeBicollar, SolidTorus.bicollar] x.1.1 (x.1.2, x.2)

lemma seamChart_neg (x : Manifold.TorusModel.Torus) (t : Half) (i : Fin 2) :
    seamChart ((i, x), Band.neg t) =
    CuspB.inclusion (CuspB.body.collar.map (gluing.left (i, x), t)) := by
  fin_cases i
  · exact (includeCable_node x t).symm.trans (congrArg CuspB.inclusion (collar_p_node x t).symm)
  exact (includeSolid_collar x t).symm.trans (congrArg CuspB.inclusion (collar_p_cone x t).symm)

lemma seamChart_pos (x : Manifold.TorusModel.Torus) (t : Half) (i : Fin 2) :
    seamChart ((i, x), Band.pos t) =
    CuspB.inclusion (CuspB.body.collar.map (gluing.right (i, x), t)) := by
  fin_cases i
  · exact (includeOuter_node x t).symm.trans (congrArg CuspB.inclusion (collar_q_node x t).symm)
  exact (includeCable_cone x t).symm.trans (congrArg CuspB.inclusion (collar_q_cone x t).symm)

lemma seamChart_local :
    ((tori (Fin 2)).atlas.prod bandAtlas).LocalDiffeo HorizontalFace.circlePlaneAtlas
      seamChart := by
  apply DiscreteProduct.prod_local_of_fibers; intro i; fin_cases i
  · exact nodePants.nodeBicollar_local
  exact SolidTorus.bicollar_local

lemma chartsCompatible :
    AmbientGluing gluing CuspB.body portsB.body projection HorizontalFace.circlePlaneAtlas
      Subtype.val seamChart := by
  refine ⟨Subtype.val_injective, SmoothStructure.localDiffeoAt_inclusion
      portsB.pullbackCollar.region.inside, ?_, seamChart_local,
      fun w t => seamChart_neg w.2 t w.1, fun w t => seamChart_pos w.2 t w.1, fun w t => free_collar t w, isQuotientMap, equivalent_of_eq⟩
  exact SmoothStructure.localDiffeo_of_sum (CircleProduct.body nodePants.pants).inner.domain.atlas
    ((CircleProduct.body cableProfile.pants).inner.domain.atlas.sum
      SolidTorus.solid.inner.domain.atlas)
    HorizontalFace.circlePlaneAtlas (CircleProduct.planeInclusion_local _ nodePants.infinity_notMem) (SmoothStructure.localDiffeo_of_sum _ _ _ (Profile.embed_local true cableProfile) SolidTorus.inclusion_local)

def quotient : SmoothGluing CuspB.body gluing portsB.body projection :=
  chartsCompatible.smoothGluing

end

end OAI.Geometry.ExoticSphere.Lattice.CuspB

namespace OAI.Geometry.ExoticSphere.Lattice.CuspA

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct RotatingPants
noncomputable section

def profile : Profile := ⟨4, 16, by norm_num, by norm_num⟩

lemma region_eq : region A = profile.region false := region_A

abbrev pants := profile.pants

def boundaryMap : ComponentMap (Fin 3) (Fin 3) :=
  ⟨id, ![⟨-1, 1, 1, 0, rfl⟩, ⟨-1, 0, 2, 1, rfl⟩, ⟨1, 0, 2, -1, rfl⟩]⟩

lemma map_collar (i : Fin 3) (x : Manifold.TorusModel.Torus) (v : Half) :
    profile.embed false (collar CuspA.pants i x v) = (portsA.body.collar.map
        ((i, (CuspA.boundaryMap.matrix i).act x), v)).val := by
  let u := Band.pos v
  change _ = portsA.collarChart ((i, _), u)
  fin_cases i
  · change _ = portsA.collarChart ((0, (CuspA.boundaryMap.matrix 0).act x), u); rw [collarA_double]
    apply Eq.trans (profile.embed_puncture false x v)
    rw [show (CuspA.boundaryMap.matrix 0).act x = (x.2*x.1⁻¹, x.1) from by change (x.1 ^(-1 : ℤ)* x.2^(1 : ℤ), _) = _; simp [CuspA.boundaryMap, mul_comm]]; rfl
  · change _ = portsA.collarChart ((1, (CuspA.boundaryMap.matrix 1).act x), u); rw [collarA_zero]
    apply Eq.trans (profile.embed_inner false x v)
    have k : (CuspA.boundaryMap.matrix 1).act x = (x.1⁻¹,x.1^(2:ℤ)*x.2) := by simp [CuspA.boundaryMap,TorusMatrix.act]
    have e : RotatingPants.Profile.baseAngle false (orientedEquiv false x.1) x.2 = x.1^(2:ℤ)*x.2 := by simp [Profile.baseAngle,circleSquare,mul_comm,zpow_ofNat,pow_two,mul_assoc,mul_left_comm]
    rw [k, e]; exact Prod.ext rfl (zero_add _).symm
  · change _ = portsA.collarChart ((2, (CuspA.boundaryMap.matrix 2).act x), u); rw [collarA_infinity]
    apply Eq.trans (profile.embed_outer false x v)
    have k : (CuspA.boundaryMap.matrix 2).act x = (x.1,x.1^(2:ℤ)*x.2⁻¹) := by simp [CuspA.boundaryMap,TorusMatrix.act]
    have e : RotatingPants.Profile.baseAngle false (orientedEquiv false x.1) x.2⁻¹ = x.1^(2:ℤ)*x.2⁻¹ := by simp [Profile.baseAngle,circleSquare,mul_comm,zpow_ofNat,pow_two,mul_assoc]
    rw [k, e]; refine Prod.ext rfl ?_
    change _ = (scaledCollar thickness (1/16) x.1 (Band.pos v))⁻¹; rw [inv_scaledCollar, show ((1 : ℝ)/16)⁻¹ = 16 by norm_num]; rfl

def inverseBoundaryMap : ComponentMap (Fin 3) (Fin 3) :=
  ⟨id, fun i => (CuspA.boundaryMap.matrix i)⁻¹⟩

def matching : Matching (Fin 3) Empty (Fin 3) := by
  refine ⟨ComponentMap.reindex Empty.elim, ComponentMap.reindex Empty.elim, inverseBoundaryMap, ?_⟩
  constructor
  · rintro (x|(x|x)) (y|(y|y)) h <;> first | exact x.elim | exact y.elim | exact congrArg (Sum.inr ∘ Sum.inr) (show x=y from h)
  intro x; exact ⟨Sum.inr (Sum.inr x), rfl⟩

def gluing :=
  matching.gluing (CircleProduct.parametrization 3) Parametrization.empty
    (Parametrization.copies (Fin 3))

lemma free_apply (i : Fin 3) (w : Manifold.TorusModel.Torus) :
    gluing.free (i, w) = (CircleProduct.parametrization 3).chart i
      (((CuspA.boundaryMap.matrix i)⁻¹).act w) :=
  (matching.realizes_gluing _ _ _).free.map_chart i w

def projection (x : Space CuspA.pants) : region A :=
  ⟨profile.embed false x, region_eq.symm ▸ (profile.embed_mem ..)⟩

lemma continuous_projection : Continuous projection :=
  (profile.embed_closedEmbedding false).continuous.subtype_mk _

lemma mem_range (x : region A) : x ∈ range projection := by
  obtain ⟨u, i⟩ := (profile.mem_range_embed false x.val).2 (region_eq ▸ x.2); exact ⟨_, Subtype.ext i⟩

lemma projection_injective : Injective projection :=
  fun _ _ e => (profile.embed_closedEmbedding false).injective (congrArg Subtype.val e)

lemma free_collar (i : Fin 3) (x : Manifold.TorusModel.Torus) (v : Half) :
    portsA.body.collar.map ((i, x), v) = projection ((gluing.freeCollar (body CuspA.pants)).map
        ((i, x), v)) := by
  change _ = projection ((body CuspA.pants).collar.map (gluing.free (i, x), v))
  erw [free_apply i x]; apply Subtype.ext; exact (congrArg (fun z => (portsA.body.collar.map ((i, z), v)).val) ((CuspA.boundaryMap.matrix i).act_inv x).symm).trans (map_collar i _ _).symm

def quotient : gluing.SmoothGluing (body CuspA.pants) portsA.body projection := by
  let j (x : (OpenManifold.empty 2).X × Band) : CirclePlane := x.1.elim
  refine BoundaryPairing.AmbientGluing.smoothGluing (show BoundaryPairing.AmbientGluing gluing
      (body CuspA.pants) portsA.body projection HorizontalFace.circlePlaneAtlas Subtype.val
      j from ?_)
  refine ⟨Subtype.val_injective, SmoothStructure.localDiffeoAt_inclusion
      portsA.pullbackCollar.region.inside, profile.embed_local false, fun x => x.1.elim,
    fun x => x.elim, fun x => x.elim, fun x => ?_, ?_, ?_ ⟩
  · intro v; exact free_collar (x.1) (x.2) v
  · exact continuous_projection.isClosedMap.isQuotientMap continuous_projection mem_range
  intro x y e; exact projection_injective e ▸ .refl x

end

end OAI.Geometry.ExoticSphere.Lattice.CuspA

/-! ## Exposing the H∪V slit and its Y presentation before corner surgery -/

namespace OAI.Geometry.ExoticSphere.Lattice.BoundaryAssembly

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing)
noncomputable section
variable {Y : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y}

abbrev cuspPieces := (body CuspA.pants).sum (CuspB.body.sum CuspC.body)

abbrev pieces := verticalPieces.sum cuspPieces

abbrev PieceSpace := VerticalSum ⊕ ((Space CuspA.pants) ⊕ (CuspB.Pieces ⊕ CuspC.Pieces))

def facePieces := verticalPieces.sum cuspBodies

def assembleCusps : PieceSpace → VerticalSum ⊕ Cusps :=
  Sum.map id (Sum.map CuspA.projection (Sum.map CuspB.projection CuspC.projection))

def cuspGluing :=
  (BoundaryPairing.none ((boundary 4).sum ((boundary 3).sum (boundary 3)))).sum
    (CuspA.gluing.sum (CuspB.gluing.sum CuspC.gluing))

def cuspQuotient : SmoothGluing pieces cuspGluing facePieces assembleCusps :=
  (BoundaryPairing.identityGluing verticalPieces).sum
  (CuspA.quotient.sum (CuspB.quotient.sum CuspC.quotient))

abbrev PiecePort := Port ⊕ (Fin 3 ⊕ (CuspB.Port ⊕ CuspC.Port))

abbrev CuspSeam := Empty ⊕ (Empty ⊕ (Fin 2 ⊕ Unit))

abbrev FacePort := Port ⊕ HorizontalPort

abbrev cuspCharts :=
  (CircleProduct.parametrization 3).sum (CuspB.parametrization.sum CuspC.parametrization)

def pieceCharts := verticalCharts.sum BoundaryAssembly.cuspCharts

def seamCharts :=
  Parametrization.empty.sum (Parametrization.empty.sum ((Parametrization.copies (Fin 2)).sum
        Parametrization.single))

def faceCharts := verticalCharts.sum FaceDecomposition.cuspCharts

def cuspMatching : Matching PiecePort CuspSeam FacePort :=
  (Matching.empty Port).sum (CuspA.matching.sum (CuspB.matching.sum CuspC.matching))

lemma realizes_cuspGluing : cuspMatching.Realizes pieceCharts seamCharts faceCharts cuspGluing :=
  (Matching.realizes_empty verticalCharts).sum
  ((CuspA.matching.realizes_gluing (CircleProduct.parametrization 3) Parametrization.empty
        (Parametrization.copies (Fin 3))).sum
    ((CuspB.matching.realizes_gluing CuspB.parametrization _ _).sum (CuspC.matching.realizes_gluing CuspC.parametrization Parametrization.single (Parametrization.copies (Fin 4)))))

-- Match V & H according to raw coordinates. orientation sign determined in each H chart above.
def faceMatching : Matching FacePort HorizontalPort Empty := by
  refine ⟨ComponentMap.reindex (inl ∘ portMap.index), ComponentMap.reindex inr,
      ComponentMap.reindex Empty.elim, ?_⟩
  constructor
  · rintro (x|(x|x)) (y|(y|y)) e
    · exact congrArg inl (portMap_bijective.1 (Sum.inl_injective e))
    · cases e
    · exact y.elim
    · cases e
    · exact congrArg (inr ∘ inl) (Sum.inr_injective e)
    · exact y.elim
    all_goals exact x.elim
  rintro (x|x)
  · obtain ⟨y, rfl⟩ := portMap_bijective.2 x; exact ⟨inl y, rfl⟩
  exact ⟨inr (inl x), rfl⟩

def faceGluing := faceMatching.gluing faceCharts FaceDecomposition.cuspCharts Parametrization.empty

lemma realizes_faceGluing :
    faceMatching.Realizes faceCharts FaceDecomposition.cuspCharts Parametrization.empty
      faceGluing :=
  Matching.realizes_gluing ..

def faceEquiv :
    MarkedEquiv facePieces faceCharts (vertical.sum horizontal)
      (HorizontalFace.parametrization.sum HorizontalFace.parametrization) :=
  verticalEquiv.sum horizontalEquiv

set_option synthInstance.maxSize 1024 in
private lemma compatible_reunion :
    faceMatching.Compatible (Matching.double Port) faceEquiv.componentMap portMap
      (ComponentMap.id Empty) := by

  decide

lemma reunionEquiv :
    BoundaryPairing.Compatible faceGluing (BoundaryPairing.double ports) faceEquiv.boundaryEquiv
      portEquiv (Diffeomorph.refl ..) :=
  realizes_faceGluing.transport (Matching.realizes_double HorizontalFace.parametrization)
    faceEquiv.realizes realizes_portEquiv (Parametrization.Realizes.id _) compatible_reunion

def assembleFaces (S : CollarGluing vertical.collar horizontal.collar Y) :
    VerticalSum ⊕ Cusps → Y :=
  Sum.elim S.i S.j ∘ faceEquiv.homeomorph

def faceQuotient (X : S.Smooth Z) :
    SmoothGluing facePieces faceGluing (CollaredManifold.ofBoundaryless Z) (assembleFaces S) :=
  reunionEquiv.transfer faceEquiv.preservesCollar (BoundaryPairing.doubleGluing vertical horizontal
      Z X) (CollaredManifold.PreservesCollar.refl _)

-- Final chart before q surgery.

def projection (S : CollarGluing vertical.collar horizontal.collar Y) : PieceSpace → Y :=
  assembleFaces S ∘ assembleCusps

def matching : Matching PiecePort (CuspSeam ⊕ HorizontalPort) Empty :=
  cuspMatching.extend faceMatching

def gluing := cuspGluing.thenPair faceGluing

def allSeamCharts := seamCharts.sum FaceDecomposition.cuspCharts

def quotient (X : S.Smooth Z) :
    SmoothGluing pieces gluing (CollaredManifold.ofBoundaryless Z) (projection S) :=
  cuspQuotient.comp (faceQuotient X)

lemma realizes_gluing : matching.Realizes pieceCharts allSeamCharts Parametrization.empty gluing :=
  realizes_cuspGluing.extend realizes_faceGluing

end

end OAI.Geometry.ExoticSphere.Lattice.BoundaryAssembly

namespace OAI.Geometry.ExoticSphere.Lattice.Surgery

open Set Metric Function TopologicalSpace _root_.Topology Filter _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open Manifold.Gluing.BoundaryPairing (SmoothGluing)
open Sum (inl inr)
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition BoundaryAssembly RotatingPants
noncomputable section
abbrev Seam := BoundaryAssembly.CuspSeam ⊕ HorizontalPort

abbrev internalB (t : Fin 2) : Seam := inl (inr (inr (inl t)))

abbrev internalC : Seam := inl (inr (inr (inr ())))

abbrev externalA (i : Fin 3) : Seam := inr (inl i)

abbrev externalB (i : Fin 3) : Seam := inr (inr (inl i))

abbrev externalC (i : Fin 4) : Seam := inr (inr (inr i))

abbrev cutSeam := externalC 0

def restrictSeams (P : ComponentMap Seam BoundaryAssembly.PiecePort) :
    ComponentMap (Fin 12) BoundaryAssembly.PiecePort :=
  (ComponentMap.reindex ![externalA 0, externalA 1, externalA 2, externalB 0, externalB 1,
        externalB 2, externalC 1, externalC 2, externalC 3, internalB 0, internalC,
        internalB 1]).trans P

def restrictCut (P : ComponentMap Seam BoundaryAssembly.PiecePort) :
    ComponentMap Unit BoundaryAssembly.PiecePort :=
  (ComponentMap.reindex (fun _ : Unit => cutSeam)).trans P

abbrev CutPort := Unit ⊕ Unit

abbrev pRoute := restrictSeams matching.p

abbrev qRoute := restrictSeams matching.q

abbrev freeRoute := (restrictCut matching.p).elim (restrictCut matching.q)

set_option synthInstance.maxSize 768 in
set_option maxRecDepth 8192 in
def cutMatching : Matching BoundaryAssembly.PiecePort (Fin 12) CutPort := by
  refine ⟨pRoute, qRoute, freeRoute, ?_⟩
  constructor
  · intro i j; exact (show ∀ i j, Sum.elim pRoute.index (Sum.elim qRoute.index freeRoute.index) i = Sum.elim pRoute.index (Sum.elim qRoute.index freeRoute.index) j → i = j from by decide) i j
  unfold Surjective; decide

lemma free_left :
    cutMatching.freeRoute.index (inl ()) = inl (doublePort portPlus) ∧ cutMatching.freeRoute.matrix
      (inl ()) = 1 := by
  decide

lemma free_right :
    cutMatching.freeRoute.index (inr ()) = inr (inr (inr (inr 0))) ∧ cutMatching.freeRoute.matrix
      (inr ()) = CuspC.freeMatrix := by
  decide

abbrev cutBoundary := smoothTorus.sum smoothTorus

abbrev cutCharts := Parametrization.single.sum Parametrization.single

abbrev remainingCharts := Parametrization.copies (Fin 12)

def cutGluing := cutMatching.gluing pieceCharts remainingCharts cutCharts

def reunion := BoundaryPairing.double smoothTorus

abbrev reassembledGluing := cutGluing.thenPair reunion

def seamMap :=
  ComponentMap.reindex (Sum.elim ![externalA 0, externalA 1, externalA 2, externalB 0, externalB 1,
        externalB 2, externalC 1, externalC 2, externalC 3, internalB 0, internalC, internalB 1]
      (fun _ : Unit => cutSeam))

lemma seamMap_bijective : Bijective seamMap.index := by
  constructor
  · intro i j; exact (show ∀ i j, seamMap.index i = seamMap.index j → i = j from by decide) i j
  unfold Surjective; decide

set_option synthInstance.maxSize 768 in
set_option maxRecDepth 8192 in
lemma compatible_reassembly :
    (cutMatching.extend (Matching.double Unit)).Compatible matching
      (ComponentMap.id BoundaryAssembly.PiecePort) seamMap (ComponentMap.id Empty) := by
  decide

open Manifold.Gluing.BoundaryPairing (reflDiffeo)

private lemma reassemblyEquiv :
    reassembledGluing.Compatible gluing (reflDiffeo _)
      ((remainingCharts.sum Parametrization.single).diffeomorph allSeamCharts seamMap
        seamMap_bijective) (reflDiffeo _) :=
  ((Matching.realizes_gluing cutMatching pieceCharts remainingCharts cutCharts).extend
      (Matching.realizes_double Parametrization.single)).transport_of_bijective
    BoundaryAssembly.realizes_gluing (Parametrization.Realizes.id _) (Parametrization.Realizes.id _)
    seamMap_bijective compatible_reassembly

-- Realization. first glue all but this pair.
abbrev CutSpace := (cutGluing.collars pieces).embeddings.Glued

def cutBody : CollaredManifold CutSpace cutBoundary := cutGluing.quotientManifold _

abbrev cutProjection := (cutGluing.collars pieces).embeddings.projection

def cutQuotient : SmoothGluing pieces cutGluing cutBody cutProjection := cutGluing.quotientGluing _

variable {Y : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y} (D : S.Smooth Z)

def reassembledQuotient :
    reassembledGluing.SmoothGluing pieces (CollaredManifold.ofBoundaryless Z) (projection S) :=
  reassemblyEquiv.transfer (CollaredManifold.PreservesCollar.refl _) (quotient D)
    (CollaredManifold.PreservesCollar.refl _)

def closeCut := cutQuotient.factorMap (reassembledQuotient D)

def reunionQuotient :
    reunion.SmoothGluing cutBody (CollaredManifold.ofBoundaryless Z) (closeCut D) :=
  cutQuotient.factorGluing (reassembledQuotient D)

lemma closeCut_project (x : PieceSpace) : closeCut D (cutProjection x) = projection S x :=
  cutQuotient.factorMap_apply ..

abbrev torusCylinder := Cylinder.manifold smoothTorus

instance : CompactSpace smoothTorus.X := inferInstanceAs (CompactSpace Manifold.TorusModel.Torus)

instance : T2Space smoothTorus.X := inferInstanceAs (T2Space Manifold.TorusModel.Torus)

def insertCylinder : CutSpace ⊕ Cylinder.Space smoothTorus → Y :=
  BoundaryPairing.extendedMap reunion cutBody (closeCut D)

instance : CompactSpace CutSpace := cutQuotient.model.compact

set_option synthInstance.maxSize 2048 in
instance : T2Space CutSpace := cutQuotient.model.hausdorff

def cutDecomposition : CollarGluing cutBody.collar torusCylinder.collar Y :=
  BoundaryPairing.collarGluing (BoundaryPairing.cylinderGluing cutBody (reunionQuotient D))

lemma cutAtlas : (cutDecomposition D).Smooth Z := BoundaryPairing.collarGluing_smooth _

end

end OAI.Geometry.ExoticSphere.Lattice.Surgery

/-!
## Corner filling and marking

Both ends of the filling use the same matrix.
-/

namespace OAI.Geometry.ExoticSphere.Lattice.Surgery

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition BoundaryAssembly SolidTorus
noncomputable section

abbrev EndSpace := SolidTorus.Space ⊕ SolidTorus.Space

abbrev solidEnds := solid.sum solid

abbrev Handle := SolidTorus.Space × ClosedBand

-- q torus is marked in physical angles.
abbrev fillingShear : TorusMatrix := TorusMatrix.shear 3

abbrev endShear := SmoothStructure.sumCongr _ _ fillingShear.diffeomorph fillingShear.diffeomorph

def markedEnds : CollaredManifold EndSpace cutBoundary :=
  solidEnds.transfer endShear (Homeomorph.refl _)

lemma end_compatible : solidEnds.PreservesCollar markedEnds endShear (Homeomorph.refl _) :=
  CollaredManifold.transfer_preservesCollar ..

lemma side_compatible : torusCylinder.PreservesCollar torusCylinder endShear.symm
    (fillingShear.diffeomorph.symm.toHomeomorph.prodCongr (Homeomorph.refl ↑ClosedBand)) := by

  exact CollaredCylinder.preservesCollar (R := smoothTorus) (S := smoothTorus)
    fillingShear.diffeomorph.symm

def handleCorner : Corner Handle torusCylinder markedEnds :=
  (CollaredCylinder.corner solid).changeFaces side_compatible end_compatible.symm
-- Relation of lateral to angular.
lemma side_collar (x : Manifold.TorusModel.Torus) (v : ClosedBand) (t : Half) :
    handleCorner.red.map (((fillingShear.act x, v) : Cylinder.Space smoothTorus), t) =
      (solid.collar.map (x, t), v) := by
  exact Prod.ext (congrArg (fun y => solid.collar.map (y, t))
      (Diffeomorph.symm_apply_apply fillingShear.diffeomorph x)) rfl

lemma west_collar (x : SolidTorus.Space) (t : Half) :
    handleCorner.blue.map (inl x, t) = (x, ClosedBand.left t) := rfl

lemma east_collar (x : SolidTorus.Space) (t : Half) :
    handleCorner.blue.map (inr x, t) = (x, ClosedBand.right t) := rfl

variable {Y : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y} (D : S.Smooth Z)

instance : CompactSpace ports.X := inferInstanceAs (CompactSpace (Circle × coveringBoundary.X))

instance : CompactSpace cutBoundary.X :=
  inferInstanceAs (CompactSpace (Manifold.TorusModel.Torus ⊕ Manifold.TorusModel.Torus))

def roundedBody : CollaredManifold diskFamily.exterior (OpenManifold.mk Y Z) :=
  S.roundCorner Rounding.standard corner Z D

def cutCorner : Corner Exterior torusCylinder cutBody :=
  (cutDecomposition D).swap.splitCorner Rounding.standard (roundedBody D) (cutAtlas D).flip

lemma attaching_boundary (x : Cylinder.Space smoothTorus) :
    (cutCorner D).red.boundary x = (roundedBody D).collar.boundary (Surgery.insertCylinder D
        (inr x)) :=
  CollarGluing.faceCollar_boundary ..

lemma free_boundary (x : CutSpace) :
    (cutCorner D).blue.boundary x = (roundedBody D).collar.boundary
      (Surgery.insertCylinder D (inl x)) :=
  CollarGluing.faceCollar_boundary ..

abbrev HandleAttachment (M X : Type) [TopologicalSpace M] [TopologicalSpace X] :=
  CornerGluing (cutCorner D).toCornerCollars handleCorner.toCornerCollars M X

namespace HandleAttachment
variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {D}

variable (F : HandleAttachment D M X)

def boundaryAtlas : SmoothStructure X 3 := F.boundaryManifold.atlas

def body : CollaredManifold M (OpenManifold.mk X F.boundaryAtlas) := F.gluedManifold

def boundaryDecomposition : CollarGluing cutBody.collar markedEnds.collar X :=
  ⟨F.p, F.q, F.boundaryPushout⟩

lemma compatibleAtlas : F.boundaryDecomposition.Smooth F.boundaryAtlas :=
  (F.boundaryDecomposition).smooth_gluedAtlas

lemma collar_cut (x : CutSpace) (t : Half) :
    F.body.collar.map (F.p x, t) = F.i ((cutCorner D).blue.map (x, t)) :=
  F.collarMap_left ..

lemma collar_ends (x : EndSpace) (t : Half) :
    F.body.collar.map (F.q x, t) = F.j (handleCorner.blue.map (x, t)) :=
  F.collarMap_right ..

end HandleAttachment
end

end OAI.Geometry.ExoticSphere.Lattice.Surgery

namespace OAI.Geometry.ExoticSphere

set_option synthInstance.maxSize 4096
namespace Lattice.Surgery.FilledBoundary
open Set Metric Function Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace CircleProduct FaceDecomposition BoundaryAssembly RotatingPants SolidTorus
noncomputable section
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)

variable {Y : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y}
 {D : S.Smooth Z} {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
   (F : HandleAttachment D M X)

def shearMap : ComponentMap CutPort CutPort := ⟨id, fun _ => fillingShear⟩

lemma realizes_shear : cutCharts.Realizes cutCharts shearMap endShear := by
  constructor; rintro (x|x) v <;> rfl

def endEquiv : MarkedEquiv solidEnds cutCharts markedEnds cutCharts :=
  ⟨Homeomorph.refl _, endShear, shearMap, end_compatible, realizes_shear⟩

def fillingMatching : Matching (CutPort ⊕ CutPort) CutPort Empty where
  p := shearMap.trans (ComponentMap.reindex inl)
  q := ComponentMap.reindex inr
  freeRoute := ComponentMap.reindex Empty.elim
  bijective := by
    constructor
    · intro x y; exact (show ∀ x y, Sum.elim (inl (β := CutPort)) (Sum.elim (inr (α := CutPort)) Empty.elim) x =
                  Sum.elim inl (Sum.elim inr Empty.elim) y → x=y from by decide) x y
    unfold Surjective; decide

def fillingGluing :=
  fillingMatching.gluing (cutCharts.sum cutCharts) cutCharts Parametrization.empty

private def cutEndEquiv := (MarkedEquiv.id cutBody cutCharts).sum endEquiv

private theorem compatible_filling :
    fillingMatching.Compatible (Matching.double CutPort) cutEndEquiv.componentMap shearMap
      (ComponentMap.id Empty) := by
  decide

lemma fillingEquiv :
    BoundaryPairing.Compatible fillingGluing (BoundaryPairing.double cutBoundary)
      cutEndEquiv.boundaryEquiv endShear (reflDiffeo _) :=
  (fillingMatching.realizes_gluing ..).transport (Matching.realizes_double cutCharts)
    cutEndEquiv.realizes realizes_shear (Parametrization.Realizes.id _) compatible_filling

def assembleEnds := Sum.elim F.boundaryDecomposition.i F.boundaryDecomposition.j

def fillingQuotient :
    SmoothGluing (cutBody.sum solidEnds) fillingGluing
      (CollaredManifold.ofBoundaryless F.boundaryAtlas) (assembleEnds F) := by
  let f := ((Homeomorph.refl X) ∘ assembleEnds F) ∘ cutEndEquiv.homeomorph
  have k : f = assembleEnds F := funext (by rintro (x|x)<;> rfl)
  rw [← k]; exact fillingEquiv.transfer cutEndEquiv.preservesCollar (BoundaryPairing.doubleGluing _ _ _ F.compatibleAtlas) (CollaredManifold.PreservesCollar.refl _)

abbrev pieces := BoundaryAssembly.pieces.sum solidEnds

def matching := (cutMatching.sum (Matching.empty CutPort)).extend fillingMatching

abbrev gluing := (cutGluing.sum (BoundaryPairing.none cutBoundary)).thenPair fillingGluing

def pieceCharts := BoundaryAssembly.pieceCharts.sum cutCharts

def seamCharts := (remainingCharts.sum Parametrization.empty).sum cutCharts

lemma realizes_gluing :
    FilledBoundary.matching.Realizes FilledBoundary.pieceCharts FilledBoundary.seamCharts
      Parametrization.empty gluing :=
  (((Matching.realizes_gluing cutMatching ..).sum (Matching.realizes_empty cutCharts)).extend
      (fillingMatching.realizes_gluing (cutCharts.sum cutCharts) cutCharts Parametrization.empty))

def projection := assembleEnds F ∘ Sum.map cutProjection id

def quotient :
    SmoothGluing FilledBoundary.pieces FilledBoundary.gluing
      (CollaredManifold.ofBoundaryless F.boundaryAtlas) (FilledBoundary.projection F) :=
  (cutQuotient.sum (BoundaryPairing.identityGluing solidEnds)).comp (fillingQuotient F)

end
end Lattice.Surgery.FilledBoundary

end OAI.Geometry.ExoticSphere

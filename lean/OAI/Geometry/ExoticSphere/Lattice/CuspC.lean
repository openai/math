import OAI.Geometry.ExoticSphere.Lattice.RotatingPants

/-!
Over C the two inner punctures revolve about one. The node torus separates their rotating chart from
the fixed outer chart.
-/

namespace OAI.Geometry.ExoticSphere.Lattice.CuspC

open Set Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct
open scoped ContDiff
noncomputable section
abbrev nodePants : NodePants := ⟨-1,1,by norm_num,by norm_num,by
  rw [show -(1:ℂ)-1 = (((-2:ℝ)):ℂ) by norm_num]; rw [Complex.norm_real]; simp⟩

abbrev outerDisk := CollarWidth.round 2 (by norm_num)

def innerPants : Manifold.Surface.DiskFamily smoothStructure (Fin 3) where
  chart := ![punctureDisk.affineChart (radiusC : ℂ), punctureDisk.affineChart ((-radiusC : ℝ) : ℂ), outerDisk.infinityChart]
  pairwise_disjoint := by
    have A : ‖(↑(PunctureCenters.radiusC):ℂ)- (-radiusC:ℝ)‖ = 2*radiusC := by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; dsimp only [radiusC]; norm_num
    have h := punctureDisk.disjoint_affine punctureDisk (radiusC : ℂ) ((-radiusC : ℝ) : ℂ) (by rw [A]; dsimp only [punctureDisk, CollarWidth.round, epsilon, chartRadius, radiusC]; norm_num)
    have k := punctureDisk.disjoint_affine_infinity outerDisk (radiusC : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; dsimp only [punctureDisk, CollarWidth.round, epsilon, chartRadius, radiusC, outerDisk]; norm_num)
    have w := punctureDisk.disjoint_affine_infinity outerDisk ((-radiusC : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; dsimp only [punctureDisk, CollarWidth.round, epsilon, chartRadius, radiusC, outerDisk]; norm_num)
    intro i j e; fin_cases i <;> fin_cases j <;> first
    | exact h | exact k | exact w | exact h.symm | exact k.symm | exact w.symm | exact (e rfl).elim

lemma regular : Pants.HolomorphicCharts innerPants := by
  intro i; fin_cases i; exact punctureDisk.holomorphic_affineChart _; exact punctureDisk.holomorphic_affineChart _; exact outerDisk.holomorphic_infinityChart

lemma infinity_notMem : infty ∉ innerPants.complement :=
  fun h => h (mem_iUnion.2 ⟨(2 : Fin 3), outerDisk.infty_mem_openImage⟩)

def referenceRegion : Set CirclePlane := {x | epsilon ≤ ‖x.2-(radiusC:ℂ)‖ ∧ epsilon ≤ ‖x.2-(-radiusC:ℝ)‖ ∧ ‖x.2‖ ≤ nodeRadius}

lemma referenceRegion_iff (x : CirclePlane) :
    ofComplex x.2 ∈ innerPants.complement ↔ x ∈ referenceRegion := by
  have p : ofComplex x.2 ∈ outerDisk.infinityChart.openImage ↔ nodeRadius < ‖x.2‖ :=
    (outerDisk.mem_infinity_openImage _).trans (by rw [show outerDisk.scale⁻¹ = nodeRadius by dsimp only [outerDisk, CollarWidth.round, nodeRadius]; norm_num])
  constructor
  · intro h; have E i : ofComplex x.2 ∉ (innerPants.chart i).openImage := fun t => h (mem_iUnion.2 ⟨i, t⟩)
    exact ⟨le_of_not_gt (E 0 ∘ (punctureDisk.mem_affine_openImage ..).2),
        le_of_not_gt (E 1 ∘ (punctureDisk.mem_affine_openImage ..).2), le_of_not_gt (E 2 ∘ p.mpr)⟩
  rintro ⟨a, b, c⟩ h; obtain ⟨i, k⟩ := mem_iUnion.mp h; fin_cases i
  · exact a.not_gt ((punctureDisk.mem_affine_openImage ..).mp k)
  · exact b.not_gt ((punctureDisk.mem_affine_openImage ..).mp k)
  exact c.not_gt (p.mp k)

-- Physical rotation and translation.

def rotateAroundOne (x : CirclePlane) : CirclePlane := (x.1, 1 + rotate x.1 x.2)

private lemma smooth_mul {R : Type} [TopologicalSpace R] {n : ℕ} {P : SmoothStructure R n}
    {f g : R → ℂ}
    (a : P.SmoothMap planeStructure f) (b : P.SmoothMap planeStructure g) :
      ContMDiff P.I (modelWithCornersSelf ℝ ℂ) ∞ (fun x => f x*g x) := by
  have h : ContDiff ℝ ∞ (fun x : ℂ × ℂ => x.1*x.2) := by fun_prop
  exact (h.contMDiff.comp ((contMDiff_prod_module_iff (I := P.I) (fun x => (f x, g x))).2 ⟨a, b⟩))

def rotationEquiv : HorizontalFace.circlePlaneAtlas.Diffeo HorizontalFace.circlePlaneAtlas where
  toFun := rotateAroundOne
  invFun x := (x.1, rotate x.1⁻¹ (x.2-1))
  left_inv x := Prod.ext rfl (show rotate x.1⁻¹ (1+rotate x.1 x.2-1) = x.2 from by rw [add_sub_cancel_left, rotate_rotate, inv_mul_cancel, rotate_one])
  right_inv x := Prod.ext rfl (show 1+rotate x.1 (rotate x.1⁻¹ (x.2-1)) = x.2 from by rw [rotate_rotate, mul_inv_cancel, rotate_one, add_sub_cancel])
  contMDiff_toFun := by
    change ContMDiff (circleStructure.I.prod (modelWithCornersSelf ℝ ℂ))
      (circleStructure.I.prod (modelWithCornersSelf ℝ ℂ)) ∞ (fun x : Circle ×
        ℂ => (x.1, 1 + (x.1 : ℂ)*x.2))
    exact ContMDiff.prodMk contMDiff_fst (contMDiff_const.add
        (smooth_mul (P := HorizontalFace.circlePlaneAtlas)
          (ContMDiff.comp smooth_circle_inclusion contMDiff_fst) contMDiff_snd))
  contMDiff_invFun := by
    change ContMDiff (circleStructure.I.prod (modelWithCornersSelf ℝ ℂ))
      (circleStructure.I.prod (modelWithCornersSelf ℝ ℂ)) ∞ (fun x : Circle ×
        ℂ => (x.1, (↑(x.1⁻¹) : ℂ)*(x.2-1)))
    have h :
        ContMDiff circleStructure.I (modelWithCornersSelf ℝ ℂ) ∞ (fun x :
            Circle => (↑(x⁻¹) : ℂ)) := by
      exact ContMDiff.comp smooth_circle_inclusion Manifold.Surface.reflection.contMDiff
    exact ContMDiff.prodMk contMDiff_fst (smooth_mul (P := HorizontalFace.circlePlaneAtlas)
        (ContMDiff.comp (f := Prod.fst (α := Circle) (β := ℂ)) h contMDiff_fst)
        (show ContMDiff HorizontalFace.circlePlaneAtlas.I (modelWithCornersSelf ℝ ℂ) ∞
          (fun x : CirclePlane => x.2-1) from (show ContMDiff (circleStructure.I.prod
            (modelWithCornersSelf ℝ ℂ)) (modelWithCornersSelf ℝ ℂ) ∞
            (Prod.snd (α := Circle) (β := ℂ)) from contMDiff_snd).sub contMDiff_const))

def innerRegion : Set CirclePlane := {x | epsilon ≤ ‖x.2-centerQ x.1‖ ∧ epsilon ≤ ‖x.2-centerY x.1‖ ∧ ‖x.2-1‖ ≤ nodeRadius}

lemma center_pos (u : Circle) : 1 + rotate u (radiusC : ℂ) = centerQ u := by rw [rotate_real]; rfl

lemma center_neg (u : Circle) : 1 + rotate u ((-radiusC : ℝ) : ℂ) = centerY u := by
  rw [rotate_real, neg_smul, ← sub_eq_add_neg]; rfl

lemma rotate_mem_iff (x : CirclePlane) : x ∈ referenceRegion ↔ rotateAroundOne x ∈ innerRegion := by
  change _ ↔ epsilon ≤ ‖1+rotate x.1 x.2-centerQ x.1‖ ∧ epsilon ≤ ‖1+rotate x.1 x.2-centerY x.1‖ ∧
    ‖1+ rotate x.1 x.2- 1‖ ≤ nodeRadius
  rw [add_sub_cancel_left, ← center_pos, ← center_neg, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← rotate_sub, ← rotate_sub, norm_rotate, norm_rotate, norm_rotate]; rfl

lemma inner_bounds (x : ℂ) (h : ‖x-1‖ ≤ nodeRadius) : ‖x‖ ≤ 16 ∧ epsilon ≤ ‖x-(-1)‖ := by
  have E := nodePants.separated
  change _ ≤ ‖-(1 : ℂ)-1‖ at E
  have C := norm_sub_norm_le x (1 : ℂ); rw [norm_one] at C; have D : ‖-(1 : ℂ)-1‖ ≤ ‖x- -1‖+ ‖x-1‖ := by
    rw [norm_sub_rev x (-1)]; simpa only [dist_eq_norm] using dist_triangle (-1 : ℂ) x 1
  dsimp only [nodeRadius, epsilon] at *; constructor <;> linarith

lemma outer_bounds (x : ℂ) (h : nodeRadius ≤ ‖x-1‖) (u : Circle) :
    epsilon ≤ ‖x-centerQ u‖ ∧ epsilon ≤ ‖x-centerY u‖ := by
  have H (z : ℂ) (I : ‖z-1‖ = radiusC) : epsilon ≤ ‖x-z‖ := by
    have k := dist_triangle x z 1; simp_rw [dist_eq_norm, I] at k; dsimp only [epsilon, radiusC, nodeRadius] at *; linarith
  constructor
  · apply H; rw [centerQ, add_sub_cancel_left, Manifold.Surface.norm_ray, abs_of_pos (by norm_num [radiusC])]
  apply H; rw [show centerY u - 1 = -(radiusC • (u : ℂ)) from by unfold centerY; abel, norm_neg, Manifold.Surface.norm_ray, abs_of_pos (by norm_num [radiusC])]

def includeOuter := planeInclusion nodePants.pants

def includeInner := rotateAroundOne ∘ planeInclusion innerPants

lemma outer_closedEmbedding : IsClosedEmbedding includeOuter :=
  CircleProduct.planeInclusion_closedEmbedding _ nodePants.infinity_notMem

lemma inner_closedEmbedding : IsClosedEmbedding includeInner :=
  rotationEquiv.toHomeomorph.isClosedEmbedding.comp (CircleProduct.planeInclusion_closedEmbedding _
      CuspC.infinity_notMem)

lemma inner_range_eq (x : CirclePlane) : x ∈ range includeInner ↔ x ∈ innerRegion := by
  obtain ⟨x, rfl⟩ := (show Surjective rotateAroundOne from rotationEquiv.surjective) x; unfold includeInner; rw [range_comp]
  rw [(show Injective rotateAroundOne from rotationEquiv.injective).mem_set_image, ← rotate_mem_iff, ← referenceRegion_iff]; exact mem_range_iff _ CuspC.infinity_notMem x

lemma inner_range (x : CirclePlane) :
    x ∈ range includeInner ↔ x ∈ region C ∧ ‖x.2-1‖ ≤ nodeRadius := by
  rw [inner_range_eq, region_C]; constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨b, (inner_bounds _ c).1, (inner_bounds _ c).2, a⟩, c⟩
  exact fun ⟨⟨a, b, c, k⟩, s⟩ => ⟨k, a, s⟩

lemma outer_range (x : CirclePlane) :
    x ∈ range includeOuter ↔ x ∈ region C ∧ nodeRadius ≤ ‖x.2-1‖ := by
  apply (nodePants.mem_range_iff x).trans; rw [region_C]; constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨(outer_bounds _ c _).2, b, a, (outer_bounds _ c _).1⟩, c⟩
  exact fun ⟨⟨a, b, c, k⟩, s⟩ => ⟨c, b, s⟩

private lemma collar_apply (x : Manifold.TorusModel.Torus) (u : Half) (i : Fin 3) (j : ℝ)
    (e : innerPants.chart i = punctureDisk.affineChart (j : ℂ)) :
    includeInner (collar innerPants i x u) = (x.1, finiteCoord (1 + rotate x.1 (j : ℂ)) (x.1*x.2)
        (Band.pos u)) := by
  let v := Band.pos u
  have h :
      ofComplex (planeInclusion _ (collar innerPants i x u)).2 = ofComplex ((j : ℂ) +
          scaledCollar thickness epsilon x.2 v) := by
    rw [planeInclusion_collar _ CuspC.infinity_notMem, e]; rfl
  refine Prod.ext rfl ?_; change 1+rotate x.1 (planeInclusion _ (collar innerPants i x u)).2 = (1+_)+scaledCollar ..
  rw [isOpenEmbedding_ofComplex.injective h, rotate_add, rotate_scaledCollar, add_assoc]

lemma collar_pos (x : Manifold.TorusModel.Torus) (t : Half) :
    includeInner (collar innerPants 0 x t) = (x.1, finiteCoord (centerQ x.1) (x.1*x.2)
        (Band.pos t)) := by
  rw [collar_apply x t 0 radiusC rfl, center_pos]

lemma collar_single (x : Manifold.TorusModel.Torus) (t : Half) :
    includeInner (collar innerPants 1 x t) = (x.1, finiteCoord (centerY x.1) (x.1*x.2)
        (Band.pos t)) := by
  rw [collar_apply x t 1 (-radiusC) rfl, center_neg]

lemma collar_node (x : Manifold.TorusModel.Torus) (t : Half) :
    includeInner (collar innerPants 2 x t) = nodePants.nodeBicollar ((x.1, x.1*x.2⁻¹),
        Band.neg t) := by
  have h :=
    (planeInclusion_collar innerPants CuspC.infinity_notMem 2 x t).trans
      (reciprocal_collar outerDisk x.2 (Band.pos t))
  refine Prod.ext rfl ?_; change 1+rotate x.1 (planeInclusion _ (collar innerPants 2 x t)).2 = 1+ _
  rw [isOpenEmbedding_ofComplex.injective h, rotate_scaledCollar, show outerDisk.scale⁻¹ = nodeRadius by change (2 : ℝ)⁻¹ = 1/2; norm_num]; rfl

end

end OAI.Geometry.ExoticSphere.Lattice.CuspC

namespace OAI.Geometry.ExoticSphere.Lattice.CuspC

open Set Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (AmbientGluing SmoothGluing)

abbrev Pieces := Space nodePants.pants ⊕ Space innerPants

abbrev body := (CircleProduct.body nodePants.pants).sum (CircleProduct.body innerPants)

def inclusion : Pieces → CirclePlane := Sum.elim includeOuter includeInner

def outerCharts := CircleProduct.parametrization 3

def innerCharts := CircleProduct.parametrization 3

abbrev Port := Fin 3 ⊕ Fin 3

abbrev parametrization := outerCharts.sum innerCharts

lemma inclusion_mem (x : Pieces) : inclusion x ∈ region C := by
  rcases x with x|x
  · exact ((outer_range _).1 (mem_range_self x)).1
  exact ((inner_range _).1 (mem_range_self x)).1

def projection (x : Pieces) : region C := ⟨inclusion x, inclusion_mem x⟩

lemma isQuotientMap : IsQuotientMap projection := by
  have h : Continuous inclusion :=
    outer_closedEmbedding.continuous.sumElim inner_closedEmbedding.continuous
  have l : Continuous projection := h.subtype_mk _; refine l.isClosedMap.isQuotientMap l ?_; intro x
  rcases le_total nodeRadius ‖x.val.2-1‖ with k|k
  · obtain ⟨u, e⟩ := (outer_range _).2 ⟨x.2, k⟩; exact ⟨inl u, Subtype.ext e⟩
  obtain ⟨u, e⟩ := (inner_range _).2 ⟨x.2, k⟩; exact ⟨inr u, Subtype.ext e⟩

def nodeMatrix : TorusMatrix := ⟨1, 0, 1, -1, rfl⟩

def freeMatrix : TorusMatrix := ⟨0, 1, 1, -1, rfl⟩

def pRoute : ComponentMap Unit Port := ⟨fun _ => inr 2, fun _ => nodeMatrix⟩

def qRoute : ComponentMap Unit Port := ComponentMap.reindex (fun _ => inl 2)

def freeRoute : ComponentMap (Fin 4) Port :=
  ⟨![inr 0, inl 0, inr 1, inl 1], ![freeMatrix, TorusMatrix.swap, freeMatrix, TorusMatrix.swap]⟩

def matching : Matching CuspC.Port Unit (Fin 4) := ⟨pRoute, qRoute, freeRoute, by
  constructor
  · intro x y; exact (show ∀ (x y : Unit ⊕ Unit ⊕ Fin 4),
      Sum.elim pRoute.index (Sum.elim qRoute.index freeRoute.index) x = Sum.elim pRoute.index (Sum.elim qRoute.index freeRoute.index) y → x=y from by decide) x y
  unfold Surjective; decide⟩

def gluing :=
  matching.gluing CuspC.parametrization Parametrization.single (Parametrization.copies _)

variable (x : Manifold.TorusModel.Torus) (t : Half)

lemma collar_p : CuspC.body.collar.map (gluing.left x, t) = inr (collar _ 2 (nodeMatrix.act x) t) :=
  congrArg (fun z => CuspC.body.collar.map (z, t)) (Matching.realizes_gluing matching
      CuspC.parametrization _ _ |>.src.map_chart () x)

lemma collar_q : CuspC.body.collar.map (gluing.right x, t) = inl (collar _ 2 x t) := by
  have h :=
    Matching.realizes_gluing matching CuspC.parametrization Parametrization.single
      (Parametrization.copies _) |>.dest.map_chart () x
  exact congrArg (fun z => CuspC.body.collar.map (z, t))
    (h.trans (congrArg (CuspC.parametrization.chart (inl 2)) (TorusMatrix.one_act _)))

lemma includeOuter_node : includeOuter (collar _ 2 x t) = nodePants.nodeBicollar (x, Band.pos t) :=
  nodePants.node_collar ..

lemma includeInner_node :
    includeInner (collar _ 2 (nodeMatrix.act x) t) = nodePants.nodeBicollar (x, Band.neg t) := by
  rw [collar_node, show nodeMatrix.act x = (x.1, x.1*x.2⁻¹) by simp [nodeMatrix, TorusMatrix.act]]; simp

variable {s : Space nodePants.pants} {r : Space innerPants}

private lemma identified_node (e : includeOuter s = includeInner r) :
    (gluing.collars CuspC.body).embeddings.Paired (inr r) (inl s) := by
  have n : ‖(includeInner r).2-nodePants.nodeCenter‖ = nodeRadius :=
    le_antisymm (((inner_range _).1 (mem_range_self r)).2) (by
    change nodeRadius ≤ ‖(includeInner r).2-1‖; rw [← e]; exact ((outer_range _).1 (mem_range_self _)).2)
  obtain ⟨v, V⟩ := (nodePants.node_boundary_iff _).2 n
  exact ⟨v, (collar_p v 0).trans (congrArg inr (inner_closedEmbedding.injective ((includeInner_node v 0).trans (by rw [Band.neg_zero]; exact V)))),
    (collar_q v 0).trans (congrArg inl (outer_closedEmbedding.injective ((includeOuter_node v 0).trans (V.trans e.symm))))⟩

lemma equivalent_of_eq (x y) (e : projection x = projection y) :
    (gluing.collars CuspC.body).embeddings.Identified x y := by
  have E : inclusion x = inclusion y := congrArg Subtype.val e; apply (DisjointEmbeddings.identified_iff ..).2; rcases x with x|x <;> rcases y with y|y
  · exact Or.inl (congrArg inl (outer_closedEmbedding.injective E))
  · exact Or.inr (Or.inr (identified_node E))
  · exact Or.inr (Or.inl (identified_node E.symm))
  exact Or.inl (congrArg inr (inner_closedEmbedding.injective E))

lemma free_collar_val (i : Fin 4) :
    inclusion (CuspC.body.collar.map (CuspC.parametrization.chart (freeRoute.index i)
          ((freeRoute.matrix i).act x), t)) =
    (portsC.body.collar.map ((i, x), t)).val := by
  let u := Band.pos t
  have k : freeMatrix.act x = (x.2,x.1*x.2⁻¹) := by simp [TorusMatrix.act,freeMatrix]
  have M : TorusMatrix.swap.act x = (x.2,x.1) := by simp [TorusMatrix.act,TorusMatrix.swap]
  fin_cases i
  · change includeInner (collar _ 0 (freeMatrix.act x) t) = portsC.collarChart ((0, x), u); rw [collar_pos, collarC_pos, k]; simp [u]
  · change planeInclusion nodePants.pants (collar _ 0 (TorusMatrix.swap.act x) t) = portsC.collarChart ((1, x), u); rw [nodePants.fixed_collar, collarC_neg, M]
  · change includeInner (collar _ 1 (freeMatrix.act x) t) = portsC.collarChart ((2, x), u); rw [collar_single, collarC_single, k]; simp [u]
  change planeInclusion nodePants.pants (collar _ 1 (TorusMatrix.swap.act x) t) = portsC.collarChart ((3, x), u); rw [nodePants.infinity_collar, collarC_infinity, M]

lemma free_collar (i : Fin 4) :
    portsC.body.collar.map ((i, x), t) = projection (CuspC.body.collar.map (gluing.free (i, x),
          t)) := by
  apply Subtype.ext
  exact (free_collar_val x t i).symm.trans (congrArg (fun v => inclusion
        (CuspC.body.collar.map (v, t))) ((matching.realizes_gluing CuspC.parametrization
          Parametrization.single (Parametrization.copies _)).free.map_chart i x).symm)

lemma chartsCompatible :
    AmbientGluing gluing CuspC.body portsC.body projection HorizontalFace.circlePlaneAtlas
      Subtype.val nodePants.nodeBicollar := by
  refine ⟨Subtype.val_injective, SmoothStructure.localDiffeoAt_inclusion
      portsC.pullbackCollar.region.inside, ?_, nodePants.nodeBicollar_local,
         fun x t => (includeInner_node x t).symm.trans (congrArg inclusion (collar_p x t).symm),
         fun x t => (includeOuter_node x t).symm.trans (congrArg inclusion (collar_q x t).symm),
         fun w t => free_collar w.2 t w.1, isQuotientMap, CuspC.equivalent_of_eq⟩
  exact SmoothStructure.localDiffeo_of_sum _ _ _ (CircleProduct.planeInclusion_local _
      nodePants.infinity_notMem)
    (SmoothStructure.LocalDiffeo.comp (CircleProduct.planeInclusion_local _ CuspC.infinity_notMem) rotationEquiv.isLocalDiffeomorph)

def quotient : SmoothGluing CuspC.body gluing portsC.body projection :=
  chartsCompatible.smoothGluing

end

end OAI.Geometry.ExoticSphere.Lattice.CuspC

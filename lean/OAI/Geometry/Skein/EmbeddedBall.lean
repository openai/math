import OAI.Geometry.Manifold.ChartOrientation

/-!
An oriented chart covering the closed unit four-ball defines an embedded ball. Every compact proper
subset of the standard four-sphere lies inside such a ball.
-/

/-!
## Parametrized input balls

We work with open charts from real Euclidean 4-space ("port chart") covering the closed unit
ball.
-/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev AmbientSpace := Euclidean 4

abbrev FourSphere := (Metric.sphere (0 : Euclidean 5) 1 : Type)

lemma sphere_chart_source (v : FourSphere) :
    (ofChartAt AmbientSpace FourSphere (-v)).source = ({v}ᶜ : Set FourSphere) := by
  have : Fact (Module.finrank ℝ (Euclidean 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' 4 (-(-v))).source = _
  simp

lemma sphere_chart_target (v : FourSphere) :
    (ofChartAt AmbientSpace FourSphere (-v)).target = univ := by
  have : Fact (Module.finrank ℝ (Euclidean 5) = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' 4 (-(-v))).target = _
  simp

lemma exists_negative_det (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ d : E ≃L[ℝ] E, d.toContinuousLinearMap.det < 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  open scoped RealInnerProductSpace in
  let K := (ℝ ∙ v)ᗮ
  refine ⟨K.reflection.toContinuousLinearEquiv, ?_⟩
  change LinearMap.det K.reflection.toLinearMap < _
  rw [K.det_reflection, show Module.finrank ℝ _ = 1 from ?_]
  · norm_num
  dsimp [K]
  rw [Submodule.orthogonal_orthogonal]
  exact finrank_span_singleton hv

-- Three useful sets in port coordinates.
abbrev disk (d : ℕ) := Metric.ball (0 : Euclidean d) 1

abbrev closedDisk (d : ℕ) := Metric.closedBall (0 : Euclidean d) 1

abbrev unitSphere (d : ℕ) := Metric.sphere (0 : Euclidean d) 1

universe uM uN
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace AmbientSpace M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace AmbientSpace N]

structure EmbeddedBall (o : Manifold.ChartOrientation AmbientSpace M) where
  chart : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace M
  disk_subset_source : closedDisk 4 ⊆ chart.source
  preserves_orientation : (Manifold.ChartOrientation.standard AmbientSpace).PreservesOrientation o chart

namespace EmbeddedBall
variable {o : Manifold.ChartOrientation AmbientSpace M}
  {o' : Manifold.ChartOrientation AmbientSpace N}

variable (B : EmbeddedBall o)

def body : Set M := B.chart '' closedDisk 4

def inside : Set M := B.chart '' disk 4

def boundary : Set M := B.chart '' unitSphere 4

lemma inside_sub : B.inside ⊆ B.body := Set.image_mono Metric.ball_subset_closedBall

lemma boundary_sub : B.boundary ⊆ B.body := Set.image_mono Metric.sphere_subset_closedBall

lemma inside_open : IsOpen B.inside :=
  B.chart.isOpen_image Metric.isOpen_ball (Metric.ball_subset_closedBall.trans B.disk_subset_source)

lemma body_compact : IsCompact B.body :=
  (isCompact_closedBall (0 : AmbientSpace) 1).image_of_continuousOn
    ((continuousOn B.chart).mono B.disk_subset_source)

lemma body_closed [T2Space M] : IsClosed B.body := B.body_compact.isClosed

lemma body_sub_target : B.body ⊆ B.chart.target := by
  rintro x ⟨y, hy, rfl⟩
  exact B.chart.mem_target (B.disk_subset_source hy)

lemma inside_disj_boundary : Disjoint B.inside B.boundary := by
  rw [Set.disjoint_left]; rintro x ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
  have he' := B.chart.injOn_source (B.disk_subset_source (Metric.sphere_subset_closedBall hz))
    (B.disk_subset_source (Metric.ball_subset_closedBall hy)) he
  subst z
  exact ne_of_lt hy hz

lemma body_eq : B.body = B.inside ∪ B.boundary := by
  rw [body, closedDisk, ← Metric.ball_union_sphere, image_union]
  rfl

def place (φ : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace M N)
    (hφ : o.PreservesOrientation o' φ) (h : B.body ⊆ φ.source) :
    EmbeddedBall o' where
  chart := B.chart.trans φ
  disk_subset_source y hy := ⟨B.disk_subset_source hy, h ⟨y, hy, rfl⟩⟩
  preserves_orientation := (Manifold.ChartOrientation.standard AmbientSpace).preservesOrientation_comp B.preserves_orientation hφ

variable (φ : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace M N)
  (hφ : o.PreservesOrientation o' φ) (h : B.body ⊆ φ.source)

@[simp] lemma place_body : (B.place φ hφ h).body = φ '' B.body :=
  (image_image φ B.chart _).symm

@[simp] lemma place_boundary : (B.place φ hφ h).boundary = φ '' B.boundary :=
  (image_image φ B.chart _).symm

@[simp] lemma place_inside : (B.place φ hφ h).inside = φ '' B.inside :=
  (image_image φ B.chart _).symm

end EmbeddedBall

/-- Every compact proper subset of the standard sphere with *any* given orientation fits in the
interior of an orientation-respecting port. -/
theorem exists_ball_containing (o : Manifold.ChartOrientation AmbientSpace FourSphere)
    {s : Set FourSphere}
    (hs : IsCompact s) (hn : s ≠ univ) : ∃ B : EmbeddedBall o, s ⊆ B.inside := by
  rw [← Set.nonempty_compl] at hn
  obtain ⟨v, hv⟩ := hn
  obtain ⟨d, hd⟩ := exists_negative_det AmbientSpace
  obtain ⟨b, hb, hb', hp⟩ :=
    o.exists_positive_chart (ofChartAt AmbientSpace FourSphere (-v)) (sphere_chart_target v) d hd
  have hsb : s ⊆ b.source := by rw [hb, sphere_chart_source]; exact Set.subset_compl_singleton_iff.mpr hv
  have hall : b.target = univ := hb'.trans (sphere_chart_target _)
  have hk : Bornology.IsBounded (b '' s) :=
    (hs.image_of_continuousOn ((continuousOn b).mono hsb)).isBounded
  obtain ⟨r, hr, hr'⟩ := hk.subset_ball_lt 0 0
  let dr := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := AmbientSpace)) (Units.mk0 r hr.ne')
  have dr_eq (x : AmbientSpace) : dr x = r • x := rfl
  have dr_lin :
      dr.toContinuousLinearMap.toLinearMap = r • (LinearMap.id :
          AmbientSpace →ₗ[ℝ] AmbientSpace) := by
    ext x : 1
    exact dr_eq x
  have pos :
      (Manifold.ChartOrientation.standard AmbientSpace).PreservesOrientation
        (Manifold.ChartOrientation.standard AmbientSpace) (ofLinearEquiv dr) := by
    rw [Manifold.ChartOrientation.chart_preservesOrientation_iff]; intro x _
    change 0 < ((ofLinearEquiv dr).tangent x).det
    rw [tangent_ofLinearEquiv]
    change 0 < LinearMap.det _
    rw [dr_lin, LinearMap.det_smul, LinearMap.det_id]
    exact mul_pos (pow_pos hr _) (by norm_num)
  let B : EmbeddedBall o := ⟨(ofLinearEquiv dr).trans b.symm, by simp [hall],
    (Manifold.ChartOrientation.standard AmbientSpace).preservesOrientation_comp pos (o.preservesOrientation_symm hp)⟩
  use B
  intro x hx
  refine ⟨r⁻¹ • b x, ?_, ?_⟩
  · have hz : ‖b x‖ < r := by simpa using (hr' (Set.mem_image_of_mem b hx))
    change _ ∈ Metric.ball _ _
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    rwa [← div_eq_inv_mul, div_lt_one hr]
  · change b.symm (dr (r⁻¹ • b x)) = x
    rw [dr_eq, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, b.symm_apply_apply (hsb hx)]

end

end OAI.Geometry.Skein

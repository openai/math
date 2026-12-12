import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.Geometry.Skein.FramedTube

/-!
Oriented charts for framed links give local strand parametrizations whose tangent vectors agree up
to positive rescaling.
-/

/-! ## Links on port spheres and their radial cylinders -/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

abbrev ThreeSphere := (Metric.sphere (0 : AmbientSpace) 1 : Type)

abbrev SphereCylinder := ℝ × ThreeSphere

abbrev CylinderModel := ℝ × Euclidean 3

namespace RadialCoordinates

instance : ChartedSpace CylinderModel SphereCylinder :=
  prodChartedSpace _ ℝ (Euclidean 3) ThreeSphere

instance : IsManifold 𝓘(ℝ, CylinderModel) ∞ SphereCylinder := by
  have : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × ThreeSphere) := inferInstance
  rwa [← modelWithCornersSelf_prod] at this

private lemma norm_one (x : ThreeSphere) : ‖(x : AmbientSpace)‖ = 1 := by simp

private def basepoint : ThreeSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
private local instance dim : Fact (Module.finrank ℝ AmbientSpace = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

def direction (x : AmbientSpace) : ThreeSphere := by
  classical
  refine if h : x = 0 then basepoint else ⟨‖x‖⁻¹ • x, ?_⟩
  simp [norm_smul, h]

lemma direction_val {x : AmbientSpace} (h : x ≠ 0) : (direction x).val = ‖x‖⁻¹ • x := by
  classical simp [direction, h]

lemma coe_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, AmbientSpace) ∞ ((↑) : ThreeSphere → AmbientSpace) :=
  contMDiff_coe_sphere

lemma contMDiffAt_of_coe {E : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {x : M} {f : M → ThreeSphere}
    (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, AmbientSpace) ∞ (fun y => (f y : AmbientSpace)) x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ f x := by
  -- Use formula on target chart at f x.
  rw [contMDiffAt_iff_target]
  let v := -(f x)
  let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton
    3 (ne_zero_of_mem_unit_sphere v)).repr
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.continuousAt, ?_⟩
  open scoped RealInnerProductSpace in
  have hx : (innerSL ℝ (v : AmbientSpace) (f x : AmbientSpace)) ≠ 1 := by
    simp [v, coe_neg_sphere]
    norm_num
  have ht :=
    (isClosed_eq (innerSL ℝ (v : AmbientSpace)).continuous (continuous_const
          (y := (1 : ℝ)))).isOpen_compl
  have hc := (contDiffOn_stereoToFun (n := (⊤ : WithTop ENat)) (v := (v : AmbientSpace))).contDiffAt
    (ht.mem_nhds (show (f x : AmbientSpace) ∈ {y | innerSL ℝ (v : AmbientSpace) y = 1}ᶜ from hx))
  have hp := U.contDiff.contDiffAt.comp (f x : AmbientSpace) hc
  change ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ ((U ∘ stereoToFun (v : AmbientSpace)) ∘
      (fun y => (f y : AmbientSpace))) x
  exact (hp.of_le le_top).contMDiffAt.comp x h

lemma smooth_direction {x : AmbientSpace} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, AmbientSpace) (𝓡 3) ∞ direction x := by
  apply contMDiffAt_of_coe
  rw [contMDiffAt_iff_contDiffAt]
  have hn : ContDiffAt ℝ ∞ (fun x : AmbientSpace => ‖x‖) x := contDiffAt_norm ℝ hx
  apply (hn.inv (norm_ne_zero_iff.mpr hx) |>.smul contDiffAt_id).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz using direction_val hz

def radial : Manifold.SmoothPartialEquiv CylinderModel AmbientSpace SphereCylinder AmbientSpace := {
  toFun := fun x => Real.exp x.1 • (x.2 : AmbientSpace)
  invFun := fun y => (Real.log ‖y‖, direction y)
  source := univ
  target := {0}ᶜ
  map_source' := fun ⟨t, z⟩ _ => smul_ne_zero (Real.exp_ne_zero _) (by
    have hh := norm_one z; exact fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh)
  map_target' := fun _ _ => by trivial
  open_source := isOpen_univ
  open_target := isClosed_singleton.isOpen_compl
  left_inv' := fun ⟨t, z⟩ _ => by
    dsimp
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), norm_one z, mul_one,
      Real.log_exp]
    congr 1
    apply Subtype.ext
    rw [direction_val (smul_ne_zero (Real.exp_ne_zero _) (by
      have hh := norm_one z; exact fun h => by rw [h, norm_zero] at hh; exact zero_ne_one hh))]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one z, smul_smul,
        Real.exp_ne_zero]
  right_inv' := fun y hy => by
    dsimp
    have h : y ≠ 0 := hy
    rw [Real.exp_log (norm_pos_iff.mpr h), direction_val h, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),
      one_smul]
  contMDiffOn_toFun := by
    have hc :
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, AmbientSpace) ∞
          (fun (x : ℝ × ThreeSphere) => Real.exp x.1 • (x.2 : AmbientSpace)) := by
      exact (Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul (coe_smooth.comp contMDiff_snd)
    rw [← modelWithCornersSelf_prod] at hc
    exact hc.contMDiffOn
  contMDiffOn_invFun := by
    intro x (hx : x ≠ 0)
    have hn : ContDiffAt ℝ ∞ (fun x : AmbientSpace => ‖x‖) x := contDiffAt_norm ℝ hx
    have hl : ContMDiffAt 𝓘(ℝ, AmbientSpace) 𝓘(ℝ, ℝ) ∞ (fun y : AmbientSpace => Real.log ‖y‖) x :=
      (hn.log (norm_ne_zero_iff.mpr hx)).contMDiffAt
    have hp := hl.prodMk (smooth_direction hx)
    rw [← modelWithCornersSelf_prod] at hp
    exact hp.contMDiffWithinAt }

@[simp] lemma radial_apply (t : ℝ) (x : ThreeSphere) :
    radial (t, x) = Real.exp t • (x : AmbientSpace) := rfl

end RadialCoordinates

structure FramedLink where
  sheet : FramedSubmanifold (Euclidean 3) ThreeSphere 1
  closed : IsClosed sheet.support

namespace FramedLink
open RadialCoordinates
variable (L : FramedLink)

def empty : FramedLink := ⟨FramedSubmanifold.empty _ _ 1, isClosed_empty⟩

@[ext] lemma ext {L Q : FramedLink} (h : L.sheet = Q.sheet) : L = Q := by cases L; cases Q; congr

-- Product of ambient time and a link flattening.
private def cylinderCoordinates (c : Manifold.SmoothPartialEquiv (Euclidean 3)
      (SliceModel 1) ThreeSphere (SliceModel 1)) :
    Manifold.SmoothPartialEquiv CylinderModel (SliceModel 2) SphereCylinder (SliceModel 2) :=
  let L : (ℝ × Euclidean 1) ≃L[ℝ] Euclidean 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean])
  let D : (ℝ × SliceModel 1) ≃L[ℝ] SliceModel 2 :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ (Euclidean 1) (Euclidean 2)).symm.trans
      (L.prodCongr (ContinuousLinearEquiv.refl ℝ _))
  let b := (refl ℝ ℝ).toOpenPartialHomeomorph.prod c.toOpenPartialHomeomorph
  let F :
      Manifold.SmoothPartialEquiv CylinderModel (ℝ × SliceModel 1) SphereCylinder
        (ℝ × SliceModel 1) := {
    __ := b.toPartialEquiv
    open_target := b.open_target
    open_source := b.open_source
    contMDiffOn_toFun := by
      have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × SliceModel 1) ∞
          (fun (x : SphereCylinder) => (x.1, c x.2)) b.source :=
        (contMDiffOn_prod_module_iff _).mpr
          ⟨contMDiff_fst.contMDiffOn, c.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2)⟩
      rw [← modelWithCornersSelf_prod] at hh
      exact hh
    contMDiffOn_invFun := by
      have hh : ContMDiffOn 𝓘(ℝ, ℝ × SliceModel 1) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          (fun (x : ℝ × SliceModel 1) => (x.1, c.symm x.2)) b.target :=
        (contMDiffOn_prod_iff _).mpr
          ⟨contDiff_fst.contMDiff.contMDiffOn, c.symm.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hx => hx.2)⟩
      rw [← modelWithCornersSelf_prod] at hh
      exact hh }
  F.trans (ofLinearEquiv D)

private def sphereProjection : CylinderModel →L[ℝ] Euclidean 3 :=
  ContinuousLinearMap.snd ℝ _ _

private lemma smooth_snd :
    ContMDiff 𝓘(ℝ, CylinderModel) (𝓡 3) ∞ (Prod.snd : SphereCylinder → ThreeSphere) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Prod.snd : ℝ × ThreeSphere → ThreeSphere) :=
    contMDiff_snd
  rwa [← modelWithCornersSelf_prod] at h

private lemma tangent_snd (x : SphereCylinder) :
    mfderiv 𝓘(ℝ, CylinderModel) (𝓡 3) (Prod.snd : SphereCylinder → ThreeSphere) x =
      sphereProjection := by
  have h := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := x)
  rw [← modelWithCornersSelf_prod] at h
  exact h

private lemma normal_cyl (c : Manifold.SmoothPartialEquiv (Euclidean 3) (SliceModel 1) ThreeSphere
      (SliceModel 1))
    {x : SphereCylinder} (hx : x.2 ∈ c.source) :
    (normalProjection 2).comp ((cylinderCoordinates c).tangent x) =
      ((normalProjection 1).comp (c.tangent x.2)).comp sphereProjection := by
  have hc : x ∈ (cylinderCoordinates c).source := ⟨⟨by trivial, hx⟩, by trivial⟩
  let f := fun z : SphereCylinder => ((cylinderCoordinates c) z).2
  have h : mfderiv 𝓘(ℝ, CylinderModel) (𝓡 2) ((normalProjection 2 : SliceModel 2 → Euclidean 2) ∘
        (cylinderCoordinates c : SphereCylinder → SliceModel 2)) x = mfderiv 𝓘(ℝ, CylinderModel) (𝓡 2) ((normalProjection 1 : SliceModel 1 → Euclidean 2) ∘
        ((c : ThreeSphere → SliceModel 1) ∘ Prod.snd)) x := rfl
  rw [mfderiv_comp _ ((normalProjection 2).contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt (cylinderCoordinates c) hc),
    mfderiv_comp _ ((normalProjection 1).contMDiff.mdifferentiable (n := ∞) (by simp) _)
      ((OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt c hx).comp _ (smooth_snd.mdifferentiable (by simp) x)),
    mfderiv_comp x (OAI.Geometry.Manifold.PartialDiffeomorph.mdifferentiableAt c hx) (smooth_snd.mdifferentiable (by simp) x),
    tangent_snd, mfderiv_eq_fderiv, (normalProjection 2).hasFDerivAt.fderiv, mfderiv_eq_fderiv,
    (normalProjection 1).hasFDerivAt.fderiv] at h
  exact h

def cylinder : FramedSubmanifold CylinderModel SphereCylinder 2 where
  support := Prod.snd ⁻¹' L.sheet.support
  frame x := (L.sheet.frame x.2).comp sphereProjection
  frame_zero_off_support x h := by rw [L.sheet.frame_zero_off_support x.2 h, ContinuousLinearMap.zero_comp]
  exists_flattening_chart x hx := by
    obtain ⟨c, hc, h⟩ := L.sheet.exists_flattening_chart x.2 hx
    refine ⟨cylinderCoordinates c, ⟨⟨by trivial, hc⟩, by trivial⟩, ?_⟩
    intro y hy
    refine ⟨(h _ hy.1.2).1, fun hu => ?_⟩
    rw [normal_cyl c hy.1.2, (h _ hy.1.2).2 hu]

/-- The radially collared link specified throughout punctured Euclidean space. -/
def cone : FramedSubmanifold AmbientSpace AmbientSpace 2 := L.cylinder.pushforward radial

lemma mem_cone {x : AmbientSpace} (hx : x ≠ 0) :
    x ∈ L.cone.support ↔ direction x ∈ L.sheet.support :=
  L.cylinder.mem_pushforward radial hx

lemma cone_radial (t : ℝ) (x : ThreeSphere) :
    radial (t, x) ∈ L.cone.support ↔ x ∈ L.sheet.support :=
  L.cylinder.mem_pushforward_apply _ (by trivial)

lemma cone_frame (t : ℝ) (x : ThreeSphere) (v : CylinderModel) :
    L.cone.frame (radial (t, x)) (radial.tangent (t, x) v) = L.sheet.frame x v.2 :=
  L.cylinder.pushforward_frame_apply _ (by trivial) v

lemma zero_not_mem_cone : 0 ∉ L.cone.support :=
  fun hx => L.cylinder.pushforward_sub_target radial hx (by rfl)

@[simp] lemma empty_cone : empty.cone = FramedSubmanifold.empty AmbientSpace AmbientSpace 2 := by
  change FramedSubmanifold.pushforward (cylinder empty) _ = _
  suffices cylinder empty = FramedSubmanifold.empty _ _ _ by rw [this, FramedSubmanifold.pushforward_empty]
  apply FramedSubmanifold.ext_frame
  rfl

lemma cone_closed_away_from_zero {x : AmbientSpace} (hx : x ≠ 0) (h : x ∈ closure L.cone.support) :
    x ∈ L.cone.support := by
  by_contra hn
  have hu : direction x ∈ L.sheet.supportᶜ := fun he => hn ((L.mem_cone hx).mpr he)
  have hh : L.cone.supportᶜ ∈ 𝓝 x := by
    filter_upwards [(smooth_direction hx).continuousAt (L.closed.isOpen_compl.mem_nhds hu),
        isOpen_ne.mem_nhds hx] with y hy hy' using
      fun he => hy ((L.mem_cone hy').mp he)
  exact mem_closure_iff_nhds.mp h _ hh |>.ne_empty (Set.compl_inter_self _)

end FramedLink

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.Khovanov

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open RadialCoordinates

abbrev DiagramSpace := ℂ × ℝ

abbrev RadialModel := ℝ × DiagramSpace

abbrev FramedCurve := FramedSubmanifold DiagramSpace DiagramSpace 1

abbrev SphereChart :=
  Manifold.SmoothPartialEquiv DiagramSpace (Euclidean 3) DiagramSpace ThreeSphere

namespace ChartOrientation

def neg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.neg ℝ

def reverse := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (neg ℝ)

lemma reverse_flip : reverse.toContinuousLinearMap.det = (-1 : ℝ) := by
  change LinearMap.det _ = _
  rw [show reverse.toContinuousLinearMap.toLinearMap = LinearMap.prodMap
      (LinearMap.id (R := ℝ) (M := ℂ)) (-(LinearMap.id (R := ℝ) (M := ℝ))) from LinearMap.ext
      (fun _ => rfl)]
  erw [LinearMap.det_prodMap]; simp

/-- t,x,y,z in precisely this order, z out of the oriented complex plane. -/
def orient' : RadialModel ≃ₗ[ℝ] (Fin 4→ℝ) where
  toFun x := ![x.1, x.2.1.re, x.2.1.im, x.2.2]
  invFun y := (y 0, ⟨y 1, y 2⟩, y 3)
  left_inv _ := rfl
  right_inv _ := funext fun i => by fin_cases i <;> rfl
  map_add' x y := funext fun i => by fin_cases i <;> rfl
  map_smul' r x := funext fun i => by fin_cases i <;> simp

def orient : RadialModel ≃L[ℝ] AmbientSpace :=
  (orient'.toContinuousLinearEquiv).trans (EuclideanSpace.equiv _ ℝ).symm

lemma orient_coords (p : RadialModel) :
    EuclideanSpace.equiv _ ℝ (orient p) = ![p.1, p.2.1.re, p.2.1.im, p.2.2] := rfl

end ChartOrientation
open ChartOrientation

structure LinkChart (K : FramedLink) where
  f : SphereChart
  source_eq_univ : f.source = univ
  covers_support : K.sheet.support ⊆ f.target

variable {K : FramedLink}
namespace LinkChart
variable (d : LinkChart K)

def drawing : FramedCurve := K.sheet.pushforward d.f.symm

lemma mem_source' (x : DiagramSpace) : x ∈ d.f.source := d.source_eq_univ.symm ▸ Set.mem_univ x

lemma drawing_mem (x : DiagramSpace) : x ∈ d.drawing.support ↔ d.f x ∈ K.sheet.support :=
  K.sheet.mem_pushforward _ (d.mem_source' x)

lemma drawing_range : d.f '' d.drawing.support = K.sheet.support := by
  ext x; constructor
  · rintro ⟨x, m, rfl⟩; exact (d.drawing_mem x).1 m
  intro h; use d.f.symm x; rw [d.drawing_mem, d.f.apply_symm_apply (d.covers_support h)]; exact ⟨h, rfl⟩

lemma drawing_compact : IsCompact d.drawing.support := by
  change IsCompact (d.f.symm '' (_ ∩ _)); rw [symm_source, inter_eq_right.mpr d.covers_support]
  exact K.closed.isCompact.image_of_continuousOn (d.f.symm.continuousOn.mono d.covers_support)

lemma exists_chart (K : FramedLink) : Nonempty (LinkChart K) := by
  let z : ThreeSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h : K.sheet.support ≠ univ := fun h => K.sheet.support_not_mem_nhds z (h.symm ▸ univ_mem)
  obtain ⟨x, s⟩ := nonempty_compl.mpr h
  let Q := ofChartAt (Euclidean 3) ThreeSphere (-x); let E : DiagramSpace ≃L[ℝ] Euclidean 3 := ContinuousLinearEquiv.ofFinrankEq (by simp [DiagramSpace, Euclidean])
  have : Fact (Module.finrank ℝ AmbientSpace = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have q : Q.target=univ := by change (stereographic' 3 (-(-x))).target = _; simp
  refine ⟨⟨(ofLinearEquiv E).trans Q.symm, ?_, ?_⟩⟩
  · simp [q]
  have a : Q.source={x}ᶜ := by change (stereographic' 3 (-(-x))).source = _; simp
  simp only [trans_target, symm_target, symm_symm, ofLinearEquiv_target, preimage_univ, inter_univ,
      a]
  exact fun y i q => s ((show y = x from q) ▸ i)

private def retro :
    Manifold.SmoothPartialEquiv RadialModel CylinderModel RadialModel SphereCylinder where
  __ := (refl ℝ ℝ).toPartialEquiv.prod d.f.toPartialEquiv
  open_source := isOpen_univ.prod d.f.open_source
  open_target := isOpen_univ.prod d.f.open_target
  contMDiffOn_toFun := by
    rw [← chartedSpaceSelf_prod]; let : ChartedSpace RadialModel RadialModel := prodChartedSpace ℝ ℝ DiagramSpace DiagramSpace
    exact (ProductCharts.prod (refl ℝ ℝ) d.f).contMDiffOn
  contMDiffOn_invFun := by
    rw [← chartedSpaceSelf_prod]; let : ChartedSpace RadialModel RadialModel := prodChartedSpace ℝ ℝ DiagramSpace DiagramSpace
    exact (ProductCharts.prod (refl ℝ ℝ) d.f).symm.contMDiffOn

def radialChart : Manifold.SmoothChart RadialModel RadialModel :=
  (d.retro.trans radial).trans (ofLinearEquiv orient.symm)

@[simp] lemma radialChart_source : d.radialChart.source = univ :=
  eq_univ_of_forall fun (_t, y) => ⟨⟨⟨trivial, d.mem_source' y⟩, trivial⟩, trivial⟩

def Positive := ∀ x, 0 < (d.radialChart.tangent x).det

lemma direct_iff : d.Positive ↔ 0 < (d.radialChart.tangent 0).det :=
  ⟨fun h => h _, fun h x => ((Manifold.ChartOrientation.standard
          RadialModel).positive_iff_of_isPreconnected isPreconnected_univ d.radialChart (by simp)
        (mem_univ 0) (mem_univ x)).mp h⟩

abbrev CoordinateChange := DiagramSpace ≃ₘ[ℝ] DiagramSpace

def changeCoordinates (p : CoordinateChange) : LinkChart K :=
  ⟨p.symm.toPartialDiffeomorph.trans
      d.f, by simp [d.source_eq_univ], by simpa using d.covers_support⟩

lemma changeCoordinates_wire (p : CoordinateChange) :
    (d.changeCoordinates p).drawing = d.drawing.pushforward p.toPartialDiffeomorph := by
  unfold drawing changeCoordinates; rw [FramedSubmanifold.pushforward_pushforward];

  rfl

abbrev reversed : LinkChart K := d.changeCoordinates reverse.toDiffeomorph

lemma back_iff : d.reversed.Positive ↔ ¬d.Positive := by
  let E := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr reverse
  have h :
      (d.reversed.radialChart : RadialModel→ RadialModel) = (ofLinearEquiv E).trans d.radialChart :=
        rfl
  have a : (d.reversed.radialChart.tangent 0).det = -(d.radialChart.tangent 0).det := by
    rw [tangent_congr d.reversed.radialChart ((ofLinearEquiv E).trans d.radialChart)
        (h ▸ EventuallyEq.rfl : (d.reversed.radialChart : RadialModel→ RadialModel)=ᶠ[𝓝 0]
          (ofLinearEquiv E).trans d.radialChart)]
    rw [Manifold.tangent_det_trans (ofLinearEquiv E) d.radialChart (by simp), ofLinearEquiv_apply,
        map_zero, tangent_ofLinearEquiv]
    have e : E.toContinuousLinearMap.det = reverse.toContinuousLinearMap.det := by
      change (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) reverse.toContinuousLinearMap.toLinearMap).det = _; rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    rw [e, reverse_flip]; ring
  rw [direct_iff, d.direct_iff, a, neg_pos, not_lt]
  have i := Manifold.tangent_det_ne_zero d.radialChart (x := 0) (by simp)
  exact lt_iff_le_and_ne.trans ⟨And.left, fun h => ⟨h, i⟩⟩

end LinkChart

end

end OAI.Geometry.Skein.Khovanov

/-! ## Ribbons in the chart, and oriented parametrisations -/

namespace OAI.Geometry.Skein.Khovanov

open scoped ContDiff _root_.Topology _root_.Manifold Function Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open RadialCoordinates ChartOrientation
variable {D : FramedCurve} {x y : DiagramSpace}

namespace StrandCoordinates

abbrev shape : DiagramSpace ≃L[ℝ] ℝ × Euclidean 2 :=
  (((Complex.equivRealProdCLM).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      ProductCharts.axes.symm)

def xCoord := (ContinuousLinearMap.fst ℝ ℝ (Euclidean 2)).comp shape.toContinuousLinearMap

def yz := (ContinuousLinearMap.snd ℝ ℝ (Euclidean 2)).comp shape.toContinuousLinearMap

def line := shape.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ (Euclidean 2))

@[simp] lemma xCoord_line (t) : xCoord (line t) = t :=
  congrArg Prod.fst (shape.apply_symm_apply (t, 0))

@[simp] lemma yz_line (t) : yz (line t) = 0 := congrArg Prod.snd (shape.apply_symm_apply (t, 0))

lemma zero_yz {p : DiagramSpace} : yz p = 0 ↔ p = line (xCoord p) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · apply shape.injective; change shape p = shape (shape.symm (xCoord p, 0)); rw [shape.apply_symm_apply]; exact Prod.ext rfl t
  rw (occs := .pos [1]) [t]; exact yz_line _

def flips :=
  (shape.trans ((neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean 2)))).trans shape.symm

lemma flips_xCoord (x : DiagramSpace) : xCoord (flips x) = -(xCoord x) :=
  congrArg Prod.fst (shape.apply_symm_apply (-xCoord x, yz x))

lemma flips_yz (x : DiagramSpace) : yz (flips x) = yz x :=
  Eq.trans (congrArg Prod.snd (shape.apply_symm_apply (-xCoord x, yz x))) rfl

lemma determinant (g : DiagramSpace→L[ℝ] DiagramSpace) (h : yz.comp g = yz) :
    g.det = xCoord (g (line 1)) := by
  -- Block form from source/target coordinates.
  classical
  let E := shape.toLinearEquiv; let F := (E.toLinearMap.comp g.toLinearMap).comp E.symm.toLinearMap
  let p := Module.Free.chooseBasis ℝ ℝ; let u := Module.Free.chooseBasis ℝ (Euclidean 2)
  let b := p.prod u
  have v (z) : (F z).2 = z.2 :=
    (DFunLike.congr_fun h (shape.symm z)).trans (congrArg Prod.snd (shape.apply_symm_apply _))
  let f : ℝ→ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (F.comp (LinearMap.inl ℝ _ _))
  let t := (LinearMap.fst ℝ _ _).comp (F.comp (LinearMap.inr ℝ _ _))
  change g.toLinearMap.det = _
  rw [← LinearMap.det_conj g.toLinearMap E]
  change F.det = _
  rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b F = Matrix.fromBlocks
      (LinearMap.toMatrix p p f) (LinearMap.toMatrix u p t) 0 1 from ?_,
      Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix, Matrix.det_one, mul_one,
      LinearMap.det_ring]
  rfl

  ext (i|i) (j|j) <;> simp [b,  LinearMap.toMatrix_apply,f,t,v,Finsupp.single_apply, Matrix.one_apply, eq_comm]

lemma flips_det : flips.toContinuousLinearMap.det = (-1 : ℝ) := by
  rw [determinant flips.toContinuousLinearMap (ContinuousLinearMap.ext (fun v => flips_yz v))]; change xCoord (flips (line 1)) = _; rw [flips_xCoord, xCoord_line]

end StrandCoordinates
open StrandCoordinates

structure StrandChart (D : FramedCurve) where
  chart : Manifold.SmoothChart DiagramSpace DiagramSpace
  straight {x : DiagramSpace} : x ∈ chart.source → (x ∈ D.support ↔ yz (chart x) = 0)
  normal {x : DiagramSpace} : x ∈ chart.source → x ∈ D.support → D.frame x = yz.comp (chart.tangent x)

namespace StrandChart

private def lineEquiv : Euclidean 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean])

private def localEquiv :=
  (lineEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean 2))).trans shape.symm

private lemma localEquiv_yz (p : SliceModel 1) : yz (localEquiv p) = p.2 :=
  congrArg Prod.snd (shape.apply_symm_apply (lineEquiv p.1, p.2))

lemma exists_chart (p : x ∈ D.support) : ∃ b : StrandChart D, x ∈ b.chart.source := by
  obtain ⟨g, i, v⟩ := D.exists_flattening_chart x p
  let T := g.trans (ofLinearEquiv localEquiv)
  refine ⟨ { chart := T
             straight {x} z := by change _ ↔ yz (localEquiv (g x))=_; rw [localEquiv_yz]; exact (v x z.1).1.symm
             normal {x} z h := by rw [(v x z.1).2 h,tangent_trans g (ofLinearEquiv localEquiv) z,tangent_ofLinearEquiv]; exact DFunLike.ext _ _ (fun w=> (localEquiv_yz (g.tangent x w)).symm) },i,trivial⟩

def opposite (c : StrandChart D) : StrandChart D where
  chart := c.chart.trans (ofLinearEquiv flips)
  straight {x} m := by rw [trans_apply,ofLinearEquiv_apply,flips_yz]; exact c.straight m.1
  normal v t := by rw [c.normal v.1 t,tangent_trans c.chart (ofLinearEquiv flips) v,tangent_ofLinearEquiv]; exact DFunLike.ext _ _ (fun _=> (flips_yz _).symm)

end StrandChart

structure OrientedStrandChart (D : FramedCurve) extends StrandChart D where
  positive_det {x : DiagramSpace} : x ∈ chart.source → 0 < (chart.tangent x).det

namespace OrientedStrandChart

lemma exists_chart (p : x ∈ D.support) : ∃ d : OrientedStrandChart D, x ∈ d.chart.source := by
  obtain ⟨g, k⟩ := StrandChart.exists_chart p
  suffices e : ∃ d : StrandChart D, x ∈ d.chart.source ∧ 0 < (d.chart.tangent x).det by
    obtain ⟨f, m, i⟩ := e; obtain ⟨U, h, v, t⟩ := mem_nhds_iff.mp (((Manifold.continuousOn_tangent_det f.chart).continuousAt (f.chart.open_source.mem_nhds m)).eventually (lt_mem_nhds i))
    exact ⟨⟨⟨f.chart.restrSource U v, fun k => f.straight k.1, fun k => f.normal k.1⟩,
          fun m => h m.2⟩, m, t⟩
  rcases lt_or_gt_of_ne (Manifold.tangent_det_ne_zero g.chart k) with h|h; swap; exact ⟨_,k,h⟩
  exact ⟨g.opposite, ⟨k, trivial⟩, by change 0 < (g.chart.trans (ofLinearEquiv flips) |>.tangent x).det; rw [Manifold.tangent_det_trans _ (ofLinearEquiv flips) (show x ∈ _ from ⟨k, trivial⟩), tangent_ofLinearEquiv, flips_det, neg_one_mul]; linarith⟩

variable (c d : OrientedStrandChart D) {z : ℝ}

def parameter (v : DiagramSpace) := xCoord (c.chart v)

def parametrize := c.chart.symm ∘ (line : ℝ→ DiagramSpace)

def positiveTangent (v : DiagramSpace) := c.chart.symm.tangent (c.chart v) (line 1)

def ParameterDomain := line ⁻¹' c.chart.target

lemma line_parameter (p : x ∈ c.chart.source) (v : x ∈ D.support) :
    line (c.parameter x) = c.chart x :=
  ((zero_yz).1 ((c.straight p).1 v)).symm

lemma parameter_mem (p : x ∈ c.chart.source) (v : x ∈ D.support) :
    c.parameter x ∈ c.ParameterDomain := by
  unfold ParameterDomain; rw [mem_preimage, c.line_parameter p v]; exact c.chart.mem_target p

lemma domain_open : IsOpen c.ParameterDomain := c.chart.open_target.preimage line.continuous

lemma parametrize_mem_source (a : z ∈ c.ParameterDomain) : c.parametrize z ∈ c.chart.source :=
  c.chart.mem_source a

lemma parametrize_line (a : z ∈ c.ParameterDomain) : c.chart (c.parametrize z) = line z :=
  c.chart.apply_symm_apply a

lemma parametrize_mem_support (a : z ∈ c.ParameterDomain) : c.parametrize z ∈ D.support :=
  (c.straight (c.parametrize_mem_source a)).mpr (by rw [c.parametrize_line a, yz_line])

lemma parameter_parametrize (a : z ∈ c.ParameterDomain) : c.parameter (c.parametrize z) = z := by
  rw [parameter, c.parametrize_line a, xCoord_line]

lemma parametrize_parameter (p : x ∈ c.chart.source) (v : x ∈ D.support) :
    c.parametrize (c.parameter x) = x := by
  rw [parametrize, comp_apply, c.line_parameter p v, c.chart.symm_apply_apply p]

lemma parametrize_inj : InjOn c.parametrize c.ParameterDomain :=
  fun _ hx _ hy e => (c.parameter_parametrize hx).symm.trans ((congrArg c.parameter e).trans
      (c.parameter_parametrize hy))

lemma parametrize_td (a : z ∈ c.ParameterDomain) : ContDiffAt ℝ ∞ c.parametrize z :=
  ((contMDiffAt_iff_contDiffAt.mp (c.chart.symm.contMDiffAt a)).comp z line.contDiff.contDiffAt)

lemma parameter_td (a : x ∈ c.chart.source) : ContDiffAt ℝ ∞ c.parameter x :=
  xCoord.contDiff.contDiffAt.comp x (contMDiffAt_iff_contDiffAt.mp (c.chart.contMDiffAt a))

lemma positiveTangent_ne (a : x ∈ c.chart.source) : c.positiveTangent x ≠ 0 :=
  ((c.chart.tangentIso a).symm.map_ne_zero_iff).2 (fun p => (one_ne_zero (α := ℝ))
      (by rw [← xCoord_line 1, p, map_zero]))

lemma positiveTangent_norm (a : x ∈ c.chart.source) (v : x ∈ D.support) :
    D.frame x (c.positiveTangent x) = 0 := by
  rw [c.normal a v, ContinuousLinearMap.comp_apply]
  rw [show c.chart.tangent x (c.positiveTangent x) =
      line 1 from (c.chart.tangentIso a).apply_symm_apply (line 1), yz_line]

lemma ker_frame_eq_tangent (a : x ∈ c.chart.source) (v : x ∈ D.support) {p : DiagramSpace} :
    D.frame x p = 0 ↔ ∃ s : ℝ, p = s • c.positiveTangent x := by
  rw [c.normal a v, ContinuousLinearMap.comp_apply, zero_yz]
  let Q := c.chart.tangentIso a
  refine ⟨fun d => ⟨xCoord (Q p), Q.injective (d.trans ?_)⟩, ?_⟩
  · change line (xCoord (Q p)) = Q (xCoord (Q p) • Q.symm (line 1)); rw [map_smul, Q.apply_symm_apply, ← map_smul]; simp
  rintro ⟨s, rfl⟩; rw [map_smul, show c.chart.tangent x (c.positiveTangent x) = line 1 from Q.apply_symm_apply _, map_smul, map_smul, xCoord_line]

lemma hasFDerivAt_chart (c : Manifold.SmoothPartialEquiv DiagramSpace DiagramSpace DiagramSpace
      DiagramSpace) (i : x ∈ c.source) :
    HasFDerivAt c (c.tangent x) x := by
  rw [tangent, mfderiv_eq_fderiv]; exact (contMDiffAt_iff_contDiffAt.mp (c.contMDiffAt i) |>.differentiableAt (by simp)).hasFDerivAt

lemma hasDerivAt_parametrize (a : z ∈ c.ParameterDomain) :
    HasDerivAt c.parametrize (c.positiveTangent (c.parametrize z)) z := by
  rw [positiveTangent, c.parametrize_line a]
  exact (hasFDerivAt_chart c.chart.symm a).comp_hasDerivAt z line.hasFDerivAt.hasDerivAt

lemma tangents_pos_proportional (p : x ∈ c.chart.source) (k : x ∈ d.chart.source)
    (v : x ∈ D.support) :
    ∃ s : ℝ, 0 < s ∧ c.positiveTangent x = s • d.positiveTangent x := by
  obtain ⟨s, j⟩ := (d.ker_frame_eq_tangent k v).1 (c.positiveTangent_norm p v)
  refine ⟨s, ?_, j⟩
  let P := c.chart.tangentIso p; let K := d.chart.tangentIso k
  let f := P.symm.trans K
  have i :
      f.toContinuousLinearMap.det = (d.chart.tangent x).det *
        (c.chart.symm.tangent (c.chart x)).det :=
    LinearMap.det_comp K.toLinearEquiv.toLinearMap P.symm.toLinearEquiv.toLinearMap
  have a : yz.comp f.toContinuousLinearMap = yz := ContinuousLinearMap.ext (fun y => by
    obtain ⟨y, rfl⟩ := P.surjective y; change yz (K (P.symm _)) = _; rw [P.symm_apply_apply]; exact DFunLike.congr_fun ((d.normal k v).symm.trans (c.normal p v)) y )
  have e : xCoord (f (line 1)) = s := by
    change xCoord (K (c.positiveTangent x)) = _; rw [j, map_smul, show K (d.positiveTangent x) = line 1 from K.apply_symm_apply _, map_smul, xCoord_line]; simp
  rw [← e, show xCoord (f (line 1)) = _ from (determinant _ a).symm, i,
      Manifold.tangent_det_symm _ p]
  exact mul_pos (d.positive_det k) (inv_pos.mpr (c.positive_det p))

end OrientedStrandChart

end

end OAI.Geometry.Skein.Khovanov

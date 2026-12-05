module

public import OAI.GeometricTopology.TorusInsertion.Assembly
public import OAI.GeometricTopology.ExitCollar.Extension

/-! Normal coordinates on a thin neighborhood of a framed surface. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.TowerModel
open GeometricTopology (CircleHomeomorphism SquareBoundary CompactGraph Plane)
open GeometricTopology.TorusSubdivision
open GeometricTopology.TorusEmbedding (circleEquiv squareHomeomorph radialPoint TorusParametrization UnitCircle circleCoord polarPoint)
open GeometricTopology.TorusCompression (AdmitsAngularControl HasPlugs Cut attachingImage)
open GeometricTopology.TorusInsertion
open scoped ContDiff

def quarterTurn:Plane≃ₜPlane where
 toFun z := (-z.2, z.1)
 invFun z := (z.2,-z.1)
 left_inv _ := (Prod.ext rfl (neg_neg _))
 right_inv _ := (Prod.ext (neg_neg _) rfl)
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop

@[simp] lemma nullFrameLoop_norm (z) :‖quarterTurn z‖=‖z‖ := by simp [quarterTurn, Prod.norm_def, max_comm]
@[simp] lemma norm_inverse_rotation (z) :‖quarterTurn.symm z‖=‖z‖ := by
 simpa using (nullFrameLoop_norm (quarterTurn.symm z)).symm
lemma nullFrameLoop_smul (r : ℝ) (z) : quarterTurn (r • z) = r • quarterTurn z :=
 Prod.ext (by change -(r • z.2) = r • (-z.2); rw [smul_neg]) rfl

def angularReparametrization : CircleHomeomorphism :=
    (boundaryEquivSphere.trans (quarterTurn.symm.subtype fun t =>
  (mem_sphere_zero_iff_norm).trans (by simp))).trans boundaryEquivSphere.symm

lemma circlePoint_inverseRotation (x) : circlePoint
    (angularReparametrization x) = quarterTurn.symm (circlePoint x) := rfl

abbrev parameterSquare := GeometricTopology.TorusEmbedding.squareHomeomorph
abbrev toComplex := Complex.equivRealProdCLM.symm

def interpolateSquare (r : ℝ) (z : Plane) : ℂ :=
  let u := quarterTurn z
  (1-r) • parameterSquare.symm u+r • toComplex u
@[fun_prop] lemma continuous_interpolateSquare : Continuous (uncurry interpolateSquare) := by unfold uncurry interpolateSquare; fun_prop

lemma interpolateSquare_smul (r : ℝ) (t : ℝ) (z) : interpolateSquare r
    (t • z) = t • interpolateSquare r z := by
 simp only [interpolateSquare, nullFrameLoop_smul, parameterSquare, GeometricTopology.TorusEmbedding.squareHomeomorph_symm_smul, map_smul, smul_add]
 rw [smul_comm t, smul_comm t]

@[simp] lemma interpolateSquare_null (r) : interpolateSquare r 0 = 0 := by simpa using interpolateSquare_smul r 0 0

lemma interpolateSquare_zero (z) : interpolateSquare 0 z = parameterSquare.symm
    (quarterTurn z) := by simp [interpolateSquare]
lemma interpolateSquare_end (z) : interpolateSquare 1 z = toComplex
    (quarterTurn z) := by simp [interpolateSquare]

lemma interpolateSquare_front x : interpolateSquare 0
    (circlePoint (angularReparametrization x)) = circleCoord (circleEquiv x) := by
 rw [interpolateSquare_zero, circlePoint_inverseRotation, quarterTurn.apply_symm_apply]
 rfl

lemma interpolateSquare_one_boundary x : interpolateSquare 1
    (circlePoint x) = GeometricTopology.TorusInsertion.rotatedCoordinate x := by rw [interpolateSquare_end]; rfl

lemma interpolateSquare_factor {r : ℝ} (h : r ∈ Icc 0 1) (z : Plane) :
   ∃ t : ℝ, 0<t ∧ interpolateSquare r z = t • toComplex (quarterTurn z) := by
 by_cases n : z = 0
 · subst z; exact ⟨1, zero_lt_one, by simp [interpolateSquare_null, show quarterTurn 0 = 0 by simp [quarterTurn]]⟩
 let a := ‖quarterTurn z‖/‖toComplex (quarterTurn z)‖
 have p : 0<‖quarterTurn z‖ := by simp [n]
 have k : 0<‖toComplex (quarterTurn z)‖ := norm_pos_iff.mpr
    ((EmbeddingLike.map_ne_zero_iff (f := toComplex)).mpr (norm_pos_iff.mp p))
 have u : 0<a := div_pos p k
 obtain ⟨l, d⟩ := h
 refine ⟨(1-r)*a+r,?_, Eq.symm (show _ = _ by rw[add_smul, mul_smul]; rfl)⟩
 rcases l.eq_or_lt with b|b
 · rw[← b]; simpa
 exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr d) u.le) b

lemma interpolateSquare_inj {r} (h : r ∈ Icc 0 1) : Injective (interpolateSquare r) := by
 have c {x y} (v : (interpolateSquare r) x = interpolateSquare r y) (n : x ≠ 0) : x = y := by
    obtain ⟨u, d, k⟩ := interpolateSquare_factor h x
    obtain ⟨t, b, j⟩ := interpolateSquare_factor h y
    have e : u • x = t • y := by
      apply quarterTurn.injective; apply toComplex.injective
      rw [nullFrameLoop_smul, nullFrameLoop_smul, map_smul, map_smul,← k,← j, v]

    have w : interpolateSquare r x ≠ 0 := by
      rw[k]
      exact smul_ne_zero d.ne' ((EmbeddingLike.map_ne_zero_iff (f := toComplex)).mpr
          (norm_pos_iff.mp (by simp [n])))
    have z : u = t := by
      apply smul_left_injective ℝ w
      exact (interpolateSquare_smul r u x).symm.trans ((congrArg _ e).trans ((interpolateSquare_smul r t y).trans (congrArg _ v.symm)))
    exact smul_right_injective _ d.ne' (e.trans ((congrArg (· • y) z).symm))
 intro x y m
 rcases eq_or_ne x 0 with rfl|n
 · rcases eq_or_ne y 0 with rfl|n
   · rfl
   exact (c m.symm n).symm
 exact c m n

abbrev designatedDirection := GeometricTopology.TorusEmbedding.radialPoint

lemma exists_cutoff (C : HandleSites) :∃ m : C.ambientSurface → ℝ, Continuous m ∧
    (∀ a, m a ∈ Icc 0 1) ∧ EqOn m 0 C.boundary ∧ EqOn m 1 C.handles := by
 have r : Disjoint C.boundary C.handles := disjoint_left.mpr fun _ u v => by
   obtain ⟨_, p, _, w, rfl⟩ := mem_iUnion₂.mp v
   exact C.torusInclusion_boundary p (puncturedTorus_subset_chart w) u
 obtain ⟨f, a, b, c⟩ := exists_continuous_zero_one_of_isClosed C.isCompact_boundary.isClosed C.isCompact_handles.isClosed r
 exact ⟨_, f.2, c, a, b⟩

abbrev interpolationCoefficient (C : HandleSites) := (exists_cutoff C).choose
@[fun_prop] lemma interpolationCoefficient_cont (C : HandleSites) : Continuous (interpolationCoefficient C) := (exists_cutoff C).choose_spec.1
lemma coefficient_mem_interval (C) (a) : interpolationCoefficient C a ∈ Icc 0 1 :=
    (exists_cutoff C).choose_spec.2.1 _
lemma interpolationCoefficient_starts (C) {a} (h : a ∈ C.boundary) :
    interpolationCoefficient C a = 0 := (exists_cutoff C).choose_spec.2.2.1 h
lemma coefficient_eq_one (C) {a} (h : a ∈ C.handles) : interpolationCoefficient C a = 1 :=
    (exists_cutoff C).choose_spec.2.2.2 h

variable (t : FramedSurface)
def scaledNormalMap (C : HandleSites) (δ : ℝ) (u : C.ambientSurface×Plane) :
    C.ambientSurface × ℂ := (u.1, δ • interpolateSquare (interpolationCoefficient C u.1) u.2)
def normalChart (δ : ℝ) : t.sites.ambientSurface×Plane → complexTwoSpace :=
    t.chart ∘ scaledNormalMap t.sites δ

lemma exists_chart_neighborhood
    (t : FramedSurface) :∃ V, IsOpen V ∧ t.sites.zeroSection ⊆ V ∧ DiffeoOn t.chart V := by
 obtain ⟨e, k, u, r⟩ := t.diffeoOn.extends_to_partialHomeomorph t.sites.isCompact_zeroSection
 exact ⟨e.source, e.open_source, k, r ▸ u⟩

abbrev chosenNeighborhood := (exists_chart_neighborhood t).choose
lemma chartOn_domain : DiffeoOn t.chart (chosenNeighborhood t) :=
    (exists_chart_neighborhood t).choose_spec.2.2
lemma surface_subset_domain : t.sites.zeroSection ⊆ chosenNeighborhood t :=
    (exists_chart_neighborhood t).choose_spec.2.1
lemma isOpen_domain : IsOpen (chosenNeighborhood t) := (exists_chart_neighborhood t).choose_spec.1

abbrev unitNeighborhood (C : HandleSites) := C.surface ×ˢ closedBall (0 : Plane) 1
lemma isCompact_unitNeighborhood (C : HandleSites) : IsCompact (unitNeighborhood C) :=
    C.isCompact_surface.prod (isCompact_closedBall ..)

structure RegularChart (t : FramedSurface) (δ : ℝ) : Prop where
  pos : 0<δ
  lt_one : δ<1
  mapsTo : MapsTo (scaledNormalMap t.sites δ) (unitNeighborhood t.sites) (chosenNeighborhood t)

@[fun_prop] lemma cont_scaledNormalMap (C : HandleSites) : Continuous (uncurry (scaledNormalMap C)) := by
 unfold uncurry scaledNormalMap
 refine continuous_snd.fst.prodMk ?_
 exact continuous_fst.smul (continuous_interpolateSquare.comp ((interpolationCoefficient_cont _ |>.comp (continuous_snd.fst)).prodMk continuous_snd.snd))

@[simp] lemma scaledNormalMap_zero (C : HandleSites) (δ) (a) : scaledNormalMap C δ (a, 0) = (a, 0) := by simp[scaledNormalMap]

lemma zero_scaledNormalMap (C : HandleSites) (u) : scaledNormalMap C 0 u =
    (u.1, 0) := by simp[scaledNormalMap]
lemma eventually_regularChart : ∀ᶠδ in 𝓝[>] 0,RegularChart t δ:=by
 have z:∀ᶠδ in 𝓝 0,∀b∈unitNeighborhood t.sites,scaledNormalMap t.sites δ b∈chosenNeighborhood t:=
  (isCompact_unitNeighborhood t.sites).eventually_uniform_on_compact fun b u => (cont_scaledNormalMap t.sites).continuousAt.eventually
    ((isOpen_domain _).eventually_mem (show scaledNormalMap t.sites 0 b ∈ _ from (zero_scaledNormalMap t.sites b).symm ▸ surface_subset_domain _ ⟨u.1, rfl⟩))
 filter_upwards [z.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT zero_lt_one] with _ h d
 exact ⟨d.1, d.2, fun _ u => h _ u⟩

abbrev normalDomain (C : HandleSites) : Set (boundaryProduct C) := C.surface ×ˢ univ
def normalCircle (C : HandleSites) (x : boundaryProduct C) : C.ambientSurface×Plane :=
    (x.1, circlePoint x.2)

def thickenedImage (δ : ℝ) : Set complexTwoSpace := normalChart t δ '' unitNeighborhood t.sites
def boundaryChart (δ) := normalChart t δ ∘ normalCircle t.sites
def lateralSurface (δ) := boundaryChart t δ '' normalDomain t.sites

lemma isCompact_normalDomain (C : HandleSites) : IsCompact (normalDomain C) :=
    C.isCompact_surface.prod isCompact_univ
lemma normalCircle_sub (C : HandleSites) : MapsTo (normalCircle C) (normalDomain C) (unitNeighborhood C) := fun _ u =>
   ⟨u.1, mem_closedBall_zero_iff.mpr (norm_ring _).le⟩
@[fun_prop] lemma normalCircle_ct (C : HandleSites) : Continuous (normalCircle C) := by unfold normalCircle; fun_prop
lemma normalCircle_inj (C : HandleSites) : Injective (normalCircle C) := fun _ _ h =>
   Prod.ext (Prod.ext_iff.mp h).1 (GeometricTopology.injective_circlePoint (Prod.ext_iff.mp h).2)
lemma lateral_subset_neighborhood (δ) : lateralSurface t δ ⊆ thickenedImage t δ := by
 rintro _ ⟨_, u, rfl⟩; exact ⟨_, normalCircle_sub _ u, rfl⟩

namespace RegularChart
variable {t} {δ : ℝ} (w : RegularChart t δ)
include w
lemma continuousOn_normalChart : ContinuousOn (normalChart t δ) (unitNeighborhood t.sites) :=
 (chartOn_domain t).cont.comp ((cont_scaledNormalMap t.sites).comp (continuous_const.prodMk continuous_id)).continuousOn w.mapsTo
lemma injOn_normalChart : InjOn (normalChart t δ) (unitNeighborhood t.sites) := by
   rintro ⟨x, y⟩ u ⟨z, o⟩ v h
   obtain ⟨rfl, e⟩ : x = z ∧ _ := Prod.ext_iff.mp ((chartOn_domain t).injOn (w.mapsTo u) (w.mapsTo v) h)

   exact Prod.ext rfl (interpolateSquare_inj (coefficient_mem_interval _ x) (smul_right_injective _ w.pos.ne' e))
lemma continuousOn_boundaryChart : ContinuousOn (boundaryChart t δ) (normalDomain t.sites) :=
 w.continuousOn_normalChart.comp (normalCircle_ct _).continuousOn (normalCircle_sub _)
lemma injOn_boundaryChart : InjOn (boundaryChart t δ) (normalDomain t.sites) :=
 w.injOn_normalChart.comp (normalCircle_inj _).injOn (normalCircle_sub _)

lemma compact_neighborhood : IsCompact (thickenedImage t δ) :=
    (isCompact_unitNeighborhood _).image_of_continuousOn w.continuousOn_normalChart

end RegularChart

/-- Agreement of the two parametrizations along the entire attaching collar. -/
def CollarAgreement (p : TorusParametrization) (g : complexTwoSpace → complexTwoSpace) (δ : ℝ) :
    Prop :=
 (p:complexTwoSpace→complexTwoSpace)=ᶠ[𝓝ˢ (GeometricTopology.TorusEmbedding.solidTorus 1)] fun x=>g (x.1,δ•x.2)
lemma fits {p : TorusParametrization} {g δ} (h : CollarAgreement p g δ) {x v}
    (t : x ∈ unitCircleSet) (u :‖v‖ ≤ 1) :
  p (x, v) = g (x, δ • v) :=
 eventually_nhdsSet_iff_forall.mp h (x, v)
  ⟨t, mem_closedBall_zero_iff.mpr u⟩ |>.self_of_nhds

section
variable {t} {p : TorusParametrization} {δ : ℝ} (h : CollarAgreement p t.attachingBoundary.chart δ)
include h

lemma chart_eq_on_inlet {x} (r : x ∈ unitCircleSet) {z : Plane} (u :‖z‖ ≤ 1) :
  normalChart t δ (t.sites.planeInclusion x, z) = p (x, parameterSquare.symm (quarterTurn z)) := by
 rw[fits h r (by simpa using u), normalChart, FramedSurface.attachingBoundary_eq]
 unfold scaledNormalMap
 dsimp
 rw[interpolationCoefficient_starts _ (mem_image_of_mem _ r), interpolateSquare_zero]
 rfl

lemma image_inlet :
 normalChart t δ '' (t.sites.boundary ×ˢ closedBall 0 1) = attachingImage p := by
 ext
 constructor
 · rintro ⟨⟨_, z⟩, ⟨⟨x, r, rfl⟩, d⟩, rfl⟩
   have i := mem_closedBall_zero_iff.mp d
   exact ⟨(x, _), ⟨r, mem_closedBall_zero_iff.mpr (show ‖parameterSquare.symm (quarterTurn z)‖ ≤ 1 by simpa using i)⟩,
       (chart_eq_on_inlet h r i).symm⟩
 rintro ⟨⟨x, v⟩, ⟨r, d⟩, rfl⟩
 let z := quarterTurn.symm (parameterSquare v)
 have n :‖z‖ ≤ 1 := by simpa [z] using mem_closedBall_zero_iff.mp d
 exact ⟨_, ⟨mem_image_of_mem _ r, mem_closedBall_zero_iff.mpr n⟩,
   Eq.trans (chart_eq_on_inlet h r n)
     (congrArg _ (Prod.ext rfl (show parameterSquare.symm (quarterTurn z) = v by simp[z])))⟩

lemma roots_subset_neighborhood : attachingImage p ⊆ thickenedImage t δ :=
 image_inlet h ▸ image_mono (prod_mono_left t.sites.boundary_subset_surface)

lemma normalChart_inlet (x y : SquareBoundary) {r} (u : r ∈ GeometricTopology.upperHalfInterval) :
 normalChart t δ (t.sites.planeInclusion (circleCoord (circleEquiv x)), r • circlePoint (angularReparametrization y)) = designatedDirection p x y r := by
 rw[chart_eq_on_inlet h (circleEquiv x).prop (by rw [norm_smul_of_nonneg (GeometricTopology.ExitCollar.noon_us u).1.le, norm_ring, mul_one]; exact u.2)]
 rw[nullFrameLoop_smul, GeometricTopology.TorusEmbedding.squareHomeomorph_symm_smul, circlePoint_inverseRotation, quarterTurn.apply_symm_apply]; rfl
lemma boundaryChart_inlet (x y : SquareBoundary) : boundaryChart t δ
    (t.sites.planeInclusion (circleCoord (circleEquiv x)), angularReparametrization y) = designatedDirection p x y 1 := by
 simpa [boundaryChart, normalCircle] using normalChart_inlet h x y GeometricTopology.ExitCollar.noon_one
end

lemma surface_subset_neighborhood (δ) : t.image ⊆ thickenedImage t δ := by
 rintro _ ⟨x, i, rfl⟩
 exact ⟨(x, 0), ⟨i, mem_closedBall_zero_iff.mpr (by simp)⟩,
          congrArg t.chart (scaledNormalMap_zero ..)⟩

lemma no_image {δ} (w : RegularChart t δ) : Disjoint (lateralSurface t δ) t.image := by
 rw [disjoint_left]
 rintro _ ⟨x, d, rfl⟩ ⟨u, q, j⟩
 have e := w.injOn_normalChart (show (u, 0) ∈ _ from ⟨q, mem_closedBall_zero_iff.mpr (by simp)⟩)
     (normalCircle_sub _ d) ((congrArg t.chart (scaledNormalMap_zero ..)).trans j)
 have z := congrArg Norm.norm (show circlePoint x.2 = 0 from congrArg Prod.snd e.symm)
 simp at z

end DifferentialTopology.Handles.TowerModel

end

end

end OAI

import OAI.Geometry.DiskEmbedding.AttachingCharts
import OAI.Geometry.DiskEmbedding.ExitCollars

/-!
Cut collars out of a thickened stage and choose widths that keep the thickened exit curves disjoint
from its interior.
-/

/-! Normal coordinates for the thickening. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open DiskEmbedding
open OAI.Topology.Cell (SquareCircle Plane)
open OAI.Topology (CompactGraph)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

def quarterTurn : Topology.Cell.Plane≃ₜTopology.Cell.Plane where
 toFun z := (-z.2, z.1)
 invFun z := (z.2, -z.1)
 left_inv _ := (Prod.ext rfl (neg_neg _))
 right_inv _ := (Prod.ext (neg_neg _) rfl)
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop

@[simp] lemma norm_quarterTurn(z) : ‖GropeThickening.quarterTurn z‖ = ‖z‖ := by
  simp [GropeThickening.quarterTurn, Prod.norm_def, max_comm]

@[simp] lemma norm_inverse_quarterTurn(z) : ‖GropeThickening.quarterTurn.symm z‖ = ‖z‖ := by
 simpa using (norm_quarterTurn (GropeThickening.quarterTurn.symm z)).symm

lemma quarterTurn_smul(r : ℝ) (z) :
    GropeThickening.quarterTurn (r•z) = r•GropeThickening.quarterTurn z :=
 Prod.ext (by change -(r•z.2) = r•(-z.2); rw [smul_neg]) rfl

def angularCoords : CircleHomeo :=
  (squareSphereHomeo.trans (GropeThickening.quarterTurn.symm.subtype fun t =>
  (mem_sphere_zero_iff_norm).trans (by simp))).trans squareSphereHomeo.symm

lemma angularCoords_paramLoop(x) :
    circleVec (angularCoords x) = GropeThickening.quarterTurn.symm (circleVec x) := rfl

abbrev squareChart := complexToSquare

abbrev complexCoords := Complex.equivRealProdCLM.symm

def interpolateCoords (r : ℝ) (z : Topology.Cell.Plane) : ℂ :=
  let u := GropeThickening.quarterTurn z
  (1-r)•squareChart.symm u+r•GropeThickening.complexCoords u

@[fun_prop] lemma continuous_interpolateCoords : Continuous (uncurry interpolateCoords) := by
  unfold uncurry interpolateCoords;fun_prop

lemma interpolateCoords_smul (r : ℝ) (t : ℝ) (z) :
    interpolateCoords r (t•z) = t•interpolateCoords r z := by
 simp only [interpolateCoords, quarterTurn_smul, squareChart, complexToSquare_symm_smul, map_smul,
     smul_add]
 rw [smul_comm t, smul_comm t]

@[simp] lemma interpolateCoords_zero (r) : interpolateCoords r 0 = 0 := by
  simpa using interpolateCoords_smul r 0 0

lemma interpolateCoords_start (z) :
    interpolateCoords 0 z = squareChart.symm (GropeThickening.quarterTurn z) := by
  simp [interpolateCoords]

lemma interpolateCoords_end (z) :
    interpolateCoords 1 z = GropeThickening.complexCoords (GropeThickening.quarterTurn z) := by
  simp [interpolateCoords]

lemma interpolateCoords_on_circle x :
    interpolateCoords 1 (circleVec x) = AttachingCharts.quarterTurn x := by
  rw [interpolateCoords_end];rfl

lemma interpolateCoords_factor {r : ℝ} (h : r ∈ Icc 0 1) (z : Topology.Cell.Plane) :
   ∃t : ℝ, 0 < t ∧ interpolateCoords r z = t • GropeThickening.complexCoords
     (GropeThickening.quarterTurn z) := by
 by_cases n : z = 0
 · subst z;exact ⟨1, zero_lt_one, by simp [interpolateCoords_zero, show GropeThickening.quarterTurn 0 = 0 by simp [GropeThickening.quarterTurn]]⟩
 let a :=
   ‖GropeThickening.quarterTurn z‖/‖GropeThickening.complexCoords (GropeThickening.quarterTurn z)‖
 have p:0<‖GropeThickening.quarterTurn z‖:= by simp [n]
 have k : 0 < ‖GropeThickening.complexCoords (GropeThickening.quarterTurn z)‖ := norm_pos_iff.mpr
    ((EmbeddingLike.map_ne_zero_iff (f := GropeThickening.complexCoords)).mpr (norm_pos_iff.mp p))
 have u : 0 < a := div_pos p k
 obtain ⟨l, d⟩ := h
 refine ⟨(1-r)*a+r, ?_, Eq.symm (show _ = _ by rw[add_smul, mul_smul];rfl)⟩
 rcases l.eq_or_lt with b|b
 · rw[← b];simpa
 exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr d) u.le) b

lemma interpolateCoords_inj {r} (h : r ∈ Icc 0 1) : Injective (interpolateCoords r) := by
 have c {x y}(v : (interpolateCoords r) x = interpolateCoords r y) (n : x ≠ 0) : x = y := by
    obtain ⟨u, d, k⟩ := interpolateCoords_factor h x
    obtain ⟨t, b, j⟩ := interpolateCoords_factor h y
    have e : u•x = t•y := by
      apply GropeThickening.quarterTurn.injective; apply GropeThickening.complexCoords.injective
      rw [quarterTurn_smul, quarterTurn_smul, map_smul, map_smul, ← k, ← j, v]

    have w : interpolateCoords r x ≠ 0 := by
      rw[k]
      exact smul_ne_zero d.ne' ((EmbeddingLike.map_ne_zero_iff
            (f := GropeThickening.complexCoords)).mpr
          (norm_pos_iff.mp (by simp [n])))
    have z : u = t := by
      apply smul_left_injective ℝ w
      exact (interpolateCoords_smul r u x).symm.trans ((congrArg _ e).trans
          ((interpolateCoords_smul r t y).trans (congrArg _ v.symm)))
    exact smul_right_injective _ d.ne' (e.trans ((congrArg (·•y) z).symm))
 intro x y m
 rcases eq_or_ne x 0 with rfl|n
 · rcases eq_or_ne y 0 with rfl|n
   · rfl
   exact (c m.symm n).symm
 exact c m n

lemma exists_cutoff (C : PuncturedDisk) :
    ∃m : C.Surface→ℝ, Continuous m ∧ (∀a, m a ∈ Icc 0 1) ∧ EqOn m 0 C.boundary ∧
      EqOn m 1 C.torusRegion := by
 have r : Disjoint C.boundary C.torusRegion := disjoint_left.mpr fun _ u v => by
   obtain ⟨_, p, _, w, rfl⟩ := mem_iUnion₂.mp v
   exact C.torusChart_Boundary p (puncturedTorus_sub w) u
 obtain ⟨f, a, b, c⟩ :=
   exists_continuous_zero_one_of_isClosed C.isCompact_boundary.isClosed
     C.isCompact_torusRegion.isClosed r
 exact ⟨_, f.2, c, a, b⟩

abbrev cutoff (C : PuncturedDisk) := (exists_cutoff C).choose

@[fun_prop] lemma cutoff_cont (C : PuncturedDisk) : Continuous (cutoff C) :=
  (exists_cutoff C).choose_spec.1

lemma cutoff_mem (C) (a) : cutoff C a ∈ Icc 0 1 := (exists_cutoff C).choose_spec.2.1 _

lemma cutoff_zero (C) {a} (h : a ∈ C.boundary) : cutoff C a = 0 :=
  (exists_cutoff C).choose_spec.2.2.1 h

lemma cutoff_one (C) {a} (h : a ∈ C.torusRegion) : cutoff C a = 1 :=
  (exists_cutoff C).choose_spec.2.2.2 h

variable (t : FramedSurface)

def thicken (C : PuncturedDisk) (δ : ℝ) (u : C.Surface×Topology.Cell.Plane) : C.Surface × ℂ :=
  (u.1, δ • interpolateCoords (cutoff C u.1) u.2)

def thickEmbedding (δ : ℝ) : t.base.Surface×Topology.Cell.Plane→ComplexPlanePair :=
  t.chart ∘ thicken t.base δ

lemma exists_chartDomain (t : FramedSurface) :
    ∃V, IsOpen V ∧ t.base.zeroSection ⊆ V ∧ InjectiveRegularOn t.chart V := by
 obtain ⟨e, k, u, r⟩ := t.regular.exists_regularChart t.base.isCompact_zeroSection
 exact ⟨e.source, e.open_source, k, r ▸ u⟩

abbrev chartDomain := (exists_chartDomain t).choose

lemma regular_chart : InjectiveRegularOn t.chart (chartDomain t) :=
  (exists_chartDomain t).choose_spec.2.2

lemma zeroSection_subset : t.base.zeroSection ⊆ chartDomain t :=
  (exists_chartDomain t).choose_spec.2.1

lemma isOpen_chartDomain : IsOpen (chartDomain t) := (exists_chartDomain t).choose_spec.1

abbrev thickSurface(C : PuncturedDisk) := C.surfaceRegion×ˢ closedBall (0 : Topology.Cell.Plane) 1

lemma isCompact_criticalBand(C : PuncturedDisk) : IsCompact (thickSurface C) :=
  C.isCompact_region.prod (isCompact_closedBall ..)

structure AdmissibleWidth (t : FramedSurface) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt_one : δ < 1
  mapsTo : MapsTo (thicken t.base δ) (thickSurface t.base) (chartDomain t)

@[fun_prop] lemma cont_thicken (C : PuncturedDisk) : Continuous (uncurry (thicken C)) := by
 unfold uncurry thicken
 refine continuous_snd.fst.prodMk ?_
 exact continuous_fst.smul (continuous_interpolateCoords.comp
     ((cutoff_cont _ |>.comp (continuous_snd.fst)).prodMk continuous_snd.snd))

@[simp] lemma thicken_zero (C : PuncturedDisk) (δ) (a) : thicken C δ (a, 0) = (a, 0) := by
  simp[thicken]

lemma zero_thicken(C : PuncturedDisk) (u) : thicken C 0 u = (u.1, 0) := by simp[thicken]

lemma eventually_admissibleWidth : ∀ᶠδ in 𝓝[>] 0, AdmissibleWidth t δ := by
 have z : ∀ᶠδ in 𝓝 0, ∀b ∈ thickSurface t.base, thicken t.base δ b ∈ chartDomain t :=
  (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_criticalBand t.base)) fun b u => (cont_thicken t.base).continuousAt.eventually
    ((isOpen_chartDomain _).eventually_mem (show thicken t.base 0 b ∈ _ from (zero_thicken t.base b).symm ▸ zeroSection_subset _ ⟨u.1, rfl⟩))
 filter_upwards [z.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT zero_lt_one] with _ h d
 exact ⟨d.1, d.2, fun _ u => h _ u⟩

abbrev boundaryDomain(C : PuncturedDisk) : Set (SurfaceBundle C) := C.surfaceRegion×ˢuniv

def boundaryParam (C : PuncturedDisk) (x : SurfaceBundle C) : C.Surface×Plane :=
  (x.1, circleVec x.2)

def body (δ : ℝ) : Set ComplexPlanePair := thickEmbedding t δ '' thickSurface t.base

def boundaryMap (δ) := thickEmbedding t δ ∘ boundaryParam t.base

def surface (δ) := boundaryMap t δ '' boundaryDomain t.base

lemma isCompact_cutTorus(C : PuncturedDisk) : IsCompact (boundaryDomain C) :=
  C.isCompact_region.prod isCompact_univ

lemma boundaryParam_sub(C : PuncturedDisk) :
    MapsTo (boundaryParam C) (boundaryDomain C) (thickSurface C) := fun _ u =>
   ⟨u.1, mem_closedBall_zero_iff.mpr (norm_circleVec _).le⟩

@[fun_prop] lemma continuous_boundaryParam(C : PuncturedDisk) : Continuous (boundaryParam C) := by
  unfold boundaryParam; fun_prop

lemma boundaryParam_inj(C : PuncturedDisk) : Injective (boundaryParam C) := fun _ _ h =>
   Prod.ext (Prod.ext_iff.mp h).1 (circleVec_injective (Prod.ext_iff.mp h).2)

lemma surface_subset_body (δ) : surface t δ ⊆ body t δ := by
 rintro _ ⟨_, u, rfl⟩; exact ⟨_, boundaryParam_sub _ u, rfl⟩

namespace AdmissibleWidth
variable {t} {δ : ℝ} (w : AdmissibleWidth t δ)
include w
lemma continuousOn_embedding : ContinuousOn (thickEmbedding t δ) (thickSurface t.base) :=
 (regular_chart t).cont.comp ((cont_thicken t.base).comp
     (continuous_const.prodMk continuous_id)).continuousOn w.mapsTo

lemma injOn_embedding : InjOn (thickEmbedding t δ) (thickSurface t.base) := by
   rintro ⟨x, y⟩ u ⟨z, o⟩ v h
   obtain ⟨rfl, e⟩ : x = z ∧ _ :=
     Prod.ext_iff.mp ((regular_chart t).inj (w.mapsTo u) (w.mapsTo v) h)

   exact Prod.ext rfl (interpolateCoords_inj (cutoff_mem _ x) (smul_right_injective _ w.pos.ne' e))

lemma continuousOn_boundary : ContinuousOn (boundaryMap t δ) (boundaryDomain t.base) :=
 w.continuousOn_embedding.comp (continuous_boundaryParam _).continuousOn (boundaryParam_sub _)

lemma injOn_boundary : InjOn (boundaryMap t δ) (boundaryDomain t.base) :=
 w.injOn_embedding.comp (boundaryParam_inj _).injOn (boundaryParam_sub _)

lemma isCompact_body : IsCompact (body t δ) :=
  (isCompact_criticalBand _).image_of_continuousOn w.continuousOn_embedding

end AdmissibleWidth

/-- Agreement near the entire attaching region. -/
def FitsRoot (p : AttachingChart) (g : ComplexPlanePair→ComplexPlanePair) (δ : ℝ) : Prop :=
 (p : ComplexPlanePair→ComplexPlanePair)=ᶠ[𝓝ˢ (HandleStages.attachingRegion 1)] fun x => g
   (x.1, δ•x.2)

lemma eq_scaleNormal {p : AttachingChart} {g δ} (h : FitsRoot p g δ) {x v} (t : x ∈ unitCircleSet)
    (u : ‖v‖ ≤ 1) :
  p (x, v) = g (x, δ•v) :=
 eventually_nhdsSet_iff_forall.mp h (x, v)
  ⟨t, mem_closedBall_zero_iff.mpr u⟩ |>.self_of_nhds

section
variable {t} {p : AttachingChart} {δ : ℝ} (h : FitsRoot p t.root.chart δ)
include h

lemma chart_eq_at_root {x} (r : x ∈ unitCircleSet) {z : Topology.Cell.Plane} (u : ‖z‖ ≤ 1) :
  thickEmbedding t δ (t.base.planarChart x, z) = p (x, squareChart.symm
      (GropeThickening.quarterTurn z)) := by
 rw[eq_scaleNormal h r (by simpa using u), thickEmbedding, FramedSurface.root_eq]
 unfold thicken
 dsimp
 rw[cutoff_zero _ (mem_image_of_mem _ r), interpolateCoords_start]
 rfl

lemma boundary_image :
 thickEmbedding t δ '' (t.base.boundary ×ˢ closedBall 0 1) = attachingImage p := by
 ext
 constructor
 · rintro ⟨⟨_, z⟩, ⟨⟨x, r, rfl⟩, d⟩, rfl⟩
   have i := mem_closedBall_zero_iff.mp d
   exact ⟨(x, _), ⟨r, mem_closedBall_zero_iff.mpr (show ‖squareChart.symm
           (GropeThickening.quarterTurn z)‖ ≤ 1 by simpa using i)⟩,
       (chart_eq_at_root h r i).symm⟩
 rintro ⟨⟨x, v⟩, ⟨r, d⟩, rfl⟩
 let z := GropeThickening.quarterTurn.symm (squareChart v)
 have n:‖z‖≤1:=by simpa [z] using mem_closedBall_zero_iff.mp d
 exact ⟨_, ⟨mem_image_of_mem _ r, mem_closedBall_zero_iff.mpr n⟩,
   Eq.trans (chart_eq_at_root h r n)
     (congrArg _ (Prod.ext rfl (show squareChart.symm (GropeThickening.quarterTurn z)=v by simp[z])))⟩

lemma roots_subset : attachingImage p ⊆ body t δ :=
 boundary_image h ▸ image_mono (prod_mono_left t.base.Boundary_F)

lemma root_param(x y : Topology.Cell.SquareCircle) {r} (u : r ∈ outerHalf) :
 thickEmbedding t δ (t.base.planarChart (circleVal (squareCircleHomeo x)),
     r•circleVec (angularCoords y)) = torusPoint p x y r := by
 rw[chart_eq_at_root h (squareCircleHomeo x).prop (by rw [norm_smul_of_nonneg (RecessedStage.outerHalf_subset u).1.le, norm_circleVec, mul_one];exact u.2)]
 rw[quarterTurn_smul, complexToSquare_symm_smul, angularCoords_paramLoop, GropeThickening.quarterTurn.apply_symm_apply]; rfl

lemma moveSheets_root(x y : Topology.Cell.SquareCircle) :
    boundaryMap t δ (t.base.planarChart (circleVal (squareCircleHomeo x)), angularCoords y) =
      torusPoint p x y 1 := by
 simpa [boundaryMap, boundaryParam] using root_param h x y RecessedStage.one_mem_outerHalf

end

lemma support_subset (δ) : t.support ⊆ body t δ := by
 rintro _ ⟨x, i, rfl⟩
 exact ⟨(x, 0), ⟨i, mem_closedBall_zero_iff.mpr (by simp)⟩,
          congrArg t.chart (thicken_zero ..)⟩

lemma disjoint_surface_support {δ} (w : AdmissibleWidth t δ) :
    Disjoint (surface t δ) t.support := by
 rw [disjoint_left]
 rintro _ ⟨x, d, rfl⟩ ⟨u, q, j⟩
 have e := w.injOn_embedding (show (u, 0) ∈ _ from ⟨q, mem_closedBall_zero_iff.mpr (by simp)⟩)
     (boundaryParam_sub _ d) ((congrArg t.chart (thicken_zero ..)).trans j)
 have z := congrArg Norm.norm (show circleVec x.2 = 0 from congrArg Prod.snd e.symm)
 simp at z

end

end OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

/-! Assemble the cuts of individual stages. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open DiskEmbedding
open OAI.Topology.Cell (SquareCircle Plane)
open OAI.Topology (CompactGraph)
open DiskEmbedding.Replication
open DiskEmbedding.HandleStages
open DiskEmbedding.TowerReduction (AdmitsFolds HasPlugs Stage attachingImage)
open DiskEmbedding.AttachingCharts
open scoped ContDiff

variable {δ ρ : ℝ}
variable (t : FramedSurface)

abbrev twistFamily : ExitTwists t.base := fun p r => t.twist (p, r)

abbrev exitChart (δ : ℝ) (i : t.AxisIndex) : ComplexPlanePair→ComplexPlanePair :=
  fun z => (t.exit i).chart ((1-δ)•z.1, z.2)

variable (s : ValidRadii δ ρ)

lemma exitChart_slit (d : δ < 1) (i : t.AxisIndex) (x : Topology.Cell.SquareCircle) (z : ℂ)
    (u : ‖z‖ ≤ 1) :
  boundaryMap t δ (exitCoord s (twistFamily t) i x z) =
     exitChart t δ i ((squareCircleHomeo x).val, ρ•z) := by
 let g := exitCoord s (twistFamily t) i x z
 let V := rotation (t.twist i (squareCircleHomeo x)) z
 obtain ⟨q, f⟩ :=
   scaled_inner_apply s i.2 x ((norm_rotation (t.twist i (squareCircleHomeo x)) z).trans_le u)
 have w : g.1 = t.base.torusChart i.1 (i.2.permute (squareCircleHomeo x, circleParam (ρ*V.re))) :=
   congrArg (t.base.torusChart _) q
 have e :
     δ•interpolateCoords (cutoff t.base g.1) (circleVec g.2) = complexMk (i.2.signed δ)
       (ρ*V.im) := by
   rw[cutoff_one _ (mem_surface s (twistFamily t) u i x), interpolateCoords_on_circle]
   exact f

 apply congrArg t.chart
 change (_, _) = _
 have m : 0 < 1-δ := sub_pos.mpr d
 have L := norm_smul_of_nonneg m.le (circleVal (squareCircleHomeo x))

 change (g.1, δ•interpolateCoords (cutoff t.base g.1) (circleVec g.2)) = t.base.exitChart _ _
   (t.twist i) ((1-δ)•((squareCircleHomeo x : DifferentialTopology.UnitCircle) : ℂ), ρ•z)
 rw[e, w]
 simp only [V, PuncturedDisk.exitChart, comp_apply, twistNormal, direction_smul m, map_smul,
     TorusAxis.collarChart,
     Complex.smul_re, Complex.smul_im, smul_eq_mul, Prod.map_apply, id_eq,
     norm_smul_of_nonneg m.le (squareCircleHomeo x : DifferentialTopology.UnitCircle).val]
 erw [direction_at (squareCircleHomeo x)]
 simp

structure BoundaryCharts (t : FramedSurface) (p : AttachingChart) (s : ValidRadii δ ρ)
    (f : t.AxisIndex→AttachingChart) where
  admissible : AdmissibleWidth t δ
  rootFit : FitsRoot p t.root.chart δ
  exitFit i : FitsRoot (f i) (exitChart t δ i) ρ

variable {t} {p : AttachingChart} {s} {f : t.AxisIndex→AttachingChart}

abbrev modelCut(t : FramedSurface) (s : ValidRadii δ ρ) :=
  assembledBoundary s (twistFamily t) angularCoords

namespace BoundaryCharts
variable (c : BoundaryCharts t p s f)

lemma mem_boundaryDomain(x i z) (d : ‖z‖ ≤ 1) :
    exitCoord s (twistFamily t) i x z ∈ boundaryDomain t.base := ⟨Or.inr (mem_surface _ _ d _ _),
        trivial⟩

include c in
lemma boundary_eq (i x z) (d : ‖z‖ ≤ 1) :
   f i (circleVal (squareCircleHomeo x), z) = boundaryMap t δ
     (exitCoord s (twistFamily t) i x z) := by
  rw[eq_scaleNormal (c.exitFit i) (squareCircleHomeo x).prop d,
      exitChart_slit _ s c.admissible.lt_one i x z d]

lemma exists_root_coords {i : t.AxisIndex} {v} (d : v ∈ attachingImage (f i)) :
    ∃x z,‖z‖ ≤ 1 ∧ v = f i (circleVal (squareCircleHomeo x), z) := by
   obtain ⟨⟨w, z⟩, ⟨b, g⟩, rfl⟩ := d
   exact ⟨squareCircleHomeo.symm ⟨_, b⟩, z, mem_closedBall_zero_iff.mp
       g, by rw[squareCircleHomeo.apply_symm_apply]⟩
include c
lemma roots_subset_surface (i) : attachingImage (f i) ⊆ surface t δ := by
   intro y d
   obtain ⟨x, z, g, rfl⟩ := exists_root_coords d
   exact ⟨_, mem_boundaryDomain x i _ g, (c.boundary_eq i x z g).symm⟩

lemma disjoint_root_exit (i) : Disjoint (attachingImage p) (attachingImage (f i)) := by
 rw [←boundary_image c.rootFit, disjoint_left]
 rintro _ ⟨y, d, rfl⟩ m
 obtain ⟨x, z, g, e⟩ := exists_root_coords m
 obtain v := c.admissible.injOn_embedding
    (show y ∈ _ from ⟨t.base.Boundary_F d.1, d.2⟩)
    (boundaryParam_sub _ (mem_boundaryDomain _ _ _ g)) (e.trans (c.boundary_eq i x z g))
 exact outside_base s _ g ⟨image_mono t.base.planarRegion_side (congrArg Prod.fst v ▸ d.1), trivial⟩

lemma disjoint_exit_roots : Pairwise (Disjoint on attachingImage ∘ f) := by
  intro i j n
  rw[onFun, disjoint_left]
  intro _ d e
  obtain ⟨x, z, g, rfl⟩ := exists_root_coords d
  obtain ⟨u, y, b, h⟩ := exists_root_coords e
  rw[c.boundary_eq _ _ _ g, c.boundary_eq _ _ _ b] at h
  exact n (exitCoord_unique s _ g b (c.admissible.injOn_boundary (mem_boundaryDomain _ _ _ g)
        (mem_boundaryDomain _ _ _ b) h)).1

omit c

lemma at_boundaryInclusion (x y) :
   (modelCut t s).outer x y ∈ (modelCut t s).carrier :=
   base_subset s (twistFamily t) angularCoords ⟨⟨_, t.base.planarRegion_side
         (squareCircleHomeo x).prop, rfl⟩, trivial⟩

lemma exit_mem_boundary (x y i) :
   (modelCut t s).inner i x y ∈ (modelCut t s).carrier := by
   have j : ‖circleVal (squareCircleHomeo y)‖ = 1 := norm_circleVal _
   refine ⟨mem_boundaryDomain _ _ _ j.le, fun g => ?_⟩
   obtain ⟨k, w, z, d, e⟩ := mem_iUnion.mp g

   exact d.ne ((exitCoord_unique s _ d.le j.le e).2.2 ▸ j)

lemma modelCut_sub : (modelCut t s).carrier ⊆ boundaryDomain t.base := sdiff_subset

end BoundaryCharts

abbrev exitLocus (t : FramedSurface) (s : ValidRadii δ ρ) :=
  boundaryMap t δ '' (modelCut t s).carrier

def UntwistedAxes (t : FramedSurface) (u : Prop) : Prop :=
  ∀i : t.AxisIndex, (i.2 = TorusAxis.second ∨ u)→ t.twist i = 1

theorem exists_axis_framing {u : Prop} (d : UntwistedAxes t u) :
   HasTorusModels (modelCut t s) u := hasTorusModels s (twistFamily t)
    (fun _ => d (_, TorusAxis.second) (Or.inl rfl))
    (fun p => continuous_iff_continuousAt.mpr fun x =>
       (t.smooth_twists _ p.prop TorusAxis.first x).cont)
     u (fun w p=> d (p,TorusAxis.first) (Or.inr w)) _

def cut {u : Prop} (c : BoundaryCharts t p s f) (d : UntwistedAxes t u) : Stage p t.AxisIndex where
   carrier := body t δ
   exit := f
   compact := c.admissible.isCompact_body
   side := exitLocus t s
   side_subset := (image_mono BoundaryCharts.modelCut_sub).trans (surface_subset_body t δ)
   compact_side := by
     obtain ⟨C, l, -⟩ := (exists_axis_framing (s := s) d).model
     exact l.exists_graph.choose.ran_compact.image_of_continuousOn
       (c.admissible.continuousOn_boundary.mono BoundaryCharts.modelCut_sub)
   attaching_subset := roots_subset c.rootFit
   exit_subset i := (c.roots_subset_surface i).trans (surface_subset_body ..)
   disjoint_attaching := c.disjoint_root_exit
   disjoint_exits := c.disjoint_exit_roots

def normalPolar (C : PuncturedDisk) (v : SurfaceBundle C×ℝ) : C.Surface×Plane :=
  (v.1.1, v.2•circleVec v.1.2)

lemma normalPolar_cont(C : PuncturedDisk) : Continuous (normalPolar C) := by
  unfold normalPolar;fun_prop

lemma normalPolar_mem(C : PuncturedDisk) :
    MapsTo (normalPolar C) (boundaryDomain C×ˢouterHalf) (thickSurface C) := fun _ u =>
    ⟨u.1.1, mem_closedBall_zero_iff.mpr (by
     dsimp[normalPolar];rw[norm_smul_of_nonneg (RecessedStage.outerHalf_subset u.2).1.le, norm_circleVec, mul_one]
     exact u.2.2)⟩

lemma normalPolar_inj(C : PuncturedDisk) : InjOn (normalPolar C) (boundaryDomain C×ˢouterHalf) := by
 rintro ⟨⟨x, y⟩, m⟩ a ⟨⟨_, v⟩, r⟩ d h
 obtain ⟨rfl, e⟩ : x = _ ∧ m•circleVec y = r•circleVec v := Prod.ext_iff.mp h
 have j := (RecessedStage.outerHalf_subset a.2).1
 have L := congrArg Norm.norm e
 rw[norm_smul_of_nonneg j.le, norm_smul_of_nonneg (RecessedStage.outerHalf_subset d.2).1.le,
     norm_circleVec, norm_circleVec, mul_one, mul_one] at L
 obtain rfl : m = r := L
 obtain rfl := circleVec_injective (smul_right_injective _ j.ne' e)
 rfl

@[simp] lemma normalPolar_one (C : PuncturedDisk) (x : SurfaceBundle C) :
    normalPolar C (x, 1) = boundaryParam C x := by
  simp[normalPolar, boundaryParam]

namespace AdmissibleWidth
variable (w : AdmissibleWidth t δ)

def boundaryEquiv : Topology.CompactGraph (surface t δ) (boundaryDomain t.base) :=
  (Topology.CompactGraph.ofContinuousOn (isCompact_cutTorus _) (boundaryMap t δ)
      w.continuousOn_boundary rfl w.injOn_boundary).symm

lemma right_inv {v} (h : v ∈ surface t δ) : boundaryMap t δ (w.boundaryEquiv.ambientFun v) = v :=
by obtain ⟨_,u,eq,y⟩:=w.boundaryEquiv.rel_ambientFun h
   cases eq;exact y
lemma left_inv {x} (h : x ∈ boundaryDomain t.base) :
    w.boundaryEquiv.ambientFun (boundaryMap t δ x) = x :=
 w.boundaryEquiv.ambientFun_eq ⟨_, h, rfl, rfl⟩

abbrev boundarySlice (_ : AdmissibleWidth t δ) := surface t δ ×ˢouterHalf

def boundaryFlow := thickEmbedding t δ ∘ normalPolar t.base ∘ Prod.map w.boundaryEquiv.ambientFun id

lemma mapsTo_thickSurface : MapsTo (normalPolar t.base ∘ Prod.map w.boundaryEquiv.ambientFun id)
    w.boundarySlice (thickSurface t.base) :=
     (normalPolar_mem _).comp (w.boundaryEquiv.mapsTo.prodMap (mapsTo_id _))

lemma continuousOn_flow : ContinuousOn w.boundaryFlow w.boundarySlice :=
 w.continuousOn_embedding.comp ((normalPolar_cont _).comp_continuousOn
   (w.boundaryEquiv.continuousOn.prodMap continuous_id.continuousOn)) w.mapsTo_thickSurface

lemma injOn_flow : InjOn w.boundaryFlow w.boundarySlice :=
   w.injOn_embedding.comp ((normalPolar_inj _).comp (w.boundaryEquiv.injOn.prodMap (injOn_id _))
       (w.boundaryEquiv.mapsTo.prodMap (mapsTo_id _))) w.mapsTo_thickSurface

lemma flow_mapsTo : MapsTo w.boundaryFlow w.boundarySlice (body t δ) :=
  (mapsTo_image ..).comp w.mapsTo_thickSurface

lemma flow_fixes_surface v (g : v ∈ surface t δ) : w.boundaryFlow (v, 1) = v := by
 change thickEmbedding t δ (normalPolar t.base (_, 1)) = v
 rw[normalPolar_one]
 exact w.right_inv g

lemma boundary_time_eq_one (v) (g : v ∈ w.boundarySlice) (d : w.boundaryFlow v ∈ surface t δ) :
    v.2 = 1 := by
  obtain ⟨x, u, e⟩ := d
  have h := w.injOn_embedding (normalPolar_mem _ ⟨u, RecessedStage.one_mem_outerHalf⟩)
      (w.mapsTo_thickSurface g)
      (show thickEmbedding t δ (normalPolar _ (x, 1)) = _ from by rw[normalPolar_one]; exact e)
  exact (congrArg Prod.snd
     (normalPolar_inj _ ⟨u, RecessedStage.one_mem_outerHalf⟩ ⟨w.boundaryEquiv.mapsTo g.1, g.2⟩ h)).symm

lemma flow_at_root(h : FitsRoot p t.root.chart δ) (x y r) (u : r ∈ outerHalf) :
  w.boundaryFlow (torusPoint p x y 1, r) = torusPoint p x y r := by
 rw [←moveSheets_root h]
 have a :
     (t.base.planarChart (circleVal (squareCircleHomeo x)), angularCoords y) ∈
       boundaryDomain t.base :=
    ⟨t.base.Boundary_F (mem_image_of_mem _ (squareCircleHomeo x).prop), mem_univ _⟩
 unfold boundaryFlow;rw[comp_apply, comp_apply, Prod.map_apply, w.left_inv a]
 exact root_param h _ _ u

lemma root_preimage (h : FitsRoot p t.root.chart δ) (v) (g : v ∈ w.boundarySlice)
    (d : w.boundaryFlow v ∈ attachingImage p) :
     ∃ x y : Topology.Cell.SquareCircle, v.1 = torusPoint p x y 1 := by
 rw[←boundary_image h] at d
 obtain ⟨z, t', e⟩ := d
 have l : z = normalPolar _ _ := w.injOn_embedding
    (prod_mono_left t.base.Boundary_F t') (w.mapsTo_thickSurface g) e
 obtain ⟨a, r, u⟩ := (congrArg Prod.fst l ▸ t'.1 :
      (w.boundaryEquiv.ambientFun v.1).1 ∈ t.base.boundary)

 refine ⟨squareCircleHomeo.symm ⟨a, r⟩, angularCoords.symm (w.boundaryEquiv.ambientFun v.1).2, ?_⟩
 rw[← moveSheets_root h, squareCircleHomeo.apply_symm_apply, angularCoords.apply_symm_apply]
 refine (Eq.trans (congrArg _ ?_) (w.right_inv g.1)).symm
 exact Prod.ext u rfl

end AdmissibleWidth

namespace BoundaryCharts

variable (c : BoundaryCharts t p s f)
include c

lemma disjoint_cap (i) : Disjoint ((f i) '' openAttachingRegion) (exitLocus t s) := by
 rw [disjoint_left]
 rintro _ ⟨⟨u, v⟩, ⟨r, d⟩, rfl⟩ ⟨w, b, e⟩
 let x := squareCircleHomeo.symm ⟨_, r⟩
 have v' : ‖v‖ < 1 := mem_ball_zero_iff.mp d
 have j : f i (u, v) = boundaryMap t δ (exitCoord s (twistFamily t) i x v) :=
    by simpa [x] using c.boundary_eq i x v v'.le
 exact b.2 (mem_iUnion.mpr ⟨i, x, v, v',
    (c.admissible.injOn_boundary b.1 (mem_boundaryDomain _ _ _ v'.le) (e.trans j)).symm⟩)

lemma emits {u} (d : UntwistedAxes t u) :
   (∃C, (cut c d).AdmitsModel C ∧ (u→HasPlugs C)) ∧ (u→AdmitsFolds (cut c d)) := by
 let a := cut c d
 let r : RecessedStage a :=
  ⟨surface t δ, image_mono modelCut_sub, c.roots_subset_surface, c.disjoint_cap,
    c.admissible.boundaryFlow, c.admissible.continuousOn_flow, c.admissible.injOn_flow, c.admissible.flow_mapsTo, c.admissible.flow_fixes_surface,
    fun i x h k => c.admissible.boundary_time_eq_one x h (c.roots_subset_surface _ k),
    c.admissible.flow_at_root c.rootFit, c.admissible.root_preimage c.rootFit⟩
 refine r.models_of_marking ?_
 let D := (exists_axis_framing (s := s) d)
 obtain ⟨_, q, -⟩ := D.model
 let b : Topology.CompactGraph (modelCut t s).carrier a.side :=
   Topology.CompactGraph.ofContinuousOn q.exists_graph.choose.ran_compact _
     (c.admissible.continuousOn_boundary.mono modelCut_sub) rfl (c.admissible.injOn_boundary.mono modelCut_sub)
 refine HasTorusModels.transfer b ?_ ?_ D
 · exact fun x y => ⟨_, at_boundaryInclusion .., rfl, moveSheets_root c.rootFit x y⟩
 intro i x y
 refine ⟨_, exit_mem_boundary .., rfl, ?_⟩
 have j : ‖(squareCircleHomeo y).val‖ ≤ 1 := (norm_circleVal _).le
 change _ = f i (circleVal .., (1 : ℝ) • circleVal (squareCircleHomeo y))
 rw[one_smul]
 exact (c.boundary_eq i x _ j).symm

abbrev exitLoop(t : FramedSurface) (δ i) := exitChart t δ i '' rootCircle

lemma exit_subset_cap (i) : exitLoop t δ i ⊆ (f i) '' openAttachingRegion := by
 rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
 exact ⟨(v.val, 0), ⟨v.prop, mem_ball_zero_iff.mpr (by simp)⟩,
    (eq_scaleNormal (c.exitFit i) v.prop (by simp : ‖(0 : ℂ)‖ ≤ 1)).trans (congrArg _ (Prod.ext rfl
      (smul_zero ..)))⟩

lemma exitLoop_subset(i) : exitLoop t δ i ⊆ attachingImage (f i) :=
   (c.exit_subset_cap i).trans (image_mono openAttachingRegion_subset)

lemma mem_exitLoop {i j} {x} (b : x ∈ attachingImage (f i)) (t' : x ∈ exitLoop t δ j) :
    x ∈ exitLoop t δ i := by
 obtain rfl : i = j :=
   Classical.byContradiction fun n => disjoint_left.mp (c.disjoint_exit_roots n) b
     (c.exitLoop_subset _ t')
 exact t'

end BoundaryCharts

end

end OAI.Geometry.DifferentialTopology.Surgery.GropeThickening

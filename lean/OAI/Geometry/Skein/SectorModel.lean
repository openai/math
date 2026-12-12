import OAI.Geometry.Skein.FramedTurns

/-!
Taking the product with a circle carries the local tangle and its conormals into the sector chart.
-/

namespace OAI.Geometry.Skein.SectorModel

open TopologicalSpace Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut EulerShift
noncomputable section

open Real Complex Metric ContinuousLinearMap Reframing OAI.Topology.AlexanderSpanier
namespace ProductSurface
section
open Sector.Meridian
variable {X : Type}[TopologicalSpace X][CompactSpace X][MetrizableSpace X] (h : HasEuler X 0)

abbrev cylinder (V : Set Circle) : Set (Circle×X) := V ×ˢ univ
include h
lemma euler_arcCylinder (U : Arc) : HasEuler (cylinder (X := X) U.closedArc) 0 := by
 let I := U.extent; let K := cylinder (X := X) U.closedArc; let f (p : X × (↥I)) : Circle×X := (Circle.exp p.2.val, p.1)
 have e:Continuous f:= by unfold f; fun_prop
 have i : Injective f :=
   fun x y w => Prod.ext (congrArg Prod.snd w) (Subtype.ext (U.injOn_exp x.2.prop y.2.prop
         (congrArg Prod.fst w)))
 let : ContractibleSpace (↥I) :=
   (convex_Icc U.lo U.hi).contractibleSpace (nonempty_Icc.mpr U.pos.le)
 let S := fun i => LinearEquiv.ofBijective _ (bijective_fst ℚ (Y:=↥I) X i)
 have p : HasEuler (X × (↥I)) 0 :=
   ⟨Complex.FiniteCohomology.of_equiv (fun i => (S i).symm) h.1,
       (Complex.euler_equiv (fun i => (S i).symm)).trans h.2⟩
 rw [show cylinder (X := X) U.closedArc = range f from ?_]; exact hasEuler_range (e.isClosedEmbedding i).isEmbedding p
 ext x; constructor
 · rintro ⟨⟨v, g, m⟩, _⟩; exact ⟨(x.2, ⟨v, g⟩), Prod.ext m rfl⟩
 rintro ⟨t, rfl⟩; exact ⟨mem_image_of_mem _ t.2.prop, trivial⟩

lemma euler_circleProd : HasEuler (Circle×X) 0 := by
 let U : Arc := ⟨0, π, Real.pi_pos, by linarith [Real.pi_pos]⟩
 let T := cylinder (X := X) U.closedArc; let K := cylinder (X := X) U.complement.closedArc
 let F (x : Circle) := cylinder (X := X) {x}; have a : T∪K = univ := eq_univ_of_forall (fun x => (U.completes_complement.mem_closed_union x.1).elim (fun p => Or.inl ⟨p, trivial⟩) (fun p => Or.inr ⟨p, trivial⟩))
 have v : F U.endL ∪ F U.endR = T∩ K := by
   ext x; constructor
   · rintro (h|h); exacts [⟨⟨h.1.symm ▸ U.endL_mem_closedArc,trivial⟩,h.1.symm ▸ (U.completes_complement.closes ▸ U.complement.endR_mem_closedArc),trivial⟩,⟨⟨h.1.symm ▸ U.endR_mem_closedArc,trivial⟩,h.1.symm ▸ (U.completes_complement.ends_meet ▸ U.complement.endL_mem_closedArc),trivial⟩]
   intro h; exact (U.eq_endpoint h.1.1 (U.completes_complement.not_mem_left h.1.1 h.2.1)).elim (fun p => Or.inl ⟨p, trivial⟩) (fun p => Or.inr ⟨p, trivial⟩)
 have e : Disjoint (F U.endL) (F U.endR) :=
   Set.disjoint_left.mpr (fun x l r => U.endL_ne_endR ((show x.1 = _ from l.1).symm.trans r.1))
 have C (x) : HasEuler (F x) 0 := by
   let g (u : X) := (x, u); rw [show F x = range g from ?_]; exact hasEuler_range ((continuous_const.prodMk continuous_id).isClosedEmbedding (show Injective g from fun a b p => congrArg Prod.snd p)).isEmbedding h
   ext p; constructor; · intro h; exact ⟨p.2, Prod.ext (show p.1 = x from h.1).symm rfl⟩
   rintro ⟨p, rfl⟩; exact ⟨rfl, trivial⟩
 have u :=
   hasEuler_union (U.isCompact_closedArc.prod isCompact_univ)
     (U.complement.isCompact_closedArc.prod isCompact_univ) (euler_arcCylinder h U)
     (euler_arcCylinder h U.complement) (v ▸ hasEuler_disjoint_union
       (isCompact_singleton.prod isCompact_univ) (isCompact_singleton.prod isCompact_univ) (C _)
       (C _) e)
 change HasEuler (T∪K : Set (Circle×X)) _ at u; rw [a] at u; exact hasEuler_homeomorph (Homeomorph.Set.univ _) (by simpa using u)

end
open Tangle
variable (χ : Bool)

abbrev radius : ℝ := 99/100

abbrev openBox : Set Ambient := Ioo (-2) 2 ×ˢ ball (0 : ℂ) radius

lemma isOpen_box : IsOpen openBox := isOpen_Ioo.prod isOpen_ball

end ProductSurface

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut
noncomputable section

open Real Complex Metric ContinuousLinearMap Reframing NormalFraming
open Sector
open _root_.OAI.Geometry.Skein.TubePlacement (complexCoords)
open scoped NormalFraming.PolarTube
namespace Rotation

local notation "Π" => PolarTube.Tube
local notation "Ω" => PolarTube.Model
private abbrev ProductModel := (Euclidean 1 × SliceModel 1)

private def prodChart (c : Manifold.SmoothPartialEquiv (Euclidean 1) (Euclidean 1) Circle
      (Euclidean 1)) (d1 : Manifold.SmoothPartialEquiv SectorModel.Ambient
      (SliceModel 1) SectorModel.Ambient (SliceModel 1)) :
 Manifold.SmoothPartialEquiv Ω ProductModel Π ProductModel :=
                           { __ := c.toPartialEquiv.prod d1.toPartialEquiv
                             open_target := c.open_target.prod d1.open_target
                             open_source := c.open_source.prod d1.open_source
                             contMDiffOn_toFun := by
                               have t := c.contMDiffOn.prodMap d1.contMDiffOn
                               rwa [← modelWithCornersSelf_prod, ←modelWithCornersSelf_prod,
                                   chartedSpaceSelf_prod] at t
                             contMDiffOn_invFun := by
                               have p := c.symm.contMDiffOn.prodMap d1.symm.contMDiffOn
                               rwa [←modelWithCornersSelf_prod, ←modelWithCornersSelf_prod, chartedSpaceSelf_prod] at p }
local notation "Λ"=> ofLinearEquiv
private def regroup : ProductModel ≃L[ℝ] SliceModel 2 :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Euclidean 1) (Euclidean 1) (Euclidean 2)).symm.trans
    ((ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Euclidean])).prodCongr
      (ContinuousLinearEquiv.refl ℝ _))

variable (s : FramedStrand)

abbrev cylinder (K : Set SectorModel.Ambient) : Set Π := univ ×ˢ K

-- Dimension d=1 product.
private lemma tangent_prodChart (c : Manifold.SmoothPartialEquiv (Euclidean 1) (Euclidean 1) Circle
      (Euclidean 1)) (d1 : Manifold.SmoothPartialEquiv SectorModel.Ambient
      (SliceModel 1) SectorModel.Ambient (SliceModel 1)) {x} (h : x ∈ (prodChart c d1).source) :
    (prodChart c d1).tangent x = (c.tangent x.1).prodMap (d1.tangent x.2) := by
 have u := mfderiv_prodMap (p := x) (c.mdifferentiableAt (by simp) h.1) (d1.mdifferentiableAt (by simp) h.2); rw [←modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at u; exact u

def surface (s : FramedStrand) : FramedSubmanifold Ω Π 2 where
 support := cylinder s.support
 frame x := (s.frame x.2).comp (ContinuousLinearMap.snd ℝ (Euclidean 1) SectorModel.Ambient)
 frame_zero_off_support x h:= by rw [s.frame_zero_off_support _ (fun t=> h ⟨trivial,t⟩)]; rfl
 exists_flattening_chart x h := by
    obtain ⟨f, t, v⟩ := s.exists_flattening_chart x.2 h.2
    let P := ofChartAt (Euclidean 1) Circle x.1; let F := prodChart P f;
    use F.trans (Λ regroup); refine ⟨⟨⟨mem_ofChartAt_source .., t⟩, trivial⟩, ?_⟩; intro y i; refine ⟨(v _ i.1.2).1.trans (and_iff_right trivial).symm, fun t => ?_⟩
    rw [(v y.2 i.1.2).2 t.2, tangent_trans F (Λ regroup) i, tangent_ofLinearEquiv, show F.tangent y = _ from tangent_prodChart P f i.1]; exact ContinuousLinearMap.ext fun _ => rfl

@[simp] lemma mem_surface (x:Π) : x ∈ (surface s).support ↔ x.2 ∈ s.support := and_iff_right trivial

lemma frame_surface (x:Π) (v : Ω) : (surface s).frame x v = s.frame x.2 v.2 := rfl

open Sector.Meridian
open scoped Sector.Meridian Sector.Meridian.Arc
variable (t : ℝ) {r : ℝ} (p : 0 < r)

abbrev rescale (t r : ℝ) (x:Π) : ℝ × OpenSolidTorus := (t+r*x.2.1, x.1, complexCoords.symm x.2.2)

private abbrev undoRescale (t r : ℝ) (x : ℝ × OpenSolidTorus) : Π :=
  (x.2.1, (x.1-t)/r, TubePlacement.complexCoords x.2.2)

def rescaleDiffeomorph : Π ≃ₘ⟮𝓘(ℝ, Ω), 𝓘(ℝ, ℝ × SolidTorusModel)⟯ (ℝ×OpenSolidTorus) where
 toFun := rescale t r
 invFun := undoRescale t r
 left_inv u := Prod.ext rfl (Prod.ext (by change (t+r*u.2.1-t)/r = _; field_simp; ring) (complexCoords.apply_symm_apply _))
 right_inv u := Prod.ext (by unfold undoRescale rescale; dsimp only; field_simp; ring) (Prod.ext rfl (complexCoords.symm_apply_apply _))
 contMDiff_toFun := by
    rw [modelWithCornersSelf_prod (E := ℝ), modelWithCornersSelf_prod (E := Euclidean 1)
        (F := Euclidean 2), modelWithCornersSelf_prod]
    exact (contMDiff_const.add ((((contDiff_const.mul contDiff_fst).contMDiff).comp
            contMDiff_snd))).prodMk (contMDiff_fst.prodMk
        ((complexCoords.symm.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_snd))
 contMDiff_invFun := by
    rw [modelWithCornersSelf_prod (E := ℝ), modelWithCornersSelf_prod (E := Euclidean 1)
        (F := Euclidean 2), modelWithCornersSelf_prod]
    exact contMDiff_snd.fst.prodMk (((( (contDiff_id.sub contDiff_const).div_const _).contMDiff.comp
            contMDiff_fst)).prodMk_space (complexCoords.contDiff.contMDiff.comp contMDiff_snd.snd))

variable {S : SeparatingCut.Ambient} (T : FramedTube S.X) (U : Meridian.Arc) (R : ℝ)
  (w : OppositeFramings.outRadius < R)

abbrev chart := (rescaleDiffeomorph t p).toPartialDiffeomorph.trans (U.path T)

end Rotation

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix ComplexConjugate
open Skein SeparatingCut
noncomputable section

open NormalFraming NormalFraming.Rotation Real Complex Metric Reframing
open TubePlacement
open scoped NormalFraming.PolarTube
open TubeSlices CircleCoordinates.ComplexCoordinates
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {r : ℝ}
namespace SectorChart
variable (J : PairedLayout ε P B r)
local notation "Ω"=> PolarTube.Model
local notation "Π"=> PolarTube.Tube
open TubeSlices.ChartRadius
local notation "d"=> Tangle.width
lemma width_pos : 0 < Tangle.width := by norm_num [Tangle.width]

def scale := fiberRadius ε J.offset / Tangle.width

lemma scale_pos : 0 < scale J :=
  div_pos (ChartRadius.fiberRadius_pos J.toSmallWidth J.smallOffset) width_pos

private abbrev scaledSwap (v x : ℝ) (p : SectorModel.Ambient) : ℝ × ℂ :=
  (v * p.2.re, x • ((Complex.mk p.1 p.2.im) : ℂ))

private def scaledSwapEquiv : SectorModel.Ambient≃L[ℝ]Ambient :=
  LinearEquiv.toContinuousLinearEquiv {
 toFun := scaledSwap r (scale J)
 invFun p := (p.2.re/(scale J), ⟨p.1/r, p.2.im/(scale J)⟩)
 map_add' x y:=by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [scaledSwap] <;> ring
 map_smul' a y:=by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [scaledSwap] <;> ring
 left_inv p:=by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> first | (simp [J.radii.radius_pos.ne', (scale_pos J).ne'])
 right_inv p:=by refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> first | (simp; field_simp [(scale_pos J).ne', J.radii.radius_pos.ne']) }

lemma conj_mul (x : Circle) : (starRingEnd ℂ) (P.rotation x) * P.rotation x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, NormalRotation.norm_rotation]; simp

private lemma contMDiff_rotate :
    ContMDiff 𝓘(ℝ, Ω) 𝓘(ℝ, Ω) ∞ (fun p:Π => ((p.1, (p.2.1, P.act p.1 p.2.2)):Π)) := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_fst.prodMk ((contDiff_fst.contMDiff.comp contMDiff_snd).prodMk_space (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp ((smooth_phase P.phase).comp contMDiff_fst)).clm_apply (((signedConj P.orientation).contDiff.comp contDiff_snd).contMDiff.comp contMDiff_snd)))

private def rotate (P : NormalRotation) : Π≃ₘ⟮𝓘(ℝ, Ω), 𝓘(ℝ, Ω)⟯Π where
 toFun p := (p.1, (p.2.1, P.act p.1 p.2.2))
 invFun p := (p.1, (p.2.1, (signedConj P.orientation).symm ((starRingEnd ℂ) (P.rotation p.1) * p.2.2)))
 left_inv p := Prod.ext rfl (Prod.ext rfl (by change (signedConj _).symm (_*(_*_)) = _; rw [← mul_assoc, conj_mul, one_mul]; exact ContinuousLinearEquiv.symm_apply_apply ..))
 right_inv p := Prod.ext rfl (Prod.ext rfl (by change P.rotation p.1*signedConj P.orientation ((signedConj P.orientation).symm _) = _; rw [ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc, mul_comm _ ((starRingEnd ℂ) _), conj_mul, one_mul]))
 contMDiff_toFun := contMDiff_rotate
 contMDiff_invFun := by
   rw [modelWithCornersSelf_prod]; refine contMDiff_fst.prodMk ((contDiff_fst.contMDiff.comp contMDiff_snd).prodMk_space ?_); exact (signedConj P.orientation).symm.contDiff.contMDiff.comp (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp ((Complex.conjCLE.contDiff.contMDiff.comp (smooth_phase P.phase)).comp contMDiff_fst)).clm_apply (contDiff_snd.contMDiff.comp contMDiff_snd))

private def translate :=
  ProductCharts.translate SectorModel.Ambient ((J.offset.re-Real.log (outerRadius ε)), (0 : ℂ))

def chart : NormalFraming.PolarTube.TubeChart :=
  ((ProductCharts.prod (refl (Euclidean 1) Circle) (((scaledSwapEquiv J).toDiffeomorph.trans
          (translate J)).toPartialDiffeomorph)).trans
      (SectorChart.rotate P).toPartialDiffeomorph).trans PolarTube.chart

lemma source_univ : (SectorChart.chart J).source = univ := by
  simp [SectorChart.chart, show PolarTube.chart.source = univ from rfl]
  change (univ ×ˢ univ) = univ
  exact univ_prod_univ

lemma chart_apply (p:Π) : SectorChart.chart J p = toFour (chartPoint ε d r J.offset P p.2 p.1) := by
 unfold SectorChart.chart; rw [trans_apply, trans_apply, ProductCharts.prod_apply];
 change toFour (Real.exp (r*p.2.2.re+(J.offset.re-_)) • _,
     P.act p.1 ((scaledSwap r (scale J) p.2).2 +0)) = _
 have h : r*p.2.2.re+(J.offset.re- Real.log (outerRadius ε))=(ChartRadius.offsetPoint r J.offset p.2).re- Real.log (outerRadius ε):=by simp [ChartRadius.offsetPoint,normal]; ring
 rw [h, Real.exp_sub, Real.exp_log J.toSmallWidth.outerRadius_pos, add_zero]; rfl

abbrev outerBox : Set Ambient := Icc (-2) 2 ×ˢ closedBall 0 ProductSurface.radius

abbrev outerShell := outerBox ∩ {x| (94/100:ℝ)^2≤transverseSq x}

def innerBox : Set Ambient := Icc (-(1/8)) (1/8) ×ˢ closedBall 0 (91/100)

lemma openBox_subset : ProductSurface.openBox ⊆ outerBox :=
  Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall

lemma core_subset_interior : Tangle.coreBox ⊆ interior innerBox := by
 let V := Ioo (-(1/8 : ℝ)) (1/8) ×ˢ ball (0 : ℂ) (91/100)
 apply Subset.trans (show Tangle.coreBox ⊆ V from Set.prod_mono (Icc_subset_Ioo (by norm_num)
       (by norm_num)) (closedBall_subset_ball (by norm_num))) (interior_maximal
     (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall) (isOpen_Ioo.prod isOpen_ball))

lemma innerBox_subset : innerBox ⊆ ProductSurface.openBox :=
  Set.prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (closedBall_subset_ball
      (by norm_num [ProductSurface.radius]))

def RadialBounds (ε r : ℝ) (y : ℂ) : Prop :=
  ChartRadius.RadialBounds ε d r y outerBox innerBox outerShell

variable (W : SectorChart.RadialBounds ε r J.offset)
include W

lemma radius_bound (t : SectorModel.Ambient) (p : t ∈ outerBox) :
    ChartRadius.InCollar ε r J.offset t := W.1 t p

omit W in
lemma norm_chart_sq {p} : ‖SectorChart.chart J p‖^2 = ChartRadius.radiusSq ε d r J.offset p.2 := by
  rw [chart_apply, ChartRadius.norm_chartPoint_sq J.toSmallWidth]

lemma norm_chart_lt_one {p:Π} (h : p.2 ∈ innerBox) : ‖SectorChart.chart J p‖ < 1 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, norm_chart_sq]; simpa using (W.2.1 p.2 h)

end SectorChart

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut
noncomputable section

open NormalFraming NormalFraming.Rotation Real Complex Metric Reframing
open TubePlacement
open scoped NormalFraming.PolarTube
open TubeSlices SectorChart CircleCoordinates.ComplexCoordinates Tangle ProductSurface
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {r : ℝ}

variable (J : PairedLayout ε P B r)

abbrev chartSurface (χ b : Bool) : FramedSubmanifold AmbientSpace AmbientSpace 2 :=
  (Rotation.surface (tangle χ b)).pushforward (SectorChart.chart J)

abbrev innerStrip := SectorChart.chart J '' Rotation.cylinder coreBox

variable {J}

structure FramedPattern {J : PairedLayout ε P B r}
    (s : FramedSubmanifold AmbientSpace AmbientSpace 2) (p : AnnuliAndDisks J s) :
    Prop where
 pullback_frame x (u : x.2 ∈ ProductSurface.openBox) : (s.frame (SectorChart.chart J x)).comp ((SectorChart.chart J).tangent x) = (Rotation.surface Tangle.corePair).frame x

namespace FramedPattern
variable {s : FramedSubmanifold AmbientSpace AmbientSpace 2} {p : AnnuliAndDisks J s}

variable (J) (d : RadialBounds ε r J.offset) (χ b : Bool)

include d in
lemma innerStrip_subset_disk : innerStrip J ⊆ disk 4 := by
  rintro _ ⟨x, h, rfl⟩; exact mem_ball_zero_iff.mpr (norm_chart_lt_one _ d (interior_subset (SectorChart.core_subset_interior h.2)))

end FramedPattern

end

end OAI.Geometry.Skein.SectorModel

namespace OAI.Geometry.Skein.SectorModel.DiskPairs

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut EulerShift
noncomputable section

open NormalFraming Real Complex Metric Reframing OAI.Topology.AlexanderSpanier
open TubePlacement
open scoped NormalFraming.PolarTube
open TubeSlices SectorChart CircleCoordinates.ComplexCoordinates Tangle TubeSlices.DiskCenters
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {r : ℝ} {J : PairedLayout ε P B r}

abbrev Surface := FramedSubmanifold AmbientSpace AmbientSpace 2

abbrev slab (ε:ℝ):= {x:AmbientSpace|‖z x‖< ScaledLayout.aperture ε}

abbrev normalMatrix (f : ℂ≃L[ℝ] Euclidean 2) : Endomorphism (Euclidean 2) :=
  f.toContinuousLinearMap.comp complexCoords.toContinuousLinearMap

structure PairedFrames (J : PairedLayout ε P B r) (s : Surface) where
    normal : DefiningMap.PairIndex J.numPairs → ℂ≃L[ℝ] NormalPlane
    oppositeSigns (i) : (normalMatrix (normal (i, true))).det*(normalMatrix (normal (i, false))).det < 0
    frame_eq (i : DefiningMap.PairIndex J.numPairs) (x : AmbientSpace)(l : z x = center i) (p : ‖x‖ ≤ 1+ ε) : s.frame x = (normal i).toContinuousLinearMap.comp z

structure Filling {s : Surface} (h : PairedFrames J s) (i : Fin J.numPairs) where
    surface : Surface
    port : EmbeddedBall (Manifold.ChartOrientation.standard AmbientSpace)
    compact : IsCompact surface.support
    connected : IsConnected surface.support
    euler_eq_zero : HasEuler surface.support 0
    body_subset_slab : port.body ⊆ slab ε
    support_subset : surface.support ⊆ port.inside
    mem_support (x : AmbientSpace)(H : ‖x‖ ≤ 1+ ε) : x ∈ surface.support ↔ ∃ s : Bool, z x = center (i, s)
    frame_eq (u : Bool)(x : AmbientSpace)(p : z x = center (i, u))(q : ‖x‖ ≤ 1+ ε) : surface.frame x = (h.normal (i, u)).toContinuousLinearMap.comp z

structure DisjointFillings {s : Surface} (h : PairedFrames J s) where
    filling (i : Fin J.numPairs) : DiskPairs.Filling h i
    disjoint : Pairwise (Disjoint on fun i => (filling i).port.body)

end

end OAI.Geometry.Skein.SectorModel.DiskPairs

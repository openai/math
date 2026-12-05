module

public import OAI.DifferentialTopology.RadialCompression
public import OAI.DifferentialTopology.Handles.CommonExterior.RootModel

/-! Radial changes of coordinates for normalizing the collar radii. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.CommonExterior
open GeometricTopology.InvarianceOfDomain Point GeometricTopology.TorusSubdivision GeometricTopology.TorusSubdivision.InitialBand
open GeometricTopology.TorusEmbedding (TorusParametrization compactify isOpenEmbedding_compactify squareCoordinates)
open scoped GeometricTopology.TorusSubdivision GeometricTopology.InvarianceOfDomain.Point OnePoint
open TowerModel

variable {r d : ℝ}

structure RadialChange (r d : ℝ) where
 homeomorph:ℝ≃ₜℝ
 increasingAt :∀ p, DifferentialTopology.IncreasingAt homeomorph p
 linearNearZero:⇑homeomorph =ᶠ[𝓝 0] (fun s=> r⁻¹*s)
 agreesNearRadius: ⇑homeomorph =ᶠ[𝓝 r] (fun s=> r⁻¹*s)
 pos : 0<r
 at_one : homeomorph 1 = 2
 at_endpoint : homeomorph (1+d) = 4

lemma exists_rescaling (p : 0<r) (q : r<1) (u : 0<d) :
    Nonempty (RadialChange r d) := by

 obtain ⟨a, b, e⟩ := isAmbientIsotopyEnd_point isPreconnected_Ioi
   ((isOpen_Ioi (a := (1 : ℝ))).mem_nhdsSet.mpr Subset.rfl)
   (mem_Ioi.mpr (one_lt_inv₀ p |>.mpr q))
   (mem_Ioi.mpr (show (1 : ℝ)<2 by norm_num))
 obtain ⟨c, m, h⟩ := isAmbientIsotopyEnd_point isPreconnected_Ioi
   ((isOpen_Ioi (a := (2 : ℝ))).mem_nhdsSet.mpr Subset.rfl)
   (show a (r⁻¹*(1+d)) ∈ Ioi (2 : ℝ) from mem_Ioi.mpr (by
      rw[←e]; apply b.increasing; nlinarith[inv_pos.mpr p]))
   (mem_Ioi.mpr (show (2 : ℝ)<4 by norm_num))
 let g := a.trans c
 have l : IsAmbientIsotopyEnd g (Ioi 1) := b.trans (m.weaken (Ioi_subset_Ioi (by norm_num)))

 let k:ℝ≃ₜℝ:=(ContinuousLinearEquiv.smulLeft (R₁:=ℝ)
    (Units.mk0 r⁻¹ (inv_ne_zero p.ne'))).toHomeomorph
 have j(x)(v:k x≤1):⇑(k.trans g)=ᶠ[𝓝 x] k:=
    (l.germ.filter_mono <| nhds_le_nhdsSet (show k x ∈ (Ioi (1 : ℝ))ᶜ from not_lt.mpr v)).comp_tendsto
        (k.continuous.tendsto x)

 exact ⟨{
    homeomorph := k.trans g
    increasingAt := fun x => (DifferentialTopology.IncreasingAt.scale (inv_pos.mpr p) x).join (l.increasingAt _)
    linearNearZero := j 0 (by exact show r⁻¹*0 ≤ 1 by simp)
    agreesNearRadius := j r (by exact show r⁻¹*r ≤ 1 by simp[p.ne'])
    pos := p
    at_one := by
      change c (a (r⁻¹*1)) = 2
      rw[mul_one, e, m.fixed_outside _ (by simp)]
    at_endpoint := h}⟩

def inverseScale (d : ℝ) := 3*d⁻¹

lemma verticalScale_pos (u : 0<d) : 0 < inverseScale d := by unfold inverseScale; positivity

namespace RadialChange
variable (f : RadialChange r d)

lemma radialProfile : DifferentialTopology.RadialProfile f.homeomorph r⁻¹ :=
    ⟨inv_pos.mpr f.pos, f.linearNearZero, fun _ _ => f.increasingAt _⟩
lemma map_zero : f.homeomorph 0 = 0 := f.radialProfile.zero
lemma map_radius : f.homeomorph r = 1 :=
    f.agreesNearRadius.eq_of_nhds.trans (inv_mul_cancel₀ f.pos.ne')
lemma strictMono : StrictMono f.homeomorph :=
    DifferentialTopology.IncreasingAt.increasing f.increasingAt
lemma nonneg {z} (a : 0 ≤ z) : 0 ≤ f.homeomorph z := f.map_zero.ge.trans (f.strictMono.monotone a)
include f in
lemma width_pos : 0<d := sub_pos.mp (show 0<d-0 from by
  have := f.strictMono.lt_iff_lt.mp (show f.homeomorph 1<f.homeomorph (1+d) by norm_num[f.at_one, f.at_endpoint]); linarith)

lemma smooth : IsDiffeomorphism
    (Prod.map (DifferentialTopology.radialMap f.homeomorph) (inverseScale d • ·) : ambientSelfMap) := by
 refine IsDiffeomorphism.prodMap (f.radialProfile.diffeo fun p u => ⟨_, (f.strictMono.le_iff_le.mp (show f.homeomorph 0 ≤ f.homeomorph (f.homeomorph.symm p) by
        rw[f.map_zero, f.homeomorph.apply_symm_apply]; exact u)),
      (f.homeomorph.apply_symm_apply p).ge⟩)
      (⟨fun z=>show LocalDiffeoAt ⇑(inverseScale d • (1:ℂ→L[ℝ] ℂ)) z from LocalDiffeoAt.of_iso (SmoothAt.lin (inverseScale d • (1:ℂ→L[ℝ] ℂ)) z) (by rw[differential_lin]; exact iso_smul (iso_one _) (verticalScale_pos f.width_pos).ne'),
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
         (Units.mk0 _ (verticalScale_pos f.width_pos).ne')).bijective⟩)

def radialHomeomorph := f.smooth.toHomeomorph
lemma ambientEquiv : IsDiffeomorphism f.radialHomeomorph := f.smooth

variable {z : complexTwoSpace}

lemma norm_fst : ‖(f.radialHomeomorph z).1‖= f.homeomorph ‖z.1‖ :=
    norm_radialMap f.map_zero (f.nonneg (norm_nonneg _))
lemma snd_eq_zero (h : z.2 = 0) : (f.radialHomeomorph z).2 = 0 :=
    (congrArg (inverseScale d • ·) h).trans (smul_zero _)
lemma vertical_bound_iff : ‖(f.radialHomeomorph z).2‖ ≤ 3 ↔ ‖z.2‖ ≤ d := by
 change ‖inverseScale d • z.2‖ ≤ _ ↔ _
 rw[norm_smul_of_nonneg (verticalScale_pos f.width_pos).le, inverseScale, mul_assoc]
 nth_rw 2 [←mul_one (3 : ℝ)]
 rw [mul_le_mul_iff_right₀ (show 0<(3 : ℝ) by norm_num), inv_mul_le_iff₀ f.width_pos, mul_one]
lemma radial_bound_iff : ‖(f.radialHomeomorph z).1‖<2 ↔‖z.1‖<1 := by rw[norm_fst,←f.at_one, f.strictMono.lt_iff_lt]

lemma mem_region_iff : f.radialHomeomorph z ∈ outerRegion ↔ z ∈ closedAnnularBlock r (1+d) d := by
 rw[closedAnnularBlock_iff, closedAnnularBlock_iff, norm_fst, vertical_bound_iff]
 constructor
 · rintro ⟨u, w, e⟩; rw [←f.map_radius] at u; rw[←f.at_endpoint] at w
   exact ⟨f.strictMono.le_iff_le.mp u, f.strictMono.le_iff_le.mp w, e⟩
 rintro ⟨u, w, e⟩
 exact ⟨f.map_radius.ge.trans (f.strictMono.monotone u),
       (f.strictMono.monotone w).trans f.at_endpoint.le, e⟩

lemma agreesOnCollar : AgreesOnCollar identityChart (f.radialHomeomorph ∘ radialScaling r) := by
 have h:∀ᶠx in 𝓝 r,f.homeomorph x=r⁻¹*x:=f.agreesNearRadius
 refine ⟨(inverseScale d)⁻¹, inv_pos.mpr (verticalScale_pos f.width_pos),
     eventually_nhdsSet_iff_forall.mpr fun a v =>?_⟩
 have e :‖(radialScaling r a).1‖= r := by
     rw[radialScaling_eq, norm_smul_of_nonneg f.pos.le, (attachingCircle_iff.mp v).1, mul_one]
 filter_upwards [(continuous_norm.comp
     (continuous_fst.comp (radialScaling r).continuous)).tendsto a
       (show ∀ᶠx in 𝓝 ‖(radialScaling r a).1‖,f.homeomorph x=r⁻¹*x from by rwa[e])] with z w
 rw[comp_apply, comp_apply]
 change z = (DifferentialTopology.radialMap _ (r • z.1), inverseScale d • (inverseScale d)⁻¹ • z.2)
 exact Prod.ext
   ((radialMap_same (show f.homeomorph ‖r • z.1‖= _ from w)).trans (inv_smul_smul₀ f.pos.ne' _)).symm
   (smul_inv_smul₀ (verticalScale_pos f.width_pos).ne' _).symm
end RadialChange

end DifferentialTopology.Handles.CommonExterior

end

end

end OAI

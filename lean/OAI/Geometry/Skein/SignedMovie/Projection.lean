import OAI.Geometry.Skein.Khovanov.Subdivision
import OAI.Geometry.Skein.Projection.EmbeddedBalls

/-!
A generic shear separates crossings and critical points of a projected link. The dual curves of
slopes and heights control the exceptional shear parameters.
-/

/-! ## Positive directions -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section
open Projection
open Skein Khovanov
open scoped _root_.Topology ContDiff Matrix

namespace Projection

private def coordinateEquiv : Space ≃ₗ[ℝ] Fin 3 → ℝ where
  toFun v := ![v.1, v.2.1, v.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv _ := funext (by intro i; fin_cases i <;> rfl)
  map_add' _ _ := funext (by intro i; fin_cases i <;> rfl)
  map_smul' r x := funext (by intro i; fin_cases i <;> rfl)

lemma det_eq_apply_tangent (a : Space→L[ℝ]ℝ) (f : Frame) :
    (a.prod f).det = a (tangent f) := by
  change (a.prod f).toLinearMap.det = _
  rw [←LinearMap.det_conj _ coordinateEquiv, ←LinearMap.det_toMatrix', Matrix.det_fin_three]
  have T (p : Space) : a p = p.1*a e₁+p.2.1*a e₂+p.2.2*a e₃ := by
    conv => lhs; arg 2; rw [←show p.1 • e₁ + p.2.1 • e₂ + p.2.2 • e₃ = p from by ext <;> simp [e₁, e₂, e₃]]
    simp
  rw [T (tangent _)]
  have S (v : Fin 3 → ℝ) : coordinateEquiv.symm v = (v 0, v 1, v 2) := rfl
  have H (v : Space) : coordinateEquiv v = ![v.1, v.2.1, v.2.2] := rfl
  simp [LinearMap.toMatrix'_apply, S, H, tangent, e₁, e₂, e₃, det, vx, vy, vz,
      show (0 : TransversePlane) = (0, 0) from rfl]
  ring

lemma tangent_pullback (T : Space→L[ℝ]Space) (f : Frame) :
    T (tangent (f ∘L T)) = T.det • tangent f := by
  suffices h : ∀ a : Space→L[ℝ]ℝ, a (T (tangent (f ∘L T))) = a (T.det • tangent f) by
    exact Prod.ext (h (.fst ..))
      (Prod.ext (h ((ContinuousLinearMap.fst ..).comp (.snd ..))) (h ((ContinuousLinearMap.snd ..).comp (.snd ..))))
  intro a
  change (a ∘L T) (tangent _) = _
  rw [map_smul, smul_eq_mul, mul_comm, ←det_eq_apply_tangent, ←det_eq_apply_tangent]
  exact LinearMap.det_comp (a.prod f).toLinearMap T.toLinearMap

lemma tangent_pullback_symm (T : Space≃L[ℝ]Space) (f : Frame) :
    tangent (f ∘L T.symm.toContinuousLinearMap) =
      T.symm.toContinuousLinearMap.det • T (tangent f) := by
  apply T.symm.injective
  rw [map_smul, T.symm_apply_apply]
  exact tangent_pullback T.symm.toContinuousLinearMap f

/-- Coordinates `x,y,z`. -/
def realCoords : DiagramSpace ≃L[ℝ] Space :=
  (Complex.equivRealProdCLM.prodCongr (.refl ..)).trans (.prodAssoc ..)

lemma realCoords_snd (p : DiagramSpace) :
    (realCoords p).2 = ProductCharts.axes (StrandCoordinates.yz p) :=
  (ProductCharts.axes.apply_symm_apply _).symm

def realFrame (t : DiagramSpace →L[ℝ] Euclidean 2) :=
   ProductCharts.axes.toContinuousLinearMap ∘L t ∘L realCoords.symm.toContinuousLinearMap

variable {D : Khovanov.FramedCurve} {x : DiagramSpace}

lemma tangent_realFrame (c : OrientedStrandChart D) (h : x ∈ c.chart.source) (v : x ∈ D.support) :
    tangent (realFrame (D.frame x)) = (c.chart.tangent x).det • realCoords
      (c.positiveTangent x) := by
  let U := ContinuousLinearMap.snd ℝ ℝ TransversePlane
  let K := (realCoords.symm.trans (c.chart.tangentIso h)).trans realCoords
  have i : K.toContinuousLinearMap.det = (c.chart.tangent x).det :=
    LinearMap.det_conj (c.chart.tangent x).toLinearMap realCoords.toLinearEquiv
  apply K.injective
  have j : K (realCoords (c.positiveTangent x)) = e₁ := by
    dsimp [K]
    change realCoords ((c.chart.tangentIso h) ((c.chart.tangentIso h).symm
          (StrandCoordinates.line 1))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (StrandCoordinates.xCoord_line _) ((realCoords_snd _).trans (by rw [StrandCoordinates.yz_line, map_zero]; rfl))
  have m : realFrame (D.frame x) = U ∘L K.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro y
    rw [c.normal h v]
    exact (realCoords_snd (c.chart.tangent x (realCoords.symm y))).symm
  rw [m, map_smul, j, ← i]
  change K.toContinuousLinearMap _ = _
  rw [tangent_pullback]
  have r : tangent U = e₁ := by
    ext <;> norm_num [tangent, vx, vy, vz, det, e₁, e₂, e₃, U]
  rw [r]

end Projection

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie.Projection

noncomputable section
open OAI.Geometry.Skein.Projection
open Skein Khovanov Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff

variable (D : Khovanov.FramedCurve)

def framedSupport : Projection.FramedLocus DiagramSpace :=
  ⟨D.support, fun x => ProductCharts.axes.toContinuousLinearMap ∘L D.frame x⟩

lemma regular_framedSupport (c : IsCompact D.support) (x : DiagramSpace) :
    Projection.FramedLocus.RegularAt (fun _ : ℝ => framedSupport D) 0 x := by
  refine ⟨(fun u => (continuousAt_snd (p := (0, x))).eventually
        (c.isClosed.isOpen_compl.eventually_mem u)),
          (fun v => ProductCharts.axes.surjective.comp (D.frame_surj v)), ?_⟩
  intro h
  obtain ⟨u, m, i⟩ := D.exists_flattening_chart _ h
  let M := ProductCharts.axes.toContinuousLinearMap ∘L normalProjection 1
  refine ⟨M ∘ u ∘ Prod.snd, ?_, ?_, ?_⟩
  · exact (continuousAt_snd.eventually (BallEvaluation.chart u m).1).mono fun _ e =>
      M.contDiff.contDiffAt.comp _ (e.comp _ contDiffAt_snd)
  · exact (continuousAt_snd.eventually (u.open_source.eventually_mem m)).mono
      fun _ p => (i _ p).1.symm.trans (map_eq_zero_iff _ ProductCharts.axes.injective).symm
  exact (continuousAt_snd.eventually (u.open_source.eventually_mem m)).mono fun _ p z => by
    change fderiv ℝ (M ∘ u) _ = _ ∘L D.frame _
    rw [(M.hasFDerivAt.comp _ (BallEvaluation.chart u p).2).fderiv, (i _ p).2 z]
    rfl

def curve : Projection.FramedCurve where
  support := realCoords.symm ⁻¹' D.support
  conormal x := realFrame (D.frame (realCoords.symm x))

lemma zeroOffSupport_curve : (curve D).ZeroOffSupport := fun x n => by
  unfold curve realFrame; dsimp
  rw [D.frame_zero_off_support _ n]
  simp

lemma realCoords_mem_curve {p : DiagramSpace} :
    realCoords p ∈ (curve D).support ↔ p ∈ D.support := by
  change realCoords.symm _ ∈ D.support ↔ _
  rw [realCoords.symm_apply_apply]

lemma regular_curve (c : IsCompact D.support) : (curve D).regular := by
  have hs : (curve D).support = realCoords '' D.support :=
    ext (fun x => ⟨fun t => ⟨_, t, realCoords.apply_symm_apply x⟩, by rintro ⟨_, p, rfl⟩; exact (realCoords_mem_curve D).2 p⟩)
  refine ⟨hs ▸ c.image realCoords.continuous, fun x => ?_⟩
  have p :=
    (regular_framedSupport D c (realCoords.symm x)).pullback (p := (0 : ℝ))
      (r := fun _ => 0) (l := fun (_ : ℝ) => realCoords.symm)
      (.of_forall fun _ => contDiffAt_const)
      (.of_forall fun _ => realCoords.symm.contDiff.contDiffAt.comp _ contDiffAt_snd)
      (realCoords.symm.fderiv (x := x) ▸ realCoords.symm.surjective)
  convert p using 2
  ext1
  · rfl
  funext u; unfold Projection.FramedLocus.pullback; dsimp only; rw [realCoords.symm.fderiv]; rfl

def shear (a : ℝ) : Space≃L[ℝ]Space := LinearEquiv.toContinuousLinearEquiv {
   toFun p := (p.1 + a*p.2.1, p.2)
   invFun p := (p.1 - a*p.2.1, p.2)
   left_inv := by intro; simp
   right_inv := by intro; simp
   map_add' x y := Prod.ext (by simp; ring) rfl
   map_smul' c x := Prod.ext (by simp; ring) rfl
}
lemma shear_apply (a : ℝ) (v : Space) : shear a v = (v.1+a*v.2.1, v.2) := rfl

lemma shear_symm_apply (a : ℝ) (v : Space) : (shear a).symm v = (v.1-a*v.2.1, v.2) := rfl

@[simp] lemma det_shear_symm (a : ℝ) :
    (shear a).symm.toContinuousLinearMap.det = 1 := by
  change (((ContinuousLinearMap.fst ℝ ℝ Projection.TransversePlane) ∘L
        ((shear a).symm.toContinuousLinearMap)).prod (.snd ..)).det = _
  rw [det_eq_apply_tangent]
  simp [Projection.tangent, vx, vy, vz, det, shear_symm_apply, e₁, e₂, e₃]

lemma smoothFamily_shear_symm : Projection.DiffeomorphismFamily (fun a => ⇑(shear a).symm) := ⟨fun _ =>
    ⟨(shear _).symm.contDiff, (shear _).symm.bijective, fun x => by
      rw [ContinuousLinearEquiv.fderiv]; exact (shear _).symm.surjective⟩,
  by change ContDiff ℝ ∞ (fun x:ℝ×Space => (x.2.1-x.1*x.2.2.1, x.2.2));fun_prop⟩

def shearedCurve (a : ℝ) : Skein.Projection.FramedCurve := (curve D).pullback (shear a).symm

lemma regular_shearedCurve (a) (c : IsCompact D.support) : (shearedCurve D a).regular :=
  let v := smoothFamily_shear_symm.invertible a
  ⟨v.homeomorph.isCompact_preimage.mpr (regular_curve D c).1,
   fun _ => ((regular_curve D c).2 _).pullback (r := id) (l := fun _ : ℝ => (shear a).symm)
     (Eventually.of_forall fun _ => contDiffAt_id)
     (Eventually.of_forall fun _ => v.smooth.contDiffAt.comp _ contDiffAt_snd) (v.surjective_fderiv _)⟩

lemma zeroOffSupport_shearedCurve (a) : (shearedCurve D a).ZeroOffSupport :=
  (zeroOffSupport_curve D).etch _

def shearedCoords (a : ℝ) : DiagramSpace ≃L[ℝ] Space := realCoords.trans (shear a)

lemma mem_shearedCurve (a : ℝ) (v : Space) :
    v ∈ (shearedCurve D a).support ↔ (shearedCoords a).symm v ∈ D.support := Iff.rfl

@[simp] lemma shearedCoords_mem (a : ℝ) (y : DiagramSpace) :
    shearedCoords a y ∈ (shearedCurve D a).support ↔ y ∈ D.support := by
  rw [mem_shearedCurve, ContinuousLinearEquiv.symm_apply_apply]

lemma shearedCurve_frame (a : ℝ) (v : Space) :
    (shearedCurve D a).conormal v = ProductCharts.axes.toContinuousLinearMap ∘L
      D.frame ((shearedCoords a).symm v) ∘L (shearedCoords a).symm.toContinuousLinearMap := by
  change _ ∘L fderiv ℝ (shear a).symm v = _
  rw [(shear a).symm.fderiv]
  rfl

variable {D}

lemma tangent_shearedCurve (a : ℝ) {p : DiagramSpace} (c : OrientedStrandChart D)
    (h : p ∈ c.chart.source) (v : p ∈ D.support) :
    Projection.tangent ((shearedCurve D a).conormal (shearedCoords a p)) =
      (c.chart.tangent p).det • shearedCoords a (c.positiveTangent p) := by
  rw [shearedCurve_frame, ContinuousLinearEquiv.symm_apply_apply]
  change Projection.tangent (realFrame (D.frame p) ∘L (shear a).symm.toContinuousLinearMap) = _
  rw [tangent_pullback_symm, det_shear_symm, one_smul, tangent_realFrame c h v, map_smul]
  rfl

end

end OAI.Geometry.Skein.SignedMovie.Projection

/-! ## Planar position with a **fixed** projection -/

namespace OAI.Geometry.Skein.SignedMovie.Projection

noncomputable section
open OAI.Geometry.Skein.Projection
open Skein Khovanov Function Set Filter Manifold.PartialDiffeomorph
open MeasureTheory
open scoped _root_.Topology _root_.Manifold ContDiff

namespace Dual

structure SlopeCurve where
  domain : Set ℝ
  slope : ℝ→ℝ
  height : ℝ→ℝ
  y : ℝ→ℝ
  isOpen_domain : IsOpen domain
  smooth_slope {t} : t ∈ domain → ContDiffAt ℝ ∞ slope t
  smooth_height {t} : t ∈ domain → ContDiffAt ℝ ∞ height t
  hasDerivAt_height {t} : t ∈ domain → HasDerivAt height ((y t) * deriv slope t) t

variable (F G : SlopeCurve)

def collisions :=
 {z:ℝ×ℝ|
   z.1 ∈ F.domain ∧ z.2 ∈ G.domain ∧ deriv F.slope z.1 ≠ 0 ∧ deriv G.slope z.2 ≠ 0 ∧
   F.slope z.1 = G.slope z.2 ∧ F.height z.1 = G.height z.2 ∧ F.y z.1 ≠ G.y z.2}

def difference (z : ℝ×ℝ) :=
  (F.slope z.1-G.slope z.2, F.height z.1-G.height z.2)

lemma isLocalDiffeomorphAt_difference {z : ℝ×ℝ} (a : z ∈ collisions F G) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ×ℝ) 𝓘(ℝ, ℝ×ℝ) ∞ (difference F G) z := by
  rcases a with ⟨u, v, m, n, _, _, h⟩
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ; let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have i := ((F.smooth_slope u).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
  have j := ((G.smooth_slope v).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
  have g := ((i.comp (f := P) z P.hasFDerivAt).sub (j.comp (f := Q) z Q.hasFDerivAt)).prodMk
    (((F.hasDerivAt_height u).hasFDerivAt.comp (f := P) z P.hasFDerivAt).sub ((G.hasDerivAt_height v).hasFDerivAt.comp (f := Q) z Q.hasFDerivAt))
  apply DoublePoints.trans_near rfl ?_ (show HasFDerivAt (difference F G) _ z from g)
  · intro x w
    have p : x.1*deriv F.slope z.1 = x.2*deriv G.slope z.2 :=
      sub_eq_zero.mp (congrArg Prod.fst w)
    have q : x.1*deriv F.slope z.1*F.y z.1 = x.2*deriv G.slope z.2*G.y z.2 := (by
      have s : x.1*(F.y z.1*deriv F.slope z.1)-x.2*(G.y z.2*deriv G.slope z.2) = 0 :=
        congrArg Prod.snd w
      linear_combination s)
    rw [←p] at q
    have r : x.1*deriv F.slope z.1 = 0 := not_not.mp fun v => h (mul_left_cancel₀ v q)
    exact Prod.ext ((mul_eq_zero.mp r).resolve_right m) ((mul_eq_zero.mp (p ▸ r)).resolve_right n)
  · filter_upwards [(F.isOpen_domain.prod G.isOpen_domain).eventually_mem (x := z) ⟨u, v⟩] with x h
    exact (((F.smooth_slope h.1).comp x contDiffAt_fst).sub
        ((G.smooth_slope h.2).comp x contDiffAt_snd)).prodMk
      (((F.smooth_height h.1).comp x contDiffAt_fst).sub ((G.smooth_height h.2).comp x contDiffAt_snd))

lemma countable_collisions : (collisions F G).Countable := by
  have e : DiscreteTopology (collisions F G) := by
    apply discreteTopology_subtype_iff'.mpr
    intro z m
    obtain ⟨u, v, h⟩ := isLocalDiffeomorphAt_difference F G m
    refine ⟨u.source, u.open_source, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨v, m⟩)⟩
    have j {x : ℝ×ℝ} (e : x ∈ u.source) (t : x ∈ collisions F G) : u x = 0 :=
      (h e).symm.trans (Prod.ext (sub_eq_zero.mpr t.2.2.2.2.1) (sub_eq_zero.mpr t.2.2.2.2.2.1))
    exact fun x hx => u.injOn_source hx.1 v ((j hx.1 hx.2).trans (j v m).symm)
  exact countable_coe_iff.mp countable_of_Lindelof_of_discrete

def RegularSlope (a : ℝ) := ∀ t ∈ F.domain, F.slope t = a → deriv F.slope t ≠ 0

lemma ae_regularSlope : ∀ᵐ a : ℝ, RegularSlope F a := by
  let S := F.domain ∩ {t|deriv F.slope t=0}
  rw [ae_iff]
  refine measure_mono_null ?_ (PlanarDiagram.null_critical_values (G := F.slope) (S := S)
    (fun t e=>(F.smooth_slope e.1).differentiableAt (by simp)) (fun _ e=>e.2))
  intro a h
  contrapose h
  exact not_not.mpr (fun t v w z => h ⟨t, ⟨v, z⟩, w⟩)

def DistinctHeights (a : ℝ) := ∀ t ∈ F.domain, F.slope t = a → ∀ s ∈ G.domain, G.slope s = a →
    F.height t = G.height s → F.y t = G.y s

lemma ae_distinctHeights : ∀ᵐ a : ℝ, DistinctHeights F G a := by
  have b : ∀ᵐ a : ℝ, a ∉ (fun z => F.slope z.1) '' collisions F G := by
    rw [ae_iff]
    simpa only [Classical.not_not, ofPred_mem_eq] using
      ((countable_collisions F G).image fun z => F.slope z.1).measure_zero volume
  filter_upwards [b, ae_regularSlope F, ae_regularSlope G] with a n i j t x u s y v h
  exact not_not.mp fun d => n ⟨(t, s), ⟨x, y, i _ x u, j _ y v, u.trans v.symm, h, d⟩, u⟩

open Khovanov.DoublePoints Khovanov.PlanarDiagram Khovanov.RegularProjection

def pointPencil (p : DiagramSpace) : SlopeCurve where
  domain := univ
  isOpen_domain := isOpen_univ
  slope := id
  height t := shearedX t p.fst
  y _ := p.fst.im
  smooth_slope _ := contDiffAt_id
  smooth_height _ := contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  hasDerivAt_height {t} _ := by
    apply ((hasDerivAt_const t p.fst.re).add ((hasDerivAt_id' t).mul_const p.fst.im)).congr_deriv
    simp

variable {D : Khovanov.FramedCurve} (c : OrientedStrandChart D)

private lemma isOpen_tangentDomain : IsOpen {t|t∈c.ParameterDomain ∧ (projectedVelocity c t).im ≠ 0} :=
  isOpen_iff_mem_nhds.mpr fun _t e => Filter.Eventually.and (c.domain_open.mem_nhds e.1)
    ((Complex.imCLM.continuous.continuousAt.comp (projectedVelocity_smooth c
            e.1).continuousAt).eventually
      (isOpen_ne.mem_nhds e.2))

private lemma smooth_slope {t : ℝ} (e : t ∈ c.ParameterDomain) (n : (projectedVelocity c t).im ≠
      0) :
    ContDiffAt ℝ ∞ (criticalDirection ∘ projectedVelocity c) t := by
  have q := projectedVelocity_smooth c e
  exact (((Complex.reCLM.contDiff.contDiffAt.comp t q).div
           (Complex.imCLM.contDiff.contDiffAt.comp t q) n).neg)

def tangentCurve : SlopeCurve where
  domain := {t|t∈c.ParameterDomain ∧ (projectedVelocity c t).im≠0}
  isOpen_domain := isOpen_tangentDomain c
  slope := criticalDirection ∘ projectedVelocity c
  height t := shearedX (criticalDirection (projectedVelocity c t)) (projectedCurve c t)
  y t := (projectedCurve c t).im
  smooth_slope e := smooth_slope c e.1 e.2
  smooth_height {t} e :=
    let q := (plane_smooth c e.1).self_of_nhds
    (Complex.reCLM.contDiff.contDiffAt.comp t q).add
      ((smooth_slope c e.1 e.2).mul (Complex.imCLM.contDiff.contDiffAt.comp t q))
  hasDerivAt_height {t} e := by
    have dx : HasDerivAt (fun s => (projectedCurve c s).re) (projectedVelocity c t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_projectedCurve c e.1)
    have dy : HasDerivAt (fun s => (projectedCurve c s).im) (projectedVelocity c t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_projectedCurve c e.1)
    apply (dx.add (((smooth_slope c e.1 e.2).differentiableAt (by simp)).hasDerivAt.mul
          dy)).congr_deriv
    have k :
        (criticalDirection ∘ projectedVelocity c) t*(projectedVelocity c t).im =
          -(projectedVelocity c t).re := by
      simp only [comp_apply, criticalDirection, neg_mul, div_mul_cancel₀ _ e.2]
    linear_combination k

lemma slope_of_critical (N : RegularXY D) {u a} (e : u ∈ c.ParameterDomain)
    (w : c.parametrize u ∈ PlanarDiagram.criticalSet D a) :
    u ∈ (tangentCurve c).domain ∧ (tangentCurve c).slope u = a :=
  let p :=
    eq_criticalDirection (projectedTangent_ne_zero N c (c.parametrize_mem_source e)
        (c.parametrize_mem_support e)) ((PlanarDiagram.critical_iff c (c.parametrize_mem_source e)
          (c.parametrize_mem_support e)).1 w)
  ⟨⟨e, p.1⟩, p.2.symm⟩

end Dual

open _root_.OAI.Geometry.Skein.SignedMovie.Projection.Dual Khovanov.RegularProjection Khovanov.PlanarDiagram Khovanov.DoublePoints
variable {D : Khovanov.FramedCurve} (c : OrientedStrandChart D) {p : DiagramSpace}

lemma tangent_shearedCurve_x (a : ℝ) (v : p ∈ c.chart.source) (h : p ∈ D.support) :
    vx ((shearedCurve D a).conormal (shearedCoords a p)) = (c.chart.tangent p).det *
      shearedX a (projectedTangent c p) :=
  congrArg Prod.fst (tangent_shearedCurve a c v h)

lemma tangent_shearedCurve_y (a : ℝ) (v : p ∈ c.chart.source) (h : p ∈ D.support) :
    vy ((shearedCurve D a).conormal (shearedCoords a p)) = (c.chart.tangent p).det *
      (projectedTangent c p).im :=
  congrArg Prod.fst (congrArg Prod.snd (tangent_shearedCurve a c v h))

lemma critical_iff (a : ℝ) {p : DiagramSpace} (h : p ∈ D.support) :
    vx ((shearedCurve D a).conormal (shearedCoords a p)) = 0 ↔ p ∈
      PlanarDiagram.criticalSet D a := by
  obtain ⟨c, t⟩ := OrientedStrandChart.exists_chart h
  rw [tangent_shearedCurve_x c a t h, mul_eq_zero, or_iff_right (c.positive_det t).ne']
  exact (PlanarDiagram.critical_iff c t h).symm

private lemma hasDerivAt_mul_of_zero {f g : ℝ→ℝ} {r t : ℝ} (n : ContinuousAt f t)
    (h : HasDerivAt g r t)
    (y : g t = 0) : HasDerivAt (fun x => f x * g x) (f t * r) t := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  apply (n.tendsto.mono_left nhdsWithin_le_nhds |>.mul h).congr'
  exact .of_forall fun x=> by simp [slope,y]; ring

/-- A simple zero of `a - slope` is a Morse turn. -/
lemma nondegenerate_critical (k : IsCompact D.support) {r a : ℝ}
    (t : r ∈ (tangentCurve c).domain) (h : (tangentCurve c).slope r = a)
    (g : deriv (tangentCurve c).slope r ≠ 0) :
    (shearedCurve D a).simpleFold (shearedCoords a (c.parametrize r)) := by
  let F := tangentCurve c
  have e := c.parametrize_mem_support t.1
  let x : Space := shearedCoords a (c.parametrize r)
  obtain ⟨W, w, _, j⟩ := ((regular_shearedCurve D a k).2 x).form
    ((shearedCoords_mem ..).mpr e)
  let m : Space→ℝ := fun v => vx (fiberDeriv W (0, v))
  have l : DifferentiableAt ℝ m x :=
    (vx_contDiff (n:=∞) ((continuous_fiberDeriv w.self_of_nhds).comp x (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt
      (by simp)
  have y : ∀ᶠ v in 𝓝 x, v ∈ (shearedCurve D a).support→ m v = vx ((shearedCurve D a).conormal v) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually j).mono
      (fun _ d p => congrArg vx (d p))
  refine ⟨m, l, y, ?_⟩
  have d := c.parametrize_mem_source t.1
  let M : ℝ→ℝ := fun s => (c.chart.tangent (c.parametrize s)).det
  let Y : ℝ→ℝ := fun s => (projectedVelocity c s).im
  let q : ℝ→ℝ := fun s => m (shearedCoords a (c.parametrize s))
  have i : ContinuousAt (fun s => M s*Y s) r :=
    ((Manifold.continuousOn_tangent_det c.chart |>.continuousAt (c.chart.open_source.mem_nhds d)).comp
      (c.parametrize_td t.1).continuousAt).mul
      (Complex.imCLM.continuous.continuousAt.comp (projectedVelocity_smooth c t.1).continuousAt)
  have z := (shearedCoords a).hasFDerivAt.comp_hasDerivAt r (c.hasDerivAt_parametrize t.1)
  have b : q=ᶠ[𝓝 r] fun s => M s*Y s*(a-F.slope s) := by
    filter_upwards [z.continuousAt.eventually y, F.isOpen_domain.eventually_mem t] with s u v
    dsimp only [comp_apply] at u
    rw [show q s = _ from u ((shearedCoords_mem ..).mpr (c.parametrize_mem_support v.1)),
      tangent_shearedCurve_x c a (c.parametrize_mem_source v.1) (c.parametrize_mem_support v.1)]
    change M s * ((projectedVelocity c s).re+a*Y s) =
      M s*Y s*(a - -((projectedVelocity c s).re/Y s))
    have o : Y s ≠ 0 := v.2
    field_simp
    ring
  have rule := hasDerivAt_mul_of_zero i
    (((F.smooth_slope t).differentiableAt (by simp)).hasDerivAt.const_sub a) (sub_eq_zero.mpr h.symm)
  have a' := l.hasFDerivAt.comp_hasDerivAt r z
  rw [tangent_shearedCurve a c d e, map_smul, smul_eq_mul]
  refine mul_ne_zero (c.positive_det d).ne' ?_
  have u' :
      (fderiv ℝ m x) (shearedCoords a (c.positiveTangent (c.parametrize r))) =
        M r*Y r* -(deriv F.slope r) :=
    a'.unique (rule.congr_of_eventuallyEq b)
  rw [u']
  exact mul_ne_zero (mul_ne_zero (c.positive_det d).ne' t.2) (neg_ne_zero.mpr g)

/-- Events are all double points (both preimages) and x-critical points. -/
def events (D : Khovanov.FramedCurve) (a : ℝ) :=
  (Prod.fst '' pairs D) ∪ (PlanarDiagram.criticalSet D a)

def SeparatedEvents (D : Khovanov.FramedCurve) (a : ℝ) : Prop :=
  Disjoint (Prod.fst '' pairs D) (PlanarDiagram.criticalSet D a) ∧
  (∀ p ∈ events D a, ∀ q ∈ events D a,
     shearedX a p.1 = shearedX a q.1→p.1 = q.1) ∧
  ∀ p ∈ PlanarDiagram.criticalSet D a, (shearedCurve D a).simpleFold (shearedCoords a p)

lemma ae_separatedEvents (k : IsCompact D.support) (N : RegularXY D) :
    ∀ᵐ a : ℝ, SeparatedEvents D a := by
  have h := finite k N
  obtain ⟨G, t⟩ := k.elim_finite_subcover (fun c : OrientedStrandChart D => c.chart.source)
    (fun c => c.chart.open_source) (fun p x => mem_iUnion.mpr (OrientedStrandChart.exists_chart x))
  have cover (p : DiagramSpace) (i : p ∈ D.support) :
      ∃ c : OrientedStrandChart D, c ∈ G ∧ p ∈ c.chart.source :=
    let w := (mem_iUnion₂.mp (t i))
    let ⟨c, e, g⟩ := w
    ⟨_, e, g⟩
  have i0 : ∀ᵐ a : ℝ, Disjoint (Prod.fst '' pairs D) (PlanarDiagram.criticalSet D a) := by
    have u : ∀ᵐ a : ℝ, ∀ p ∈ pairs D, p.1 ∉ PlanarDiagram.criticalSet D a := by
      apply (ae_ball_iff h.countable).mpr
      rintro ⟨x, y⟩ w
      obtain ⟨c, i⟩ := OrientedStrandChart.exists_chart w.1.1
      rw [ae_iff]
      exact measure_mono_null (fun a e => (eq_criticalDirection
            (projectedTangent_ne_zero N c i w.1.1)
                ((PlanarDiagram.critical_iff c i w.1.1).1 (of_not_not e))).2)
              (measure_singleton (μ := volume) (criticalDirection (projectedTangent c x)))
    exact u.mono fun a g => Set.disjoint_left.mpr
      (by rintro x ⟨p, f, rfl⟩; exact g _ f)
  let S := pointPencil '' (Prod.fst '' pairs D) ∪ tangentCurve '' (G : Set (OrientedStrandChart D))
  have v : S.Countable :=
    ((h.image _).countable.image _).union (G.finite_toSet.countable.image _)
  have i1 : ∀ᵐ a : ℝ, ∀ F ∈ S, RegularSlope F a ∧ ∀ H ∈ S, DistinctHeights F H a :=
    (ae_ball_iff v).mpr fun F _ => (ae_regularSlope F).and ((ae_ball_iff v).mpr fun H _ => ae_distinctHeights F H)
  filter_upwards [i0, i1] with a i j
  refine ⟨i, ?_, ?_⟩
  · have m (p : DiagramSpace) (e : p ∈ events D a) :
        ∃ F ∈ S, ∃ t ∈ F.domain, F.slope t = a ∧ F.height t = shearedX a p.1 ∧ F.y t = p.1.im := by
      rcases e with h|h
      · exact ⟨pointPencil p, Or.inl ⟨_, h, rfl⟩, a, trivial, rfl, rfl, rfl⟩
      obtain ⟨c, w, y⟩ := cover p h.1
      have r := c.parametrize_parameter y h.1
      obtain ⟨d, g⟩ := slope_of_critical c N (c.parameter_mem y h.1) (r.symm ▸ h)
      refine ⟨tangentCurve c, Or.inr ⟨_, w, rfl⟩, _, d, g, ?_,
          congrArg (fun y : DiagramSpace => y.1.im) r⟩
      change shearedX ((tangentCurve c).slope _) (c.parametrize _).1 = _
      rw [g, r]
    intro p u q t l
    obtain ⟨F, u, s, p1, p2, p3, p4⟩ := m p u
    obtain ⟨H, t, r, q1, q2, q3, q4⟩ := m q t
    have eqy := (j _ u).2 _ t s p1 p2 _ q1 q2 (p3.trans (l.trans q3.symm))
    exact (shearedCoord_ext a).2 ⟨l, p4.symm.trans (eqy.trans q4)⟩
  intro p h
  obtain ⟨c, w, y⟩ := cover p h.1
  have r := c.parametrize_parameter y h.1
  obtain ⟨d, g⟩ := slope_of_critical c N (c.parameter_mem y h.1) (r.symm ▸ h)
  exact r ▸ nondegenerate_critical c k d g
    ((j _ (show tangentCurve c ∈ S from Or.inr ⟨_, w, rfl⟩)).1 _ d g)

def tangentDet (f g : Frame) := vx f*vy g - vx g*vy f

lemma tangentDet_shear (a : ℝ) {p q : DiagramSpace} (u : p ∈ D.support) (v : q ∈ D.support) :
    ∃ t : ℝ, 0 < t ∧ tangentDet ((shearedCurve D a).conormal (shearedCoords a p))
      ((shearedCurve D a).conormal (shearedCoords a q)) =
      t*DoublePoints.det (XY (positiveTangent D p)) (XY (positiveTangent D q)) := by
  classical
  let c := (OrientedStrandChart.exists_chart u).choose
  let d := (OrientedStrandChart.exists_chart v).choose
  have i : p ∈ c.chart.source := (OrientedStrandChart.exists_chart u).choose_spec
  have j : q ∈ d.chart.source := (OrientedStrandChart.exists_chart v).choose_spec
  refine ⟨_, mul_pos (c.positive_det i) (d.positive_det j), ?_⟩
  rw [tangentDet, tangent_shearedCurve_x c a i u, tangent_shearedCurve_y c a i u,
      tangent_shearedCurve_x d a j v, tangent_shearedCurve_y d a j v]
  have k : XY (positiveTangent D p) = projectedTangent c p := by unfold positiveTangent; rw [dite_eq_left u];rfl
  have l : XY (positiveTangent D q) = projectedTangent d q := by unfold positiveTangent; rw [dite_eq_left v];rfl
  rw [shearedX_apply, shearedX_apply, k, l, DoublePoints.det]
  ring

lemma crossingSign_shear (a : ℝ) {p q : DiagramSpace} (u : p ∈ D.support) (v : q ∈ D.support) :
    Projection.crossingOrientation ((shearedCurve D a).conormal (shearedCoords a q))
      ((shearedCurve D a).conormal (shearedCoords a p)) =
       decide (0 < DoublePoints.det (XY (positiveTangent D p)) (XY (positiveTangent D q))) := by
  obtain ⟨t, h, k⟩ := tangentDet_shear a u v
  unfold Projection.crossingOrientation tangentDet at *
  rw [decide_eq_decide, ←sub_pos, k, mul_pos_iff_of_pos_left h]

lemma generic_of_separatedEvents (N : RegularXY D) {a : ℝ} (s : SeparatedEvents D a) :
    (shearedCurve D a).generic := by
  let L := shearedCurve D a
  have un {p q} (x : p ∈ PlanarDiagram.criticalSet D a) (y : q ∈ D.support) (t : p.1 = q.1) :
      p = q :=
    not_not.mp fun r => (Set.disjoint_left.1 s.1) (show p ∈ Prod.fst '' pairs D from
     ⟨(p, q), ⟨⟨x.1, y, t⟩, r⟩, rfl⟩) x
  intro c
  let p (v : TransversePlane) := (shearedCoords a).symm (c, v)
  have i (v) : shearedCoords a (p v) = (c, v) := ContinuousLinearEquiv.apply_symm_apply ..
  have x (v w : TransversePlane) : shearedX a (p v).1 = shearedX a (p w).1 :=
    congrArg Prod.fst (i v) |>.trans (congrArg Prod.fst (i w)).symm
  have u {v w} : v ≠ w→p v ≠ p w :=
    fun n d => n (congrArg Prod.snd ((shearedCoords a).symm.injective d))
  have m {v} (t : v ∈ L.fiber c) : p v ∈ D.support := t
  have k {v} (t : v ∈ L.fiber c) (e : vx (L.conormal (c, v)) = 0) :
      p v ∈ PlanarDiagram.criticalSet D a :=
    (Projection.critical_iff a (m t)).1 (by rw [i];exact e)
  have g {v w : TransversePlane} (t : v ∈ L.fiber c) (j : w ∈ L.fiber c) (n : v ≠ w)
      (e : v.1 = w.1) :
      DoublePoint (D := D) (p v) (p w) :=
    ⟨⟨m t, m j, (shearedCoord_ext a).2 ⟨x _ _, show ((p _).1).im = ((p _).1).im from
      (congrArg (fun r : Space => r.2.1) (i v)).trans
       (e.trans (congrArg (fun r : Space => r.2.1) (i w)).symm)⟩⟩, u n⟩
  have l {b z : DiagramSpace} (t : DoublePoint (D := D) b z) : b ∈ events D a :=
    Or.inl ⟨(b, z), t, rfl⟩
  constructor
  · intro v t e
    have vt := k t e
    obtain ⟨c₀, h⟩ := OrientedStrandChart.exists_chart vt.1
    have j :=
      eq_criticalDirection (projectedTangent_ne_zero N c₀ h vt.1)
        ((PlanarDiagram.critical_iff c₀ h vt.1).1 vt)
    refine ⟨?_, (i v) ▸ s.2.2 _ vt,
      fun _ d f y => u f (un (k d y) (m t) (s.2.1 _ (Or.inr (k d y)) _ (Or.inr vt) (x _ _))), ?_⟩
    · rw [←i v, tangent_shearedCurve_y c₀ a h vt.1]; exact mul_ne_zero (c₀.positive_det h).ne' j.1
    intro b q d w n
    by_contra y
    have r := g q w y n
    have t₁ := un vt r.1.1 (s.2.1 _ (Or.inr vt) _ (l r) (x _ _))
    have t₂ := un vt r.1.2.1 (s.2.1 _ (Or.inr vt) _ (l (doublePoint_symm r)) (x _ _))
    exact r.2 (t₁.symm.trans t₂)
  intro v w t j h e
  have r := g t j h e
  constructor
  · have vn : vx ((shearedCurve D a).conormal (c, v)) ≠ 0 := fun y =>
      r.2 (un (k t y) (m j) r.1.2.2)
    have wn : vx ((shearedCurve D a).conormal (c, w)) ≠ 0 := fun y =>
      r.2 (un (k j y) (m t) r.1.2.2.symm).symm
    obtain ⟨z, d, b⟩ := tangentDet_shear a (m t) (m j)
    rw [tangentDet, i, i] at b
    have no := b ▸ mul_ne_zero d.ne' (tangent_det_ne_zero N r)
    unfold FramedCurve.slope
    intro u
    have q := (div_eq_div_iff vn wn).1 u
    exact no (by linear_combination - q)
  intro b f bv bw d dt n de
  have l' := l (g f dt n.symm de.symm)
  exact N.noTriple (m t) (m j) (m f) ⟨r.2, u bv.symm, u bw.symm⟩
      r.1.2.2 (s.2.1 _ (l r) _ l' (x _ _))

lemma exists_generic_shear (k : IsCompact D.support) (n : RegularXY D) :
    ∃ a : ℝ, (shearedCurve D a).generic :=
  (ae_separatedEvents k n).exists.imp fun _ => generic_of_separatedEvents n

end

end OAI.Geometry.Skein.SignedMovie.Projection

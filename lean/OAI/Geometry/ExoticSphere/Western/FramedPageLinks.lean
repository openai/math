import OAI.Geometry.ExoticSphere.PageFibration.IsotopicBands
import OAI.Geometry.ExoticSphere.PageFibration.OrbitVelocity
import OAI.Geometry.ExoticSphere.PageResolution.DiagramSlab

/-!
The page thickening transports framed links into a western piece. Its central slice gives the
support and framing along the node torus.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.PageCharts
open PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

open PageResolution
variable {k : Bool} {W : Manifold.Collars.OrientedManifold 3} {Z : SeamCoordinates W} {γ : Set ℂ}
variable (S : SectionCharts Z k) (a : Cutoff)

def pageThickening : Manifold.Collars.OrientedEmbedding (page 3).cylinder.inside W where
  f p := S.gluedFlow a (p.1.1, p.2.val / 4)
  preservesOrientation := by
    have k :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun t : ℝ => t / 4) :=
      Manifold.Orientation.positive_real (by fun_prop) (fun _ => by simp)
    rw [show (page 3).cylinder.inside.orientation = Manifold.Orientation.rightFirst
        (page 3).orientation
        Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
    exact Manifold.Orientation.positive_of fun x =>
      (((positive_val 3).prod (Manifold.Orientation.positive_band_val.comp k)).pointwise x).comp (S.gluedFlow_pos a x.1.2 _)
  inj := by
    intro p q e
    have h : |p.2.val / 4 - q.2.val / 4| < 1/2 := by
      rcases p.2.prop with ⟨_, _⟩
      rcases q.2.prop with ⟨_, _⟩
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨r, s⟩ := S.gluedFlow_inj a p.1.2 q.1.2
      ((mul_le_mul_of_nonneg_right (a.rate_bounds _).2 (abs_nonneg _)).trans_lt
        (by linarith)) e
    exact Prod.ext (Subtype.ext r) (Subtype.ext (by linarith))

def pagePoint (p : ℂ) := S.mark.f (0, p)

lemma pagePoint_inj : InjOn (pagePoint S) (Pages.PlanarCurves.puncturedPlane 3) := S.mark.inj

lemma pagePoint_node (y) {s} (hs : s ∈ Icc (-4 : ℝ) 4) :
    pagePoint S (S.M.centralAnnulus (y, s)) = Z.seamChart ((1, y), s) :=
  S.mark_seamChart y hs

lemma pageThickening_page (x : (page 3).X) :
    (pageThickening S a).f (x, 0) = pagePoint S x.val := by
  change S.gluedFlow a (_, (0 : ℝ)/4) = _
  rw [zero_div]
  exact S.gluedFlow_zero a x.property

lemma pageThickening_isotopy : IsotopicEmbedding (pageThickening S a) S.pageSuspension.emb :=
  IsotopicEmbedding.foot _ _ (fun x => (pageThickening_page ..).trans
    (pageThickening_page S SectionCharts.standard x).symm)

def pageLink (p : Multicurve 3 γ) : Ribbon W.toOpenManifold :=
  (line p).map (S.gluedFlow a)
    (fun _ hx => LocalDiffeoAt.immersionAt (S.gluedFlow_pos a (p.sub hx.1) _).regular)
    (by
      rintro ⟨x, t⟩ ⟨hx, ht : t = 0⟩ ⟨y, s⟩ ⟨hy, hs : s = 0⟩ e
      subst s t
      exact Prod.ext ((pagePoint_inj S) (p.sub hx) (p.sub hy)
        ((S.gluedFlow_zero a (p.sub hx)).symm.trans
          (e.trans (S.gluedFlow_zero a (p.sub hy))))) rfl)

lemma pageLink_support (p : Multicurve 3 γ) :
    (pageLink S a p).s = pagePoint S '' γ := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht : t = 0⟩, rfl⟩
    subst t
    exact ⟨x, hx, (S.gluedFlow_zero a (p.sub hx)).symm⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(x, 0), ⟨hx, rfl⟩, S.gluedFlow_zero a (p.sub hx)⟩

lemma pageLink_framing (p : Multicurve 3 γ) {x} (hx : x ∈ γ) :
    (pageLink S a p).v (pagePoint S x) = S.sectionNormal a x := by
  have h : (x, 0) ∈ (line p).s := ⟨hx, rfl⟩
  rw [pageLink, pagePoint, ← S.gluedFlow_zero a (p.sub hx), Ribbon.map_v h, line_v p _ h]
  rfl

lemma pageLink_node (p : Multicurve 3 γ) (x y) {s} (hs : s ∈ Icc (-4 : ℝ) 4) :
    Z.seamChart ((x, y), s) ∈ (pageLink S a p).s ↔ x = 1 ∧ S.M.centralAnnulus (y, s) ∈ γ := by
  rw [pageLink_support]
  constructor
  · rintro ⟨z, hz, e⟩
    have h : x = 1 := by
      change (x, y).1 = 1; rw [← Z.seamChart_x (x, y) (seamInterval_of hs), ← e]; exact S.mark.x (p.sub hz)
    subst x
    rw [← pagePoint_node S _ hs] at e
    exact ⟨rfl, pagePoint_inj S (p.sub hz) (S.M.centralAnnulus_mem _ hs) e ▸ hz⟩
  rintro ⟨rfl, h⟩
  exact ⟨_, h, pagePoint_node S _ hs⟩

private lemma pageThickening_derivative (x : (page 3).X) (u : ℝ) :
    derivAt _ W.toOpenManifold (pageThickening S a).f (x, (0 : Band)) (0, u) =
      (u/4) • S.sectionNormal a x.val := by
  let div4 (t : ℝ) := t/4
  have hT : SmoothAt R R div4 ((0 : Band).val) :=
    smoothAt_of_global (show ContDiff ℝ ∞ div4 by unfold div4; fun_prop).contMDiff _
  have h := smoothAt_of_preservesOrientation (Manifold.Orientation.positive_band_val.pointwise 0)
  have e : derivAt openBand R (div4 ∘ Subtype.val) 0 u = u/4 := by
    erw [hT.d_comp h, d_band_val, ContinuousLinearMap.comp_apply]
    erw [d_self]
    change fderiv ℝ (fun t : ℝ => t/4) 0 u = u/4
    rw [fderiv_eq_smul_deriv]; simp; ring
  have p := smoothAt_of_preservesOrientation ((positive_val 3).pointwise x)
  have g := hT.comp h
  have l : SmoothAt ((page 3).toOpenManifold.prod openBand) (ComplexPlane.prod R)
      (Prod.map Subtype.val (div4 ∘ Subtype.val)) (x, 0) :=
    (p.comp smoothAt_fst).pair (g.comp (A := (page 3).toOpenManifold.prod openBand) (x := (x, 0)) (B := openBand) (C := R) (g := div4 ∘ Subtype.val) smoothAt_snd)
  erw [(smoothAt_of_preservesOrientation (S.gluedFlow_pos a x.prop _)).d_comp l,
      ContinuousLinearMap.comp_apply,
    d_prod_apply (p := (x, 0)) p g]
  dsimp only
  rw [map_zero, e, SectionCharts.sectionNormal, ← map_smul]
  change derivAt (ComplexPlane.prod R) W.toOpenManifold _ (_, (0 : ℝ)/4) _ = _
  rw [zero_div]
  congr 1
  exact Prod.ext (smul_zero _).symm (mul_one (u/4)).symm

lemma pageLink_isotopic_to_push (p : Multicurve 3 γ) :
    Ribbon.Isotopic (pageLink S a p) ((mark p).place S.pageSuspension.emb) := by
  have fromPage {x} (hx : x ∈ γ) :
      ((⟨x, p.sub hx⟩, 0) : (slab 3).inside.X) ∈ (mark p).s :=
    (mark_mem ..).mpr ⟨hx, rfl⟩
  refine Ribbon.Isotopic.trans (b := (mark p).place (pageThickening S a))
    (Ribbon.isotopic_scale ?_ ?_) ?_
  · rw [pageLink_support, Ribbon.place_s]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, fromPage hx, pageThickening_page ..⟩
    rintro _ ⟨⟨x, t⟩, m, rfl⟩
    obtain ⟨hx, ht : t = 0⟩ := (mark_mem ..).mp m
    subst t
    exact ⟨_, hx, (pageThickening_page ..).symm⟩
  · rw [pageLink_support]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, v⟩ := mark_v _ (fromPage hx)
    refine ⟨r/4, by positivity, ?_⟩
    rw [pageLink_framing S a p hx, ← pageThickening_page S a ⟨x, p.sub hx⟩,
      Ribbon.place_v _ (fromPage hx), v, pageThickening_derivative]
  · obtain ⟨f, h, g, k⟩ := pageThickening_isotopy S a
    rw [← h, ← g]
    exact Ribbon.isotopic_place _ (fun _ _ _ => smoothAt_of_global k _)

end Western.PageCharts

end

end OAI.Geometry.ExoticSphere

module

public import OAI.DifferentialTopology.Handles.ResolutionFraming

/-! A framed stage obtained by resolving transverse double points. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

inductive StageType
/-- A stage with untwisted outgoing circles. -/
| uncapped
/-- A stage with caps at selected outgoing circles. -/
| partiallyCapped
deriving DecidableEq

def IsFreeFactor (m : StageType) (r : TorusFactor) : Prop := m =.uncapped ∨ r =.second

structure TowerStage (m : StageType) where
  surface : FramedSurface
  freeFactorUntwisted : ∀ i : surface.Outlet, IsFreeFactor m i.2 → surface.outletRotation i = 1
  cap : ScaledDisk → FramedSurface
  capsHaveNoSites : m =.partiallyCapped →∀ p ∈ surface.sites.sites, (cap p).sites.sites =∅
  boundaryMatches : m =.partiallyCapped →∀ p : surface.sites.sites, SameBoundaryGerm (cap p).attachingBoundary.chart (surface.outgoingBoundary (p,.first)).chart
  disjointCaps : m =.partiallyCapped → surface.sites.sites.PairwiseDisjoint (fun p => (cap p).interiorImage)
  disjointFromSurface : m =.partiallyCapped →∀ p ∈ surface.sites.sites, Disjoint surface.image (cap p).interiorImage

namespace TowerStage
variable {m : StageType}
def capInteriors (b : TowerStage m) : Set complexTwoSpace :=
 {x|m =.partiallyCapped ∧ ∃ p ∈ b.surface.sites.sites, x ∈ (b.cap p).interiorImage}
def interiorSupport (b : TowerStage m) : Set complexTwoSpace :=
    b.surface.interiorImage ∪ b.capInteriors

instance : Nonempty FramedSurface :=
   (empty_framedSurface (DiffeoOn.id _)).elim fun t _ => ⟨t⟩
instance nonempty_towerStage (m : StageType) : Nonempty (TowerStage m) := by
 obtain ⟨t, h, _⟩ := empty_framedSurface (DiffeoOn.id _)
 have no :∀ p ∈ t.sites.sites, False := by simp[h]
 refine ⟨⟨t, fun i => (no _ i.1.2).elim, fun _ => t, fun _ _ _ => h,
    fun _ p => (no _ p.2).elim, by simp [h], by simp [h]⟩⟩
end TowerStage

variable {f : modelSphere → complexTwoSpace} {U : Set complexTwoSpace} {C : HandleSites} {g : C.ambientSurface → complexTwoSpace} {w : C.ambientSurface × ℂ → complexTwoSpace}
  {d : ScaledDisk → ℂ → complexTwoSpace} {m : StageType}

lemma stage_and_factor_of_not_isFreeFactor {r} (n :¬IsFreeFactor m r) :
    m =.partiallyCapped ∧ r =.first := by
 cases m<;>cases r<;>simp_all [IsFreeFactor]
lemma inessential_attachingRegion :¬ IsFreeFactor .partiallyCapped .first := by simp [IsFreeFactor]

namespace EmbeddedCaps

lemma exists_framed_outlets (b : EmbeddedCaps f U g d)
    {y : C.ambientSurface× ℂ → complexTwoSpace}
    (s : C.FramedParametrization w y {i |IsFreeFactor m i.2})
    (l :∀ p ∈ C.sites, HasFramedRim C p w (d p))
    (p : ScaledDisk) (r : TorusFactor) :
    ∃ a : unitCircle → unitCircle, (∀ x, SmoothAt a x) ∧ (IsFreeFactor m r → a = 1) ∧
       ∃ t : FramedSurface, p ∈ C.sites → HasNullFrameLoop (y ∘ C.outletChart p r a) ∧
        ((¬IsFreeFactor m r) → t.sites.sites =∅ ∧ SameBoundaryGerm t.attachingBoundary.chart (y ∘ C.outletChart p r a) ∧ t.image = d p '' closedUnitDisk) := by
 by_cases e : p ∈ C.sites
 · by_cases h : IsFreeFactor m r
   · exact ⟨1, fun _ => SmoothAt.const .., fun _ => rfl, Classical.ofNonempty, fun _ =>
      ⟨s.twists (⟨p, e⟩, r) h, fun n => (n h).elim⟩⟩
   obtain ⟨j, rfl⟩ := stage_and_factor_of_not_isFreeFactor h

   obtain ⟨a, k, u, t, h1, r⟩ := exists_framed_disk (b.capEmbeddings _ e) ((l p e).congrNear e (s.fixedElsewhere (⟨p, e⟩,.first) h))
   have g : y ∘ C.outletChart p .first 1 ∘ rotateNormal a = y ∘ C.outletChart p .first a := by simp [HandleSites.outletChart, Function.comp_assoc]
   exact ⟨_, k, fun u => (h u).elim, t, by rw[←g]; exact fun _ => ⟨u, fun _ => ⟨h1, r⟩⟩⟩
 exact ⟨1, fun _ => SmoothAt.const .., fun _ => rfl, Classical.ofNonempty, fun x => (e x).elim⟩

lemma exists_towerStage (b : EmbeddedCaps f U g d) (m : StageType)
    {j : modelSphere× ℂ → complexTwoSpace}
    (h :∀ x ∈ complementaryDisk, ThickeningAt j f x)
    (k : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id)) :
   ∃ z : TowerStage m, SameBoundaryGerm z.surface.attachingBoundary.chart (j ∘ Prod.map splitSphere.stereographic id) ∧ z.interiorSupport ⊆ U := by
 obtain ⟨v, l, q, o⟩ := b.prescribe_all_rims h
 obtain ⟨y, s⟩ := C.exists_framedParametrization
    (thickeningAt_diffeoOn (K := C.surface) (fun x _ => l x) ((b.surfaceEmbedding.mono (subset_univ _)).injOn))
    {i|IsFreeFactor m i.2}
 choose yarn sky one ca art using b.exists_framed_outlets s o
 let t : FramedSurface := ⟨C, y, s.chart, k.congrNear (q.trans s.boundary), yarn, fun p _ => sky p,
    fun p i r => (art p r i).1⟩

 have base (x) (u : x ∈ t.sites.surface) : t.parametrization x = g x :=
   (s.agreesOn (show (x, 0) ∈ C.zeroSection from ⟨u, rfl⟩)).symm.trans (l x).apply_zero
 have pp (e : m =.partiallyCapped) {p} (u : p ∈ C.sites) := (art p TorusFactor.first u).2 (e ▸ inessential_attachingRegion)
 have kk (e : m =.partiallyCapped) {p} (i : p ∈ C.sites) : (ca p .first).interiorImage ⊆ d p '' closedUnitDisk :=
   fun _ m => (pp e i).2.2 ▸ m.1
 have fxi (e : m =.partiallyCapped) (p : t.sites.sites) : SameBoundaryGerm (ca p.val .first).attachingBoundary.chart (t.outgoingBoundary (p,.first)).chart :=
   (pp e p.2).2.1
 refine ⟨⟨t, fun i => one _ _, fun p => ca p .first, fun e _ i => (pp e i).1,
   fxi, fun e _ i _ j w => (b.disjointCaps i j w).mono (kk e i) (kk e j),?_
   ⟩, (q.trans s.boundary).symm,?_⟩
 · intro e p i
   refine disjoint_left.mpr ?_
   rintro z ⟨x, a, rfl⟩ u
   obtain ⟨d1, d2, c⟩ := kk e i u
   obtain ⟨v, rfl, rfl⟩ := b.intersections _ i _ _ d2 ((base x a).symm.trans c.symm)

   apply u.2
   rw [SameBoundaryGerm.framedCircle_image_eq (fxi e ⟨_, i⟩), FramedCircle.image_eq_range_circle, t.circle_outgoingBoundary]
   exact mem_range_self v
 rintro x (H|⟨e, p, i, u⟩)
 · change x ∈ t.interiorImage at H
   rw[t.interiorImage_eq_image] at H
   obtain ⟨z, w, rfl⟩ := H
   rw[base z w.1]
   exact b.interiorSubset w
 exact image_subset_iff.mpr (b.caps_mapTo _ i) (kk e i u)

end EmbeddedCaps

theorem ImmersionWithDoublePoints.stage (a : ImmersionWithDoublePoints f)
    (b : MapsTo f openHemisphere U) (o : IsOpen U)
    (m : StageType)
    {j : modelSphere× ℂ → complexTwoSpace}
    (h :∀ x ∈ complementaryDisk, ThickeningAt j f x)
    (k : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id)) :
   ∃ z : TowerStage m, SameBoundaryGerm z.surface.attachingBoundary.chart (j ∘ Prod.map splitSphere.stereographic id) ∧ z.interiorSupport ⊆ U := by
 obtain ⟨_, _, _, r⟩ := a.exists_embeddedCaps b o
 exact r.exists_towerStage m h k

end DifferentialTopology.Handles

end

end

end OAI

module

public import OAI.DifferentialTopology.Handles.StackTowers

/-! Changes of ambient coordinates for a finite tower. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {f : ambientSelfMap} {m : StageType}

lemma FramedCircle.postcompose (g : FramedCircle) (h : IsDiffeomorphism f) : HasNullFrameLoop
    (f ∘ g.chart) := by
 have p := homotopicOn_star (convex_univ.starConvex (mem_univ (0 : complexTwoSpace)))
 exact (hasNullFrameLoop_iff_join g.diffeoOn.localDiffeoAt (fun _ _ => h.localDiffeoAt _)
   ((NullhomotopicIn.to p.swap trivial).front g.continuous_circle.continuousOn (mapsTo_univ ..))).mpr g.nullFrameLoop

def FramedCircle.map (g : FramedCircle) (h : IsDiffeomorphism f) : FramedCircle :=
    ⟨_, g.diffeoOn.join (h.diffeoOn univ) (mapsTo_univ ..), g.postcompose h⟩

namespace FramedSurface

def map (t : FramedSurface) (h : IsDiffeomorphism f) : FramedSurface where
  sites := t.sites
  chart := f ∘ t.chart
  diffeoOn := t.diffeoOn.join (h.diffeoOn univ) (mapsTo_univ ..)
  boundaryFraming := t.attachingBoundary.postcompose h
  twists := t.twists
  smoothTwists := t.smoothTwists
  outletFraming p i r := (t.outgoingBoundary (⟨p, i⟩, r)).postcompose h

lemma map_image (t : FramedSurface) (h : IsDiffeomorphism f) : (t.map h).image = f '' t.image :=
   image_comp f t.parametrization t.sites.surface

lemma map_interiorSupport (t : FramedSurface) (h : IsDiffeomorphism f) :
    (t.map h).interiorImage = f '' t.interiorImage := by
 rw[interiorImage, t.map_image h, interiorImage, image_sdiff h.bijective.1]
 rw [FramedCircle.support, FramedCircle.support]
 change _\((f ∘ t.attachingBoundary.chart) '' attachingCircle) = _; rw[image_comp]
end FramedSurface

namespace TowerStage
variable (r : TowerStage m) (h : IsDiffeomorphism f)

def map : TowerStage m where
 surface := r.surface.map h
 freeFactorUntwisted := r.freeFactorUntwisted
 cap p := (r.cap p).map h
 capsHaveNoSites := r.capsHaveNoSites
 boundaryMatches e p := EventuallyEq.fun_comp (r.boundaryMatches e p) f
 disjointCaps := by
   intros e i v j w d
   rw [Function.onFun, FramedSurface.map_interiorSupport, FramedSurface.map_interiorSupport]
   exact disjoint_image_of_injective h.bijective.1 (r.disjointCaps e v w d)
 disjointFromSurface := by
   intros e p i
   rw [FramedSurface.map_image, FramedSurface.map_interiorSupport]
   exact disjoint_image_of_injective h.bijective.1 (r.disjointFromSurface e p i)

lemma map_W : (r.map h).support = f '' r.support := by
 by_cases u : m =.partiallyCapped
 · rw [(r.map h).support_eq_caps_union u, r.support_eq_caps_union u, image_union]
   dsimp only [map]
   simp only [image_iUnion, FramedSurface.map_image]; rfl
 rw [r.support_of_single_sheet u, (r.map h).support_of_single_sheet u]; exact r.surface.map_image h
end TowerStage

namespace Tower
def map (x : Tower) (h : IsDiffeomorphism f) : Tower :=
 match x with
 | .terminal g =>.terminal (g.map h)
 | .attach r a =>.attach (r.map h) fun i => (a i).map h
lemma map_attachingBoundary (x : Tower) (h : IsDiffeomorphism f) :
    (x.map h).attachingBoundary.chart = f ∘ x.attachingBoundary.chart := by
 cases x<;>rfl

lemma map_W (x : Tower) (h : IsDiffeomorphism f) : (x.map h).support = f '' x.support := by
 induction x with
 | terminal g => exact image_comp f g.chart attachingCircle
 | attach r a ih =>
   rw [map, support, support, image_union, image_iUnion, r.map_W]
   exact congrArg _ (Set.iUnion_congr ih)
lemma map_interiorSupport (x : Tower) (h : IsDiffeomorphism f) :
    (x.map h).interiorSupport = f '' x.interiorSupport := by
 rw [interiorSupport, x.map_W, interiorSupport, image_sdiff h.bijective.1, FramedCircle.support, FramedCircle.support, x.map_attachingBoundary, image_comp]

variable {x : Tower}
lemma Admissible.admissible_image (o : x.Admissible) (h : IsDiffeomorphism f) :
    (x.map h).Admissible := by
 induction x with
 | terminal g => exact admissible_leaf
 | attach r a ih =>
   rw[Tower.map]
   apply Admissible.make (r := r.map h) (fun i => ih i (o.sub i))
   · intro i
     rw[map_attachingBoundary]
     exact EventuallyEq.fun_comp (o.entry i) f
   · intro i
     rw[r.map_W]

     rw [map_interiorSupport]
     exact disjoint_image_of_injective h.bijective.1 (o.interior_disjoint i)
   intro i j k
   rw [map_interiorSupport, map_interiorSupport]; exact disjoint_image_of_injective h.bijective.1 (o.apart k)

lemma hasLevels_map {l} (t : x.HasLevels l) (h : IsDiffeomorphism f) : (x.map h).HasLevels l := by
 induction x generalizing l with
 | terminal => rw[depth_leaf_iff] at t; simp[map, t]
 | attach r a ih =>
    obtain ⟨v, rfl, o⟩ := t
    exact depth_attach.mpr ⟨rfl, fun i => ih _ (o i)⟩

end Tower

end DifferentialTopology.Handles

end

end

end OAI

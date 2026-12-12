import OAI.Geometry.Skein.Cylinder.LabeledStacks

/-!
The number of positively oriented marked points is preserved by transport of a configuration along a
placement.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation Set FramedFamily
open EnhancedSewing PhasedTangle TangleCategory

variable {ι : Type} {A : ι → Manifold.Collars.OrientedManifold 2}
  {X Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode}

def positiveCount (Y : Manifold.Collars.OrientedManifold 2) (p : Configuration Y) : ℤ :=
  (p.sites.filter (positiveAt p ·)).card

lemma site_back (e : Manifold.Collars.OrientedEmbedding X Y) (p : Configuration X)
    (q : Configuration Y)
    (he : pullFrame X.toOpenManifold e.f q.w = p.w) (x : X.X) :
    e.f x ∈ q.sites ↔ x ∈ p.sites := by
  change e.f x ∈ (q.sites : Set Y.X) ↔ x ∈ (p.sites : Set X.X)
  rw [← spot_support, ← spot_support, ← (place_here e x).supp_iff, he]

lemma plusSite_back (e : Manifold.Collars.OrientedEmbedding X Y) (p : Configuration X)
    (q : Configuration Y)
    (he : pullFrame X.toOpenManifold e.f q.w = p.w) {x : X.X} (hx : x ∈ p.sites) :
    positiveAt q (e.f x) = positiveAt p x := by
  classical
  have hy := (site_back e p q he x).mpr hx
  have l : p.atSite x hx =
      (AtlasOrientation.derivativeEquiv (e.preservesOrientation.regular x)).trans (q.atSite (e.f x) hy) := by
    have h := congrFun he x
    rw [pullFrame_eq, FramedPoints.w, dite_eq_left hy, FramedPoints.w, dite_eq_left hx] at h
    refine DFunLike.ext _ _ fun v => ?_
    exact DFunLike.congr_fun h.symm v
  apply Bool.eq_iff_iff.mpr
  rw [positiveAt, positiveAt, decide_eq_true_eq, decide_eq_true_eq]
  have s : map (p.atSite x hx) 2 (X.orientation.field x) =
      map (q.atSite (e.f x) hy) 2 (Y.orientation.field (e.f x)) := by
    rw [l, ← map_trans, e.preservesOrientation.preserves x]
  exact ⟨fun ⟨_, h⟩ => ⟨hx, s.trans h⟩, fun ⟨_, h⟩ => ⟨hy, s.symm.trans h⟩⟩

lemma DisjointPlacements.Sets.positiveCount_eq [Fintype ι] {m : DisjointPlacements A Y}
    {p : ∀ i, Configuration (A i)} {q : Configuration Y} (h : m.Sets p q) :
    Cylinder.positiveCount Y q = ∑ i, Cylinder.positiveCount (A i) (p i) := by
  unfold Cylinder.positiveCount
  simp only [← Finset.sum_boole]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun t _ => (m.e t.1).f t.2) ?_ ?_ ?_ ?_
  · rintro ⟨i, x⟩ hix
    exact (site_back _ _ _ (h.read i) x).mpr (Finset.mem_sigma.mp hix).2
  · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ e
    change (m.e i).f x = (m.e j).f y at e
    have he : i = j := by_contradiction fun ne =>
      disjoint_left.mp (m.disjointImages ne) ⟨x, e⟩ ⟨y, rfl⟩
    subst j
    cases (m.e i).inj e; rfl
  · intro y hy
    have hs : y ∈ support q.w := by rw [spot_support]; exact hy
    obtain ⟨i, x, rfl⟩ := mem_iUnion.mp (show y ∈ m.images from
      by_contradiction fun ho => hs (h.off ho))
    exact ⟨⟨i, x⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, (site_back _ _ _ (h.read i) x).mp hy⟩, rfl⟩
  · rintro ⟨i, x⟩ hix
    simp only [plusSite_back _ _ _ (h.read i) (Finset.mem_sigma.mp hix).2]

lemma DisjointPlacements.positiveCount_conf [Fintype ι] (m : DisjointPlacements A Y)
    (p : ∀ i, Configuration (A i)) :
    Cylinder.positiveCount Y (m.conf p) = ∑ i, Cylinder.positiveCount (A i) (p i) :=
  (m.sets p).positiveCount_eq

lemma positiveCount_pushConfig (e : Manifold.Collars.OrientedEmbedding X Y) (p : Configuration X) :
    Cylinder.positiveCount Y (pushConfig e p) = Cylinder.positiveCount X p := by
  unfold pushConfig
  simpa only [Fintype.sum_unique] using (DisjointPlacements.single e).positiveCount_conf
    (fun _ => p)

lemma positive_pushLabel (e : Manifold.Collars.OrientedEmbedding X Y) (p : SurfacePoints h X) :
    EnhancedSewing.positiveCount (Y := Y) (pushLabel e p) = EnhancedSewing.positiveCount
      (Y := X) p :=
  positiveCount_pushConfig e p.points

end

end OAI.Geometry.Skein.Cylinder

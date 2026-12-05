module

public import OAI.DifferentialTopology.Handles.AttachTrace
public import OAI.DifferentialTopology.Handles.Batches
public import OAI.DifferentialTopology.Handles.CancellationModel

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {p q n m : ℕ} {I W M X : Type}

abbrev unitEuclideanDisk (n : ℕ) := unitDisk (euclidean n)
abbrev euclideanThickenedBlock (p q : ℕ) := thickenedBlock (euclidean p) (euclidean q)

structure CompatibleCollar (t : timeParameter) (c : unitEuclideanDisk p → unitEuclideanSphere (p+1))
    (e : diskCylinder (euclidean p) ≃ₜ unitEuclideanDisk (p+1)) : Prop where
  face : ∀ z, e (z, t) = sphereToDisk (c z)
  side : ∀ z, e z ∈ range sphereToDisk ↔ z.1 ∈ range sphereToDisk ∨ isEndpoint z.2

lemma exists_compatibleCollar {t : timeParameter} (d : isEndpoint t)
    {c b : unitEuclideanDisk p → unitEuclideanSphere (p+1)}
    (a : CompactPushout sphereToDisk sphereToDisk c b) :
    ∃ e, CompatibleCollar t c e := by
  obtain ⟨k, w⟩ : ∃ k, CoversBoundary (E := euclidean p) t k := by
    rcases d with rfl|rfl
    · exact coversBoundary_top
    · exact coversBoundary_bottom
  obtain ⟨l, r, m⟩ := diskCylinder_boundary d w
  have h : range (sphereToDisk ∘ c) ∪ range (sphereToDisk ∘ b) = range sphereToDisk := by
    rw [range_comp, range_comp,← image_union, show range c ∪ range b = univ
      from eq_univ_of_forall a.cover, image_univ]
  have u := (RadialBody.disk (euclidean (p+1))).compactRadialBody
  rw [← h] at u
  obtain ⟨e, he, hk⟩ := r.double u l
    (a.toGluedEmbeddings.comp (continuousInjection_sphereToDisk (euclidean (p+1))))
  refine ⟨e, he,?_⟩
  intro z; rw [← m,← h,← show _ = sphereToDisk ∘ c from funext he,
    ← show _ = sphereToDisk ∘ b from funext hk]
  simp [Set.mem_range]

abbrev uniformBlocks (I : Type) (m n : ℕ) := handleBlocks (constantIndex I m) (constantIndex I n)

def lowerCollarMap (a : diskCylinder (euclidean q) → unitEuclideanDisk (q+1))
    (w : I × euclideanThickenedBlock p q) : uniformBlocks I (q+1) p :=
  ⟨w.1, a (w.2.1.2, w.2.2), w.2.1.1⟩
def upperCollarMap (a : diskCylinder (euclidean p) → unitEuclideanDisk (p+1))
    (w : I × euclideanThickenedBlock p q) : uniformBlocks I (p+1) q :=
  ⟨w.1, a (w.2.1.1, w.2.2), w.2.1.2⟩

lemma mem_beltFaces_iff (w : uniformBlocks I m p) :
    w ∈ range (beltFaces (constantIndex I m) (constantIndex I p)) ↔ w.2.2 ∈ range sphereToDisk := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v.2.1, rfl⟩
  rintro ⟨v, d⟩
  rcases w with ⟨i, z⟩
  refine ⟨⟨i, v, z.1⟩, congr_arg (Sigma.mk i) (Prod.ext rfl d)⟩

lemma mem_attachingFaces_iff (w : uniformBlocks I m p) :
    w ∈ range (attachingFaces (constantIndex I m) (constantIndex I p)) ↔ w.2.1 ∈ range sphereToDisk := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v.2.1, rfl⟩
  rintro ⟨v, d⟩
  rcases w with ⟨i, z⟩
  refine ⟨⟨i, v, z.2⟩, congr_arg (Sigma.mk i) (Prod.ext d rfl)⟩

variable [Finite I] [TopologicalSpace I] [DiscreteTopology I]

lemma exists_lower_homeomorph (e : diskCylinder (euclidean q) ≃ₜ unitEuclideanDisk (q+1)) :
    ∃ u : I × euclideanThickenedBlock p q ≃ₜ uniformBlocks I (q+1) p, ⇑u = lowerCollarMap e := by
  let f (z : uniformBlocks I (q+1) p) : I × euclideanThickenedBlock p q :=
    (z.1, ((z.2.2, (e.symm z.2.1).1), (e.symm z.2.1).2))
  have i : LeftInverse f (lowerCollarMap e) := by intro z; simp [f, lowerCollarMap]
  have j : LeftInverse (lowerCollarMap e) f := by rintro ⟨v, x, y⟩; simp [f, lowerCollarMap]
  obtain ⟨w, b⟩ := ContinuousInjection.exists_homeomorph (f := f)
    ⟨continuous_sigma fun _ => continuous_const.prodMk
        ((continuous_snd.prodMk (e.symm.continuous.comp continuous_fst).fst).prodMk
         (e.symm.continuous.comp continuous_fst).snd), j.injective⟩ i.surjective
  exact ⟨w.symm, funext fun z => w.symm_apply_eq.mpr (by rw [b, i])⟩

lemma exists_upper_homeomorph (e : diskCylinder (euclidean p) ≃ₜ unitEuclideanDisk (p+1)) :
    ∃ u : I × euclideanThickenedBlock p q ≃ₜ uniformBlocks I (p+1) q, ⇑u = upperCollarMap e := by
  obtain ⟨u, h⟩ := exists_lower_homeomorph (I := I) (p := q) e
  let f := (Homeomorph.refl I).prodCongr ((Homeomorph.prodComm (unitEuclideanDisk p) (unitEuclideanDisk q)).prodCongr
    (.refl timeParameter))
  refine ⟨f.trans u, funext fun z => ?_⟩
  change u (f z) = _
  rw [h]
  rfl
variable
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace M] [CompactSpace M] [T2Space M]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]

abbrev uniformAttachingRegions (I : Type) (m p : ℕ) :=
    attachingRegions (constantIndex I m) (constantIndex I p)

variable {x : X → W} {y : M → W}

abbrev capMaps (n : ℕ) := unitEuclideanDisk n → unitEuclideanSphere (n+1)
abbrev cylinderHomeomorphisms (n : ℕ) := diskCylinder (euclidean n) ≃ₜ unitEuclideanDisk (n+1)

omit [CompactSpace W] [T2Space W] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X] in
lemma lowerCover_of_collar
    {h : uniformAttachingRegions I (q+1) p → M} {s : uniformAttachingRegions I p (q+1) → X}
    {u : uniformBlocks I (q+1) p → W}
    {c : capMaps q} {e : cylinderHomeomorphisms q}
    (v : CompatibleCollar 1 c e)
    (a : CompactPushout s (beltFaces _ _) x u)
    (b : CompactPushout h (attachingFaces _ _) y u) :
    LowerCover x y (u ∘ lowerCollarMap e) := by
  obtain ⟨d, r⟩ := exists_lower_homeomorph (I := I) (p := p) e
  refine ⟨a.leftInjection, fun z => ?_, fun z => ?_, fun i z => ?_, fun i z => ?_⟩
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact a.cover _
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact b.cover _
  · rw [comp_apply, a.range_iff, mem_beltFaces_iff]; rfl
  · rw [comp_apply, b.range_iff, mem_attachingFaces_iff]
    exact v.side (z.1.2, z.2)

omit [CompactSpace W] [T2Space W] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X] in
lemma upperCover_of_pushout
    {h : uniformAttachingRegions I (p+1) q → M} {s : uniformAttachingRegions I q (p+1) → X}
    {u : uniformBlocks I (p+1) q → W}
    {c : capMaps p} {e : cylinderHomeomorphisms p}
    (v : CompatibleCollar 0 c e)
    (a : CompactPushout s (beltFaces _ _) x u)
    (b : CompactPushout h (attachingFaces _ _) y u) :
    UpperCover x y (u ∘ upperCollarMap e) := by
  obtain ⟨d, r⟩ := exists_upper_homeomorph (I := I) (q := q) e
  refine ⟨a.leftInjection, fun z => ?_, fun z => ?_, fun i z => ?_, fun i z => ?_⟩
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact a.cover _
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact b.cover _
  · rw [comp_apply, a.range_iff, mem_beltFaces_iff]; rfl
  · rw [comp_apply, b.range_iff, mem_attachingFaces_iff]
    exact v.side (z.1.1, z.2)

end DifferentialTopology.Handles

end

end

end OAI

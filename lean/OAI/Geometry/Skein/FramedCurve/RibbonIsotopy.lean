import OAI.Geometry.Skein.FramedCurve.Union
import OAI.Geometry.Skein.FramedFamily.CompactIsotopies

/-!
Compact isotopies move ribbons. A ribbon supported in disjoint open sets splits into ribbons on
those sets.
-/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Skein.FramedFamily Skein.FramedCurve
open Manifold.Gluing Manifold.Surface
open Set Function Filter _root_.Topology

namespace Skein.FramedFamily.CompactIsotopy
variable {n m : ℕ} {A : OpenManifold n}

private def prodRightDiffeo (C : OpenManifold m) (f : Diffeo A A) :
    Diffeo (C.prod A) (C.prod A) where
  toEquiv := Equiv.prodCongr (Equiv.refl _) f.toEquiv
  contMDiff_toFun := fun _ =>
    (smoothAt_fst.pair ((localDiffeoAt_diffeo f _).smoothAt.comp smoothAt_snd)).atPoint
  contMDiff_invFun := fun _ =>
    (smoothAt_fst.pair ((localDiffeoAt_diffeo f.symm _).smoothAt.comp smoothAt_snd)).atPoint

def prodRight (C : OpenManifold m) [CompactSpace C.X] (p : FramedFamily.CompactIsotopy A) :
    FramedFamily.CompactIsotopy (C.prod A) where
  f t := prodRightDiffeo C (p.f t)
  start := funext fun x => Prod.ext rfl (congrFun p.start x.2)
  smooth := fun z => (smoothAt_snd.fst.pair ((p.smoothAt _).comp (smoothAt_fst.pair smoothAt_snd.snd))).atPoint
  support := by
    obtain ⟨K, k, h⟩ := p.support
    exact ⟨univ ×ˢ K, isCompact_univ.prod k,
      fun t x n => Prod.ext rfl (h _ (fun i => n ⟨trivial, i⟩))⟩

end Skein.FramedFamily.CompactIsotopy

namespace Skein.FramedCurve.Ribbon
variable {m : ℕ} {M : OpenManifold m}

lemma map_identity [T2Space M.X] (a : Ribbon M)
    {f : M.X → M.X} (e : f = id) {i : ∀ x ∈ a.s, ImmersionAt M M f x} {j} :
    a.map f i j = a := by
  subst f
  refine Ribbon.ext (by rw [map_s, image_id]) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [map_v hx, d_id]
  rfl

lemma exists_isotopic_image [T2Space M.X] (a : Ribbon M) (p : FramedFamily.CompactIsotopy M) :
    ∃ b, Isotopic a b ∧ b.s = (p.f 1) '' a.s := by
  have m := a.isotopic_map
    (fun _ _ _ _ => p.smoothAt _) (fun _ _ _ _ => (p.localDiffeoAt _ _).immersionAt)
    (fun t _ => (p.f t).injective.injOn)
  erw [map_identity a p.start] at m
  exact ⟨_, m, map_s⟩

lemma usual_miss [SecondCountableTopology M.X]
    (a : Ribbon M) (g : M.X → ℂ) :
    ∀ᶠ p in haarAE ℂ, ∀ y, (y ∈ a.s ∧ SmoothAt M smoothPlane g y) → g y ≠ p := by
  apply haarAE_local _ g
  rintro x ⟨hx, sg⟩
  obtain ⟨f, t, rfl, sf, m⟩ := a.interiorPoint x hx
  let U := {z | SmoothAt R smoothPlane (g ∘ f) z}
  have k : f '' U ∈ 𝓝[a.s] (f t) := by
    rw [← m]
    exact image_mem_map (sg.comp sf.smoothAt).near
  obtain ⟨u, hu, d⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp k
  refine ⟨u, hu, ?_⟩
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  filter_upwards [haarAE_regular smoothPlane.atlas.dim R (g ∘ f)] with p hp
  rintro y hy ⟨m, _⟩ e
  obtain ⟨z, hz, rfl⟩ := d ⟨hy, m⟩
  have r := LinearMap.finrank_le_finrank_of_surjective
    (show Surjective (derivAt R smoothPlane (g ∘ f) z).toLinearMap from hp z e hz)
  rw [R.atlas.dim, smoothPlane.atlas.dim] at r
  omega

lemma place_range {X Y : Manifold.Collars.OrientedManifold m} (a : Ribbon Y.toOpenManifold)
    (f : Manifold.Collars.OrientedEmbedding X Y)
    (h : a.s ⊆ range f.f) : ∃ b : Ribbon X.toOpenManifold, b.place f = a := by
  rcases a.s.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · exact ⟨empty _, by rw [place_empty]; exact Ribbon.ext e.symm (fun _ u => u.elim)⟩
  have : T2Space X.X := X.hausdorff
  have : Nonempty X.X := (h hx).nonempty
  let g := invFun f.f
  have l : LeftInverse g f.f := leftInverse_invFun f.inj
  have gp (y) (hy : y ∈ a.s) : LocalDiffeoAt Y.toOpenManifold X.toOpenManifold g y := by
    obtain ⟨z, rfl⟩ := h hy
    exact (placeHere f z).of_left (Eventually.of_forall l)
  have q (y) (hy : y ∈ a.s) : f.f ∘ g =ᶠ[𝓝 y] id := by
    obtain ⟨z, rfl⟩ := h hy
    rw [← (placeHere f z).map]
    exact eventually_map.mpr (Eventually.of_forall (fun z => congrArg f.f (l z)))
  have j : InjOn g a.s := (show LeftInvOn f.f g a.s from
    fun y hy => (q y hy).eq_of_nhds).injOn
  let b := a.map g (fun y hy => (gp y hy).immersionAt) j
  refine ⟨b, Ribbon.ext ?_ ?_⟩
  · unfold b
    rw [place_s, map_s, ← image_comp,
      image_congr (g := id) (fun y hy => (q y hy).eq_of_nhds), image_id]

  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [place_v f (show g y ∈ b.s from ⟨_, hy, rfl⟩)]
    unfold b
    rw [map_v hy,
      ← ContinuousLinearMap.comp_apply,
      ← (placeHere f _).smoothAt.d_comp (gp y hy).smoothAt,
      d_congr (q y hy), d_id,
      show f.f (g y) = y from (q y hy).eq_of_nhds]
    rfl

end Skein.FramedCurve.Ribbon

namespace Skein.FramedCurve.Ribbon

variable {n : ℕ} {M : OpenManifold n} {ι : Type*}

/-- Splitting by disjoint opens. -/
lemma partition (a : Ribbon M) (u : ι → Set M.X)
    (o : ∀ i, IsOpen (u i)) (d : Pairwise (fun i j => Disjoint (u i) (u j)))
    (h : a.s ⊆ ⋃ i, u i) :
    ∃ b : ι → Ribbon M, (∀ i, (b i).s ⊆ u i) ∧
      a.penGraph = ⋃ i, (b i).penGraph := by
  have compact (i) : IsCompact (a.s ∩ u i) := by
    let v := ⋃ j : {j // j ≠ i}, u j
    have e : a.s ∩ u i = a.s \ v := by
      apply Subset.antisymm
      · rintro x ⟨hx, m⟩
        refine ⟨hx, fun y => ?_⟩
        obtain ⟨j, w⟩ := mem_iUnion.mp y
        exact Set.disjoint_left.mp (d j.property) w m
      · rintro x ⟨hx, m⟩
        obtain ⟨j, w⟩ := mem_iUnion.mp (h hx)
        by_cases e : j = i
        · exact ⟨hx, e ▸ w⟩
        exact (m (mem_iUnion.mpr ⟨⟨j, e⟩, w⟩)).elim
    rw [e]
    exact a.compact.diff (isOpen_iUnion (fun j => o j))

  have mid (i) (x) (hx : x ∈ a.s ∩ u i) : InteriorPoint M (a.s ∩ u i) x := by
    apply (a.interiorPoint x hx.1).congr
    filter_upwards [(o i).mem_nhds hx.2] with y hy using
      propext (show y ∈ a.s ↔ y ∈ a.s ∧ y ∈ u i from (and_iff_left hy).symm)
  have cs (i) : CompactCurve M (a.s ∩ u i) := ⟨compact i, fun x hx => .inl (mid i x hx)⟩
  let b i := ofTransverseField _ _ (a.transverseField.sub (cs i) inter_subset_left) (mid i)
  refine ⟨b, fun _ => inter_subset_right, ?_⟩
  apply Subset.antisymm
  · rintro p ⟨hp, e⟩
    obtain ⟨i, m⟩ := mem_iUnion.mp (h hp)
    exact mem_iUnion.mpr ⟨i, ⟨hp, m⟩, e.trans (ofTransverseField_v (show p.1 ∈ a.s ∩
            u i from ⟨hp, m⟩)).symm⟩
  · refine iUnion_subset (fun i => ?_)
    rintro p ⟨hp, e⟩
    exact ⟨hp.1, e.trans (ofTransverseField_v hp)⟩

end Skein.FramedCurve.Ribbon

end

end OAI.Geometry

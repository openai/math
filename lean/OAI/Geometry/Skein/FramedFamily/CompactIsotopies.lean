import OAI.Geometry.Manifold.Collars.SupportedReparametrization

/-!
A compactly supported isotopy on an open submanifold extends to the ambient manifold by the
identity.
-/

namespace OAI.Geometry.Skein.FramedFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function _root_.Topology _root_.Manifold
open scoped ContDiff

variable {k m n : ℕ} {A : OpenManifold k} {B : OpenManifold m} {P : OpenManifold n}

lemma smooth_symm {f : P.X → Diffeo A B}
    (h : (P.prod A).atlas.SmoothMap B.atlas (fun z => f z.1 z.2)) :
    (P.prod B).atlas.SmoothMap A.atlas (fun z => (f z.1).symm z.2) := by
  rintro ⟨p, y⟩
  obtain ⟨x, rfl⟩ := (f p).surjective y
  let g := fun z : P.X × B.X => (z.1, (f z.1).symm z.2)
  have s : SmoothAt (P.prod A) B (fun z => f z.1 z.2) (p, x) :=
    Eventually.of_forall h
  have t := s.localDiffeoAt_over (localDiffeoAt_diffeo (f p) x)
  have r := t.of_left (g := g)
    (Eventually.of_forall fun z => Prod.ext rfl ((f z.1).symm_apply_apply _))
  exact r.smoothAt.snd.atPoint

/-- Compactly supported smooth isotopy. -/
structure CompactIsotopy (A : OpenManifold k) where
  f : ℝ → Diffeo A A
  start : (f 0 : A.X → A.X) = id
  smooth : (R.prod A).atlas.SmoothMap A.atlas (fun z => f z.1 z.2)
  support : ∃ s, IsCompact s ∧ ∀ t, EqOn (f t) id sᶜ

namespace CompactIsotopy
variable (r : CompactIsotopy A)

lemma localDiffeoAt (t x) : LocalDiffeoAt A A (r.f t) x := localDiffeoAt_diffeo _ x

lemma smoothAt (z) : SmoothAt (R.prod A) A (fun z => r.f z.1 z.2) z :=
  Eventually.of_forall r.smooth

lemma smooth_rev :
    (R.prod A).atlas.SmoothMap A.atlas (fun z => (r.f z.1).symm z.2) :=
  smooth_symm r.smooth

def refl (A : OpenManifold k) : CompactIsotopy A where
  f _ := Diffeomorph.refl ..
  start := rfl
  smooth := contMDiff_snd
  support := ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

def symm : CompactIsotopy A where
  f t := (r.f t).symm
  start := funext fun x =>
    (r.f 0).injective (((r.f 0).apply_symm_apply _).trans (congrFun r.start x).symm)
  smooth := r.smooth_rev
  support := by
    obtain ⟨s, hs, e⟩ := r.support
    exact ⟨s, hs, fun t _ hx =>
      (r.f t).injective (((r.f t).apply_symm_apply _).trans (e t hx).symm)⟩

def trans (p : CompactIsotopy A) : CompactIsotopy A where
  f t := (r.f t).trans (p.f t)
  start := by change (p.f 0 : A.X → A.X) ∘ (r.f 0) = _; rw [r.start,p.start,id_comp]
  smooth := p.smooth.comp (contMDiff_fst.prodMk r.smooth)
  support := by
    obtain ⟨s, hs, e⟩ := r.support
    obtain ⟨u, hu, d⟩ := p.support
    refine ⟨s ∪ u, hs.union hu, fun t x hx => ?_⟩
    exact (congrArg (p.f t) (e t (show x ∈ _ from fun h => hx (.inl h)))).trans
      (d t (show x ∈ _ from fun h => hx (.inr h)))

open Manifold.Collars.ExtendByIdentity
variable {i : A.X → B.X} [T2Space B.X]
variable (l : ∀ x, LocalDiffeoAt A B i x) (hi : Injective i)
include l hi

private def patch (t : ℝ) : Diffeo B B :=
  IsLocalDiffeomorph.diffeomorphOfBijective (f := extend i (r.f t))
    (by
      obtain ⟨s, hs, e⟩ := r.support
      exact regular (X := A) (Y := B) l hi
        (hs.image (LocalDiffeoAt.global l).contMDiff.continuous).isClosed (r.f t).isLocalDiffeomorph (fun _ h => e t h))
    ⟨inj hi (r.f t).injective, surjective hi (r.f t).surjective⟩

def embed : CompactIsotopy B where
  f := r.patch l hi
  start := by
    funext y
    change extend i (r.f 0) y = y
    by_cases h : y ∈ range i
    · obtain ⟨x, rfl⟩ := h; rw [inside hi, r.start]; rfl
    · exact outside y h
  smooth := by
    obtain ⟨s, hs, e⟩ := r.support
    exact family (X := A) (Y := B) (P := R) l hi (fun t => r.f t)
      (hs.image (LocalDiffeoAt.global l).contMDiff.continuous).isClosed r.smooth (fun t _ h => e t h)
  support := by
    obtain ⟨s, hs, e⟩ := r.support
    exact ⟨i '' s, hs.image (LocalDiffeoAt.global l).contMDiff.continuous,
      fun t _ hx => off (f := r.f t) hi (fun _ h => e t h) hx⟩

lemma embed_inside (t x) : (r.embed l hi).f t (i x) = i (r.f t x) :=
  inside hi (r.f t) x

lemma embed_off {y} (hy : y ∉ range i) :
    ∀ᶠ z in 𝓝 y, ∀ t, (r.embed l hi).f t z = z := by
  obtain ⟨s, hs, e⟩ := r.support
  have h := (hs.image (LocalDiffeoAt.global l).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
    (show y ∉ i '' s from fun h => hy (image_subset_range _ _ h))
  exact mem_of_superset h (fun _ hz t => off (f := r.f t) hi (fun _ h => e t h) hz)

end CompactIsotopy

end

end OAI.Geometry.Skein.FramedFamily

/-! Compact isotopy of sets within a prescribed region. -/

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Skein.FramedFamily Set Function Filter
open scoped _root_.Topology

variable {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
variable {p q : CompactIsotopy A} {s t u : Set A.X}

namespace Skein.FramedFamily.CompactIsotopy

def Within (p : CompactIsotopy A) (s : Set A.X) : Prop :=
 ∃ K, K ⊆ s ∧ IsCompact K ∧ ∀ t, EqOn (p.f t) id Kᶜ

lemma Within.mono (h : p.Within s) (l : s ⊆ t) : p.Within t :=
 let ⟨_, m, c, g⟩ := h; ⟨_, m.trans l, c, g⟩

lemma Within.fixed (h : p.Within s) (t) : EqOn (p.f t) id sᶜ :=
 let ⟨_, m, _, g⟩ := h; (g t).mono (compl_subset_compl.mpr m)

lemma Within.near [T2Space A.X] (h : p.Within s) :
    ∀ᶠ x in 𝓝ˢ sᶜ, ∀ t, p.f t x = x := by
 obtain ⟨K, l, c, f⟩ := h
 exact eventually_of_mem (c.isClosed.isOpen_compl.mem_nhdsSet.mpr
    (compl_subset_compl.mpr l)) (fun _ hx t => f t hx)

lemma within_refl : (refl A).Within s :=
 ⟨∅, empty_subset _, isCompact_empty, fun _ _ _ => rfl⟩

lemma Within.symm (h : p.Within s) : p.symm.Within s :=
 let ⟨_, l, c, f⟩ := h
 ⟨_, l, c, fun t _ hy =>
   (p.f t).injective (((p.f t).apply_symm_apply _).trans (f t hy).symm)⟩

lemma Within.trans (h : p.Within s) (g : q.Within s) : (p.trans q).Within s := by
 obtain ⟨_, l, c, f⟩ := h; obtain ⟨_, m, d, r⟩ := g
 exact ⟨_, union_subset l m, c.union d, fun t _ hy =>
    (congrArg (q.f t) (f t (fun x => hy (Or.inl x)))).trans
      (r t (fun x => hy (Or.inr x)))⟩

lemma Within.maps (h : p.Within s) (t) : MapsTo (p.f t) s s := by
 intro x hx
 by_contra n
 have e : p.f t x = x := (p.f t).injective (h.fixed t n)
 exact n (by rwa [e])

lemma Within.image (h : p.Within s) (t) : p.f t '' s = s :=
 Subset.antisymm (h.maps t).image_subset fun _ hx =>
    ⟨_, h.symm.maps t hx, (p.f t).apply_symm_apply _⟩

private lemma lift_smooth (U : TopologicalSpace.Opens A.X)
    {g : B.X → U} (h : B.atlas.SmoothMap A.atlas (fun x => (g x).val)) :
    B.atlas.SmoothMap (A.restrict U).atlas g := by
 intro x
 have m := localDiffeoAt_val U (g x)
 have z := smoothAt_of_global (A := B) (B := A) h x
 apply SmoothAt.atPoint
 apply (m.localDiffeoAt_inv.smoothAt.comp (A := B) (f := fun y => (g y).val) z).congr
 filter_upwards [z.continuous.eventually m.right] with y e using Subtype.ext e

variable {U : TopologicalSpace.Opens A.X}

private def restrictF (h : p.Within U) (t : ℝ) : Diffeo (A.restrict U) (A.restrict U) where
 toFun x := ⟨_, h.maps t x.property⟩
 invFun x := ⟨_, h.symm.maps t x.property⟩
 left_inv _ := Subtype.ext ((p.f t).symm_apply_apply _)
 right_inv _ := Subtype.ext ((p.f t).apply_symm_apply _)
 contMDiff_toFun := lift_smooth U fun x =>
    ((p.localDiffeoAt t x.val).comp (localDiffeoAt_val U x)).smoothAt.atPoint
 contMDiff_invFun := lift_smooth U fun x =>
    ((p.symm.localDiffeoAt t x.val).comp (localDiffeoAt_val U x)).smoothAt.atPoint

private lemma pull_support {K} (c : IsCompact K) (l : K ⊆ U) :
    IsCompact ((Subtype.val : U → A.X) ⁻¹' K) := by
 apply (Topology.IsInducing.subtypeVal.isCompact_iff).mpr
 refine (show Subtype.val '' ((Subtype.val : U → A.X) ⁻¹' K) =
     K from image_preimage_eq_of_subset ?_).symm ▸ c
 exact fun x h => ⟨⟨x, l h⟩, rfl⟩

def restrict (h : p.Within U) : CompactIsotopy (A.restrict U) where
 f := restrictF h
 start := funext fun x => Subtype.ext (congrFun p.start x.val)
 smooth := by
    apply lift_smooth
    intro z
    exact ((p.smoothAt (z.1, z.2.val)).comp
      (f := fun y : ℝ × ↥U => (y.1, y.2.val))
      (A := R.prod (A.restrict U)) (B := R.prod A) (x := z)
      (localDiffeoAt_id.prod (localDiffeoAt_val U z.2)).smoothAt).atPoint
 support :=
   let ⟨_, l, c, f⟩ := h
   ⟨_, pull_support c l, fun t _ x => Subtype.ext (f t x)⟩

lemma Within.restrict (h : p.Within s) (l : s ⊆ U) :
    (restrict (h.mono l)).Within (Subtype.val ⁻¹' s) :=
  let ⟨_, m, c, f⟩ := h
  ⟨_, preimage_mono m, pull_support c (m.trans l),
    fun t _ x => Subtype.ext (f t x)⟩

variable [T2Space B.X]

lemma Within.embed (h : p.Within s) {i : A.X → B.X}
    (l : ∀ x, LocalDiffeoAt A B i x) (hi : Injective i) :
    (p.embed l hi).Within (i '' s) := by
 obtain ⟨K, m, c, f⟩ := h
 refine ⟨_, image_mono m, c.image (continuous_iff_continuousAt.mpr fun x => (l x).continuous),
    fun t y hy => ?_⟩
 by_cases a : y ∈ range i
 · obtain ⟨x, rfl⟩ := a
   rw [embed_inside, f t (show x ∈ Kᶜ from fun x => hy (mem_image_of_mem _ x))]
   rfl
 exact (p.embed_off l hi a).self_of_nhds t

lemma Within.through (h : p.Within s) {i : A.X → B.X} (o : IsOpen u)
    (sub : s ⊆ u) (loc : ∀ x ∈ u, LocalDiffeoAt A B i x) (hi : InjOn i u) :
    ∃ q : CompactIsotopy B, q.Within (i '' s) ∧
      ∀ t x, x ∈ u → q.f t (i x) = i (p.f t x) := by
 let U : TopologicalSpace.Opens A.X := ⟨u, o⟩
 have l (x : U) : LocalDiffeoAt (A.restrict U) B (i ∘ Subtype.val) x :=
   (loc _ x.property).comp (localDiffeoAt_val U x)
 have j : Injective (i ∘ (Subtype.val : U → A.X)) :=
    fun x y e => Subtype.ext (hi x.property y.property e)
 refine ⟨_, ((h.restrict (U := U) sub).embed l j).mono ?_,
    fun t x hx => (CompactIsotopy.restrict (h.mono (show s ⊆ U from sub))).embed_inside l j t ⟨x, hx⟩⟩
 rintro _ ⟨x, hx, rfl⟩
 exact ⟨_, hx, rfl⟩

lemma Within.chart (h : p.Within s) (a : PartialDiffeo A B) (l : s ⊆ a.source) :
    ∃ q : CompactIsotopy B, q.Within (a '' s) ∧
      ∀ t x, x ∈ a.source → q.f t (a x) = a (p.f t x) :=
 h.through a.open_source l (fun _ x => localDiffeoAt_partialDiffeo a x) a.toPartialEquiv.injOn

end Skein.FramedFamily.CompactIsotopy

namespace Manifold.PlanarIsotopy

/-- There is a smooth isotopy, supported in a compact subset of u, taking s to t. -/
def IsotopicWithin (A : OpenManifold m) (u s t : Set A.X) : Prop :=
 ∃ p : CompactIsotopy A, p.Within u ∧ p.f 1 '' s = t

variable {v w : Set A.X}

lemma IsotopicWithin.refl : IsotopicWithin A u s s :=
 ⟨_, CompactIsotopy.within_refl, image_id _⟩

lemma IsotopicWithin.symm (d : IsotopicWithin A u s t) : IsotopicWithin A u t s := by
 obtain ⟨p, h, rfl⟩ := d
 refine ⟨_, h.symm, ?_⟩
 rw [← image_comp, show p.symm.f 1 ∘ p.f 1 = id from
   funext (p.f 1).symm_apply_apply, image_id]

lemma IsotopicWithin.trans (d : IsotopicWithin A u s t) (e : IsotopicWithin A u t v) :
    IsotopicWithin A u s v := by
 obtain ⟨p, h, rfl⟩ := d
 obtain ⟨q, g, rfl⟩ := e
 exact ⟨_, h.trans g, image_comp (q.f 1) (p.f 1) s⟩

lemma IsotopicWithin.mono (d : IsotopicWithin A u s t) (l : u ⊆ v) : IsotopicWithin A v s t :=
 let ⟨_, h, e⟩ := d; ⟨_, h.mono l, e⟩

lemma IsotopicWithin.union (d : IsotopicWithin A u s t) (l : v ⊆ uᶜ) :
    IsotopicWithin A u (s ∪ v) (t ∪ v) := by
 obtain ⟨_, h, rfl⟩ := d
 exact ⟨_, h, by rw [image_union, ((h.fixed 1).mono l).image_eq, image_id]⟩

lemma IsotopicWithin.go [T2Space B.X] (d : IsotopicWithin A u s t)
    {i : A.X → B.X} (o : IsOpen v) (sub : u ⊆ v) (loc : ∀ x ∈ v, LocalDiffeoAt A B i x)
    (hi : InjOn i v) (l : s ⊆ v) :
    IsotopicWithin B (i '' u) (i '' s) (i '' t) := by
 obtain ⟨p, h, rfl⟩ := d
 obtain ⟨q, g, e⟩ := h.through o sub loc hi
 refine ⟨_, g, ?_⟩
 rw [← image_comp, ← image_comp]
 exact image_congr (fun x hx => e 1 x (l hx))

lemma IsotopicWithin.embed [T2Space B.X] (d : IsotopicWithin A u s t)
    {i : A.X → B.X} (loc : ∀ x, LocalDiffeoAt A B i x) (hi : Injective i) :
    IsotopicWithin B (i '' u) (i '' s) (i '' t) :=
 d.go isOpen_univ (subset_univ _) (fun _ _ => loc _) hi.injOn (subset_univ _)

end Manifold.PlanarIsotopy

end

end OAI.Geometry

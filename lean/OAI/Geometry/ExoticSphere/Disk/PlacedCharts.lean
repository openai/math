import OAI.Geometry.ExoticSphere.Disk.ChartFamilies
import OAI.Geometry.Skein.FramedCurve.AmbientIsotopy

/-!
Transporting charts and tangle frames along an embedding preserves the corresponding local
presentations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

variable {J : Type} {X : J → Manifold.Collars.OrientedManifold 3}
  {Y : Manifold.Collars.OrientedManifold 3}
variable (f : ∀ j, Manifold.Collars.OrientedEmbedding (X j) Y)

abbrev imageUnion := ⋃ j, range (f j).f

structure PlacedFrame (w : ∀ j, Frame (X j).toOpenManifold) (v : Frame Y.toOpenManifold) :
    Prop where
  back' (j) : pullFrame (X j).toOpenManifold (f j).f v = w j
  supp : TangleCategory.support v ⊆ imageUnion f

variable {f}
variable {w : ∀ j, Frame (X j).toOpenManifold} {v : Frame Y.toOpenManifold}

namespace PlacedFrame
variable (h : PlacedFrame f w v)
include h

lemma iff_mem (j) (x) :
    (f j).f x ∈ TangleCategory.support v ↔ x ∈ TangleCategory.support (w j) :=
  ((placeHere (f j) x).same (congrFun (h.back' j) x)).symm

lemma unique {v'} (k : PlacedFrame f w v') : v = v' := by
  funext y
  by_cases m : y ∈ imageUnion f
  · obtain ⟨j, _, rfl⟩ := mem_iUnion.mp m
    exact (placeHere (f j) _).cancel.mp (congrFun ((h.back' j).trans (k.back' j).symm) _)
  rw [zero_of_off (mt (@h.supp y) m), zero_of_off (mt (@k.supp y) m)]

lemma add {w' v'} (k : PlacedFrame f w' v') : PlacedFrame f (fun j => w j + w' j) (v + v') where
  back' j := by rw [← h.back',← k.back']; rfl
  supp y n := by_contra fun m => n (by rw [Pi.add_apply,
    zero_of_off (mt (@h.supp y) m), zero_of_off (mt (@k.supp y) m), zero_add])

end PlacedFrame

lemma placedFrame_sum [Fintype J] (d : ColoredLink.DisjointRanges f)
    (w : ∀ j, Frame (X j).toOpenManifold) :
    PlacedFrame f w (∑ j, pushFrame (f j) (w j)) := by
  have k j := PushesFrame.canonical (f j) (w j)
  constructor
  · intro j
    funext x
    refine Eq.trans (pullFrame_mono ?_) (congrFun (k j).back' x)
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · intro i _ n
      exact (k i).off _ (disjoint_right.mp (d n) (mem_range_self _))
    simp
  · intro y s
    exact by_contra fun n => s (by
                                    rw [Finset.sum_apply]
                                    exact Finset.sum_eq_zero fun i _ => (k i).off _
                                      (fun m => n (mem_iUnion.mpr ⟨i, m⟩)))

structure PlacedPair (f : ∀ j, Manifold.Collars.OrientedEmbedding (X j) Y)
    (m : ∀ j, ColoredLink (X j).toOpenManifold) (n : ColoredLink Y.toOpenManifold) : Prop where
  apart : ColoredLink.DisjointRanges f
  blue : PlacedFrame f (fun j => (m j).blue) n.blue
  red : PlacedFrame f (fun j => (m j).red) n.red

lemma placedPair_pack [Fintype J] (d : ColoredLink.DisjointRanges f)
    (m : ∀ j, ColoredLink (X j).toOpenManifold) :
    PlacedPair f m (ColoredLink.pack f d m) where
  apart := d
  blue := by rw [ColoredLink.pack,ColoredLink.many_blue]; exact placedFrame_sum d _
  red := by rw [ColoredLink.pack,ColoredLink.many_red]; exact placedFrame_sum d _

namespace PlacedPair

variable {m : ∀ j, ColoredLink (X j).toOpenManifold} {n : ColoredLink Y.toOpenManifold}
  (h : PlacedPair f m n)
include h

lemma distribute {A : Type} [Nonempty A] (p : ∀ j, (X j).X → A) :
    ∃ q, ∀ j, q ∘ (f j).f = p j := by
  have inj : Injective (fun x : (Σ j, (X j).X) => (f x.1).f x.2) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    change (f i).f x = (f j).f y at e
    have : i = j := by_contra fun n =>
      disjoint_right.mp (h.apart n) (mem_range_self y) ⟨x, e⟩
    subst j; rw [(f i).inj e]
  exact ⟨Function.extend (fun x : (Σ j, (X j).X) => (f x.1).f x.2)
    (fun x => p x.1 x.2) (fun _ => Classical.ofNonempty),
    fun j => funext fun x => inj.extend_apply _ _ ⟨j, x⟩⟩

end PlacedPair

variable {X₁ : Manifold.Collars.OrientedManifold 3}

abbrev pushChart (F : Manifold.Collars.OrientedEmbedding X₁ Y) (c : Chart X₁.orientation) :=
  c.along F.f (fun x _ => F.preservesOrientation.pointwise x) F.inj.injOn

lemma area_pushChart (F : Manifold.Collars.OrientedEmbedding X₁ Y) (c : Chart X₁.orientation) :
    (pushChart F c).area = F.f '' c.area :=
  image_comp F.f c.f barrel

abbrev pushCharts (f : ∀ j, Manifold.Collars.OrientedEmbedding (X j) Y)
    {I : J → Type} (c : ∀ j, I j → Chart (X j).orientation)
    (i : Σ j, I j) : Chart Y.orientation :=
  pushChart (f i.1) (c i.1 i.2)

namespace PlacedPair

variable {m : ∀ j, ColoredLink (X j).toOpenManifold} {n : ColoredLink Y.toOpenManifold}
  (h : PlacedPair f m n)
include h
variable {I : J → Type} {c : ∀ j, I j → Chart (X j).orientation}

lemma hits (k : ∀ j, Hits (m j) (centers (c j))) :
    Hits n (centers (pushCharts f c)) := by
  intro y s
  obtain ⟨j, x, rfl⟩ := mem_iUnion.mp (h.red.supp s)
  have t := (h.red.iff_mem _ _).mp s
  obtain ⟨i, p⟩ := k j x t
  let r := connectedComponentIn (TangleCategory.support (m j).red) x
  have sub : (f j).f '' r ⊆ TangleCategory.support n.red :=
    image_subset_iff.mpr fun x q =>
      (h.red.iff_mem _ _).mpr (connectedComponentIn_subset _ _ q)
  exact ⟨⟨j, i⟩,
    (isPreconnected_connectedComponentIn.image _ (f j).embedding.continuous.continuousOn)
      |>.subset_connectedComponentIn ⟨x, mem_connectedComponentIn t, rfl⟩ sub ⟨_, p, rfl⟩⟩

lemma transport_family [Finite J] {g : ∀ j, (X j).X → Skein.Euclidean 2}
    {K : ∀ j, Set (X j).X} {r : ℝ}
    (s : ∀ j, SeparatedCharts (m j) (g j) (K j) r (c j))

    (p : 0 < r) (k : ∀ j, Hits (m j) (centers (c j))) :
    ∃ v, CompletePresentation n (pushCharts f c) v ∧
      PlacedFrame f (fun j => parallelFrame (m j) (g j) (K j) r) v := by
  let L := ⋃ j, (f j).f '' K j
  have into j : MapsTo (f j).f (interior (K j)) (interior L) := fun x i =>
    mem_interior_iff_mem_nhds.mpr
      ((placeHere (f j) x).lift
        (eventually_of_mem (mem_interior_iff_mem_nhds.mp i)
          (fun _ b => mem_iUnion.mpr ⟨j, _, b, rfl⟩)))
  have pre j x : (f j).f x ∈ L ↔ x ∈ K j := by
    refine ⟨fun a => ?_, fun b => mem_iUnion.mpr ⟨j, _, b, rfl⟩⟩
    obtain ⟨i, y, m, e⟩ := mem_iUnion.mp a
    have : i = j := by_contra fun t =>
      disjoint_right.mp (h.apart t) (mem_range_self x) ⟨y, e⟩
    subst i
    exact (f j).inj e ▸ m
  obtain ⟨q, a⟩ := h.distribute g
  have read j x : q ((f j).f x) = g j x := congrFun (a j) x
  have hsmooth j x (m : x ∈ K j) :
      SmoothAt Y.toOpenManifold (TangleCategory.Euclidean 2) q ((f j).f x) := by
    have e := placeHere (f j) x
    have sl :
        SmoothAt (X j).toOpenManifold (TangleCategory.Euclidean 2) (q ∘ (f j).f)
          (e.inv ((f j).f x)) := by
      rw [a, e.at_inv]; exact (s j).smoothAt _ m
    exact (sl.comp e.localDiffeoAt_inv.smoothAt).congr (e.right.fun_comp q)

  have jet j x (m : x ∈ K j) :
      pullFrame (X j).toOpenManifold (f j).f (derivAt Y.toOpenManifold (TangleCategory.Euclidean 2) q) x =
        derivAt (X j).toOpenManifold (TangleCategory.Euclidean 2) (g j) x := by
    rw [← a]; exact ((hsmooth j x m).d_comp (placeHere (f j) x).smoothAt).symm
  have spool : RegularRadius n q L r := {
    definingMap := by
      intro y t
      obtain ⟨j, x, rfl⟩ := mem_iUnion.mp (h.red.supp t)
      have e := (h.red.iff_mem j x).mp t
      have k := interior_subset ((s j).inside e)
      exact ⟨hsmooth _ _ k, (read _ _).trans ((s j).definingMap x e).zero,
        (placeHere (f j) x).cancel.mp ((jet _ _ k).trans
          (((s j).definingMap x e).jet.trans (congrFun (h.red.back' j).symm x)))⟩
    compact := isCompact_iUnion fun j => (s j).compact.image (f j).embedding.continuous
    inside := by
      intro y t
      obtain ⟨j, x, rfl⟩ := mem_iUnion.mp (h.red.supp t)
      exact into j ((s j).inside ((h.red.iff_mem _ _).mp t))
    away := disjoint_left.mpr fun y t => by
      obtain ⟨j, x, k, rfl⟩ := mem_iUnion.mp t
      exact fun a => disjoint_left.mp (s j).away k ((h.blue.iff_mem _ _).mp a)
    zero := fun y t => by
      obtain ⟨j, x, k, rfl⟩ := mem_iUnion.mp t
      rw [read]
      exact fun z => (h.red.iff_mem _ _).mpr ((s j).zero x k z)
    smoothAt := fun _ t => by
      obtain ⟨j, x, k, rfl⟩ := mem_iUnion.mp t; exact hsmooth j x k
    surj := fun _ t => by
      obtain ⟨j, x, k, rfl⟩ := mem_iUnion.mp t
      intro z; obtain ⟨v, e⟩ := (s j).surj x k z
      rw [← jet j x k] at e
      exact ⟨derivAt _ _ (f j).f x v, e⟩
    pos := p
    clear := fun _ t => by
      obtain ⟨j, x, k, rfl⟩ := mem_iUnion.mp t
      rw [read]
      exact fun a => into j ((s j).clear x k a)
  }
  have stat : SeparatedCharts n q L r (pushCharts f c) := by
    refine ⟨spool, ?_, ?_⟩
    · rintro ⟨i, u⟩ ⟨j, v⟩ e
      rw [pushCharts, pushCharts, area_pushChart, area_pushChart]
      by_cases t : i = j
      · subst j
        exact disjoint_image_of_injective (f i).inj ((s i).apart (fun (a : u = v) =>
          e (by rw [a])))
      exact (h.apart t).mono (image_subset_range ..) (image_subset_range ..)
    · rintro ⟨j, i⟩
      refine ⟨?_, ((s j).alignedChart i).align.mono (fun _ t => (read j _).trans t)⟩
      rw [pushCharts, area_pushChart]
      exact image_subset_iff.mpr fun _ t => into j (((s j).alignedChart i).inside t)

  have parcels i : PlacedFrame f (fun j => strand (g j) (K j) r i) (strand q L r i) := by
    constructor
    · intro j
      funext x
      change (level q L _ _ ((f j).f x)).comp _ = level _ _ _ _ _
      unfold level
      by_cases t : x ∈ K j ∧ g j x = r • offset i
      · rw [ite_eq_left (show (f j).f x ∈ L ∧ _ from ⟨(pre _ _).mpr t.1, (read _ _).trans t.2⟩),
          ite_eq_left t, ← jet _ _ t.1]
        rfl
      rw [ite_eq_right (show ¬ ((f j).f x ∈ L ∧ _) by rw [pre, read]; exact t), ite_eq_right t]
      rfl
    · intro _ t
      obtain ⟨j, x, _, rfl⟩ := mem_iUnion.mp (of_mem_level t).1
      exact mem_iUnion.mpr ⟨j, mem_range_self x⟩
  exact ⟨_, stat.completePresentation (h.hits k), h.blue.add ((parcels 0).add (parcels 1))⟩

lemma exists_placed_presentation [Finite J] :
    ∃ (I : J → Type) (_ : ∀ j, Finite (I j))
      (c : ∀ j, I j → Chart (X j).orientation)
      (w : ∀ j, Frame (X j).toOpenManifold) (v : Frame Y.toOpenManifold),
      (∀ j, CompletePresentation (m j) (c j) (w j)) ∧
      CompletePresentation n (pushCharts f c) v ∧ PlacedFrame f w v := by
  choose I fin c w s _ using (fun j => exists_completePresentation (X j).orientation (m j))
  choose g K a t e using fun j => (s j).2
  obtain ⟨r, d, p⟩ := ((eventually_all.mpr (fun j =>
    (s j).centeredPresentation.distinctCenters.separatedCharts (X j).orientation (t j).toTubularNeighborhood)).and
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)).exists
  choose c u eqn using d
  have hit := fun j => show Hits (m j) (centers (c j)) from (eqn j).symm ▸ (s j).1
  obtain ⟨v, result⟩ := h.transport_family u p hit
  exact ⟨I, fin, c, _, v, fun j => (u j).completePresentation (hit j), result⟩

end PlacedPair

lemma CompletePresentation.sub_equiv {M : OpenManifold 3} {o : Orientation.Field M}
    {m : ColoredLink M}
    {c : J → Chart o} {w} (s : CompletePresentation m c w) {K : Type} (e : K ≃ J) :
    CompletePresentation m (c ∘ e) w :=
  (s.centeredPresentation.sub e.injective).completePresentation fun _ i =>
    let ⟨j, h⟩ := s.1 _ i
    let ⟨k, r⟩ := e.surjective j
    ⟨k, show centers c (e k) ∈ _ from r.symm ▸ h⟩

lemma placedFrame_carry (F : Manifold.Collars.OrientedEmbedding X₁ Y)
    (w : Frame X₁.toOpenManifold) :
    PlacedFrame (fun _ : Unit => F) (fun _ => w) (pushFrame F w) where
  back' _ := (PushesFrame.canonical ..).back'
  supp := by
    rw [(PushesFrame.canonical F w).supp_eq]
    exact fun _ m => mem_iUnion.mpr ⟨(), image_subset_range _ _ m⟩

lemma placedPair_place (F : Manifold.Collars.OrientedEmbedding X₁ Y)
    (m : ColoredLink X₁.toOpenManifold) :
    PlacedPair (fun _ : Unit => F) (fun _ => m) (m.place F) where
  apart := fun _ _ n => False.elim (n (Subsingleton.elim ..))
  blue := placedFrame_carry ..
  red := placedFrame_carry ..

lemma CompletePresentation.pushChart {m : ColoredLink X₁.toOpenManifold}
    {c : J → Chart X₁.orientation} {w}
    (s : CompletePresentation m c w) (F : Manifold.Collars.OrientedEmbedding X₁ Y) :
    CompletePresentation (m.place F) (pushChart F ∘ c) (pushFrame F w) := by
  obtain ⟨k, _, _, _, t, rfl⟩ := s
  obtain ⟨v, p, e⟩ := (placedPair_place F m).transport_family
    (fun _ => t) t.pos (fun _ => k)
  rw [e.unique (placedFrame_carry ..)] at p
  exact p.sub_equiv
    (show J ≃ Σ _ : Unit, J from
      ⟨(fun j => ⟨(), j⟩), Sigma.snd, fun _ => rfl, fun _ => rfl⟩)

lemma CompletePresentation.transport_along_isotopy {m n : ColoredLink X₁.toOpenManifold}
    {c : J → Chart X₁.orientation} {w}
    (s : CompletePresentation m c w) (k : ColoredLink.Isotopic m n) :
    ∃ d v, CompletePresentation n d v ∧ ChartEquivalence c w d v := by
  obtain ⟨p, h, rfl⟩ := k.ambientIsotopy
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have tr : ChartFamily (fun t => CouponChart.pushChart (p t) ∘ c) (fun t => pushFrame (p t) w) := {
    markedFrame := fun _ _ => (s.pushChart _).centeredPresentation.markedFrame
    charts := fun t _ j y i =>
      ((smoothAt_fst.pair (smoothAt_snd.comp_smoothMap ((c j).regular i).smoothAt)).comp_smoothMap (h.smoothAt _)).smoothGermWithin
    compactFamily := family_pushesFrame (P := R) (family_const _ s.tidy) p compact_seg
      (fun _ _ _ => (h.smoothAt _).smoothGermWithin)
  }
  have wig := ChartEquivalence.chartFamily tr
  rw [h.start, pushesFrame_refl,
    show CouponChart.pushChart (Manifold.Collars.OrientedEmbedding.refl X₁) ∘ c = c from chart_ext fun _ => rfl] at wig
  exact ⟨_, _, s.pushChart _, wig⟩

lemma completePresentation_azure {M : OpenManifold 3} (o : Orientation.Field M) {w}
    (t : CompactFraming M w) :
    CompletePresentation (.blueLink w t) (Empty.elim : Empty → Chart o) w := by
  have false' : ∀ x, x ∉ TangleCategory.support (ColoredLink.blueLink w t).red :=
    fun _ n => n rfl
  let g := fun _ : M.X => (0 : Skein.Euclidean 2)
  refine ⟨fun x i => (false' x i).elim, g,∅, 1, ?_, ?_⟩
  · exact {
      definingMap := fun x i => (false' x i).elim
      compact := isCompact_empty
      inside := fun x i => (false' x i).elim
      away := by simp
      zero := fun _ i => False.elim i
      smoothAt := fun _ i => False.elim i
      surj := fun _ i => False.elim i
      pos := zero_lt_one
      clear := fun _ i => False.elim i
      apart := fun i => Empty.elim i
      alignedChart := fun i => Empty.elim i
    }
  funext x
  have v : doubleStrand g ∅ 1 x = 0 :=
    by_contra fun n => (of_mem_doubleStrand n).1
  rw [parallelFrame, Pi.add_apply, v, add_zero]; rfl

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

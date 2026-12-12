import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.Disk.MarkedMatchings
import OAI.Geometry.ExoticSphere.Disk.PlacedCharts
import OAI.Geometry.ExoticSphere.Disk.SlotWrithe
import OAI.Geometry.ExoticSphere.Disk.TwistCorrection

/-!
Disjoint placements of strand exchanges and twists give local writhe relations within a larger disk.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open TopologicalSpace
variable {X Y : Manifold.Collars.OrientedManifold 3}

lemma carry_mem (f : Manifold.Collars.OrientedEmbedding X Y) (w : Frame X.toOpenManifold)
    (x : X.X) :
    f.f x ∈ TangleCategory.support (pushFrame f w) ↔ x ∈ TangleCategory.support w := by
  rw [(PushesFrame.canonical f w).supp_eq]
  exact ⟨fun ⟨_, m, e⟩ => f.inj e ▸ m, mem_image_of_mem _⟩

lemma carry_off (f : Manifold.Collars.OrientedEmbedding X Y) (w : Frame X.toOpenManifold) :
    TangleCategory.support (pushFrame f w) ⊆ range f.f := by
  rw [(PushesFrame.canonical f w).supp_eq]
  exact image_subset_range ..

/-- View supported link inside place. -/
lemma draw_back (f : Manifold.Collars.OrientedEmbedding X Y) {v : Frame Y.toOpenManifold}
    (t : CompactFraming Y.toOpenManifold v) (s : TangleCategory.support v ⊆ range f.f) :
    ∃ w, CompactFraming X.toOpenManifold w ∧ v = pushFrame f w := by
  let w := pullFrame X.toOpenManifold f.f v
  have c : PushesFrame f w v :=
    ⟨rfl, fun _ n => by_contradiction fun m => n (s m)⟩
  exact ⟨w, ⟨fun x =>
      let h := PhasedTangle.place_here f x
      (t.frameRegularity _).pull_submersion h.smoothAt h.bij.2,
    f.embedding.isEmbedding.isCompact_iff.mpr (c.supp_eq ▸ t.compact)⟩, c.eq⟩

lemma pull_motley (f : Manifold.Collars.OrientedEmbedding X Y) {n : ColoredLink Y.toOpenManifold}
    (s : n.s ⊆ range f.f) :
    ∃ m : ColoredLink X.toOpenManifold, n = m.place f := by
  obtain ⟨b, t, e⟩ := draw_back f n.compactFramingBlue (subset_union_left.trans s)
  obtain ⟨r, v, h⟩ := draw_back f n.compactFramingRed (subset_union_right.trans s)
  have d := n.disjointSupports
  rw [e, h] at d
  exact ⟨⟨b, r, t, v,
    Set.disjoint_left.mpr fun _ x y =>
      Set.disjoint_left.mp d ((carry_mem ..).mpr x) ((carry_mem ..).mpr y)⟩,
    ColoredLink.ext e h⟩

lemma exists_chamber_containing (Y : Manifold.Collars.OrientedManifold 3) {s t : Set Y.X}
    (hs : IsClosed s) (ht : IsClosed t) (d : Disjoint s t) :
    ∃ (M : Manifold.Collars.CollaredPiece 2) (f : Manifold.Collars.OrientedEmbedding M.inside Y),
      s ⊆ range f.f ∧ Disjoint (closure (range f.f)) t := by
  let := locallyCompact Y.toOpenManifold
  obtain ⟨U, o, i, c⟩ := normal_exists_closure_subset hs ht.isOpen_compl
    (Set.disjoint_left.mp d)
  let u : Opens Y.X := ⟨U, o⟩
  have e : range (Y.partPlace u).f = U := Subtype.range_val
  refine ⟨(Y.part u).withoutBoundary, Y.partPlace u, ?_, ?_⟩
  · rwa [e]
  · rw [e]
    exact Set.disjoint_left.mpr c

lemma compact_motley (n : ColoredLink Y.toOpenManifold) : IsCompact n.s :=
  n.compactFramingBlue.compact.union n.compactFramingRed.compact

structure DisjointPlacement (X Y : Manifold.Collars.OrientedManifold 3) where
  f : Manifold.Collars.OrientedEmbedding X Y
  complement : ColoredLink Y.toOpenManifold
  clear : Disjoint (closure (range f.f)) complement.s

namespace DisjointPlacement
variable (H : DisjointPlacement X Y)

lemma range_disjoint : Disjoint (range H.f.f) H.complement.s :=
  H.clear.mono_left subset_closure

lemma sep (m : ColoredLink X.toOpenManifold) : Disjoint (m.place H.f).s H.complement.s := by
  rw [ColoredLink.place_s]
  exact H.range_disjoint.mono_left (image_subset_range ..)

abbrev extend (m : ColoredLink X.toOpenManifold) := (m.place H.f).union H.complement (H.sep m)

lemma wt (m : ColoredLink X.toOpenManifold) :
    (H.extend m).charge = pushCharge H.f m.charge + H.complement.charge := by
  rw [extend, ColoredLink.charge_union, ColoredLink.charge_place]

lemma split :
    ∃ (N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding N.inside Y),
      Disjoint (range H.f.f) (range e.f) ∧
      ∃ n : ColoredLink N.inside.toOpenManifold, H.complement = n.place e := by
  obtain ⟨N, e, s, g⟩ :=
    exists_chamber_containing Y (compact_motley H.complement).isClosed isClosed_closure H.clear.symm
  exact ⟨N, e, g.symm.mono subset_closure subset_closure, pull_motley e s⟩

lemma deriv_comp (F : Manifold.Collars.OrientedEmbedding X Y) {k} (A : OpenManifold k)
    (g : A.X → X.X) (x : A.X) :
    derivAt A Y.toOpenManifold (F.f ∘ g) x =
      (derivAt X.toOpenManifold Y.toOpenManifold F.f (g x)).comp
        (derivAt A X.toOpenManifold g x) := by
  have h := PhasedTangle.place_here F (g x)
  by_cases t : MDifferentiableAt A.atlas.I X.atlas.I g x
  · exact mfderiv_comp x h.smoothAt.diff t
  let : Nonempty X.X := ⟨g x⟩
  have left : invFun F.f ∘ F.f = id := funext (leftInverse_invFun F.inj)
  have n : ¬ MDifferentiableAt A.atlas.I Y.atlas.I (F.f ∘ g) x := by
    intro p
    have q := (h.of_left (EventuallyEq.of_eq left)).smoothAt.diff.comp x p
    rw [← Function.comp_assoc, left] at q
    exact t q
  have z : derivAt A X.toOpenManifold g x = 0 := mfderiv_zero_of_not_mdifferentiableAt t
  rw [z, ContinuousLinearMap.comp_zero]
  exact mfderiv_zero_of_not_mdifferentiableAt n

lemma place_back (F : Manifold.Collars.OrientedEmbedding X Y) {k} (A : OpenManifold k)
    (g : A.X → X.X) (v : Frame Y.toOpenManifold) :
    pullFrame A (F.f ∘ g) v = pullFrame A g (pullFrame X.toOpenManifold F.f v) := by
  funext x
  rw [pullFrame_eq, pullFrame_eq, pullFrame_eq, deriv_comp]
  rfl

lemma spare_blue (x) : H.complement.blue (H.f.f x) = 0 :=
  by_contradiction (fun n => disjoint_left.mp H.range_disjoint (mem_range_self x) (.inl n))

lemma spare_red (x) : H.complement.red (H.f.f x) = 0 :=
  by_contradiction (fun n => disjoint_left.mp H.range_disjoint (mem_range_self x) (.inr n))

lemma red_at (m : ColoredLink X.toOpenManifold) (x) :
    (H.extend m).red (H.f.f x) = pushFrame H.f m.red (H.f.f x) :=
  show _ + H.complement.red _ = _ by rw [H.spare_red,add_zero]; rfl

lemma blue_at (m : ColoredLink X.toOpenManifold) (x) :
    (H.extend m).blue (H.f.f x) = pushFrame H.f m.blue (H.f.f x) :=
  show _ + H.complement.blue _ = _ by rw [H.spare_blue,add_zero]; rfl

lemma flag_back (m : ColoredLink X.toOpenManifold) :
    pullFrame X.toOpenManifold H.f.f (combinedFrame (H.extend m)) = combinedFrame m := by
  refine Eq.trans ?_ (PushesFrame.canonical H.f (combinedFrame m)).back'
  rw [show combinedFrame m = _ + _ from rfl, pushesFrame_add]
  funext x
  apply pullFrame_mono
  simp only [combinedFrame, Pi.add_apply, H.red_at, H.blue_at]

lemma writheCount_iff (m : ColoredLink X.toOpenManifold) (c : Chart X.orientation) (n : ℤ) :
    WritheCount (pushChart H.f c) (H.extend m) n ↔ WritheCount c m n := by
  have read : (pushChart H.f c).read (combinedFrame (H.extend m)) = c.read (combinedFrame m) := by
    change pullFrame ambientSpace (H.f.f ∘ c.f) _ = _
    rw [place_back, H.flag_back]

  have mem (x) : H.f.f x ∈ TangleCategory.support (H.extend m).red ↔ x ∈ TangleCategory.support m.red := by
    rw [← carry_mem H.f m.red]
    exact not_congr (congrArg (· = 0) (H.red_at m x)).to_iff
  have mass : weight (H.extend m) ∘ (pushChart H.f c).f = weight m ∘ c.f := by
    funext x
    change weight (H.extend m) (H.f.f (c.f x)) = _
    classical
    exact if_congr (mem _) rfl rfl
  unfold WritheCount
  rw [read, mass]

lemma carry_out (F : Manifold.Collars.OrientedEmbedding X Y) {s : Set X.X} {m n}
    (t : CompactFraming X.toOpenManifold m) (u : CompactFraming X.toOpenManifold n)
      (h : m =ᶠ[𝓝ˢ sᶜ] n) :
    pushFrame F m =ᶠ[𝓝ˢ (F.f '' s)ᶜ] pushFrame F n := by
  refine mem_nhdsSet_iff_forall.mpr fun x mx => ?_
  by_cases i : x ∈ range F.f
  · obtain ⟨y, rfl⟩ := i
    apply (PhasedTangle.place_here F y).cancel_near.mp
    rw [(PushesFrame.canonical ..).back', (PushesFrame.canonical ..).back']
    exact h.filter_mono (nhds_le_nhdsSet (fun a => mx ⟨y, a, rfl⟩))
  have z {w} (g : CompactFraming X.toOpenManifold w) : pushFrame F w =ᶠ[𝓝 x] 0 :=
    ((g.pushesFrame F).compact.isClosed.isOpen_compl.eventually_mem
      (fun a => i (carry_off F w a))).mono (fun _ n => not_not.mp n)
  exact (z t).trans (z u).symm

variable {m n s : ColoredLink X.toOpenManifold}

lemma outside {c : Chart X.orientation}
    (g : Outside c.slot m n) :
    Outside (pushChart H.f c).slot (H.extend m) (H.extend n) := by
  have e : (pushChart H.f c).slot = H.f.f '' c.slot := image_comp H.f.f c.f bore
  rw [e]
  exact ⟨(carry_out H.f m.compactFramingBlue n.compactFramingBlue g.1).add (.refl _ _),
         (carry_out H.f m.compactFramingRed n.compactFramingRed g.2).add (.refl _ _)⟩

lemma run {p : ℝ → ColoredLink X.toOpenManifold} (q : ColoredLink.SmoothFamily p) :
    ColoredLink.SmoothFamily (H.extend ∘ p) := by
  have : T2Space R.X := inferInstanceAs (T2Space ℝ)
  have g {a} (k : CompactFamily R X.toOpenManifold seg a) :=
    family_pushesFrame k (fun _ => H.f) compact_seg
      (fun _ _ _ => ((PhasedTangle.place_here H.f _).smoothAt.comp smoothAt_snd).smoothGermWithin)
  exact ⟨family_add (g q.1) (family_const _ H.complement.compactFramingBlue)
           (fun t _ => ColoredLink.sep_blue (H.sep (p t))),
         family_add (g q.2) (family_const _ H.complement.compactFramingRed)
           (fun t _ => ColoredLink.sep_red (H.sep (p t)))⟩

lemma move (g : m.Isotopic n) : (H.extend m).Isotopic (H.extend n) := by
  obtain ⟨p, rfl, rfl, t⟩ := g
  exact ⟨_, rfl, rfl, H.run t⟩

lemma place_coil (F : Manifold.Collars.OrientedEmbedding X Y)
    {g : SolidTorusChart.X → X.X} {u p w} (h : ParallelFraming g u p w) :
    ParallelFraming (F.f ∘ g) u p (pushFrame F w) where
  support := by rw [(PushesFrame.canonical ..).supp_eq,h.support]; exact (range_comp F.f _).symm

  first t a := by rw [place_back,(PushesFrame.canonical ..).back']; exact h.first t a
  second t a := by rw [place_back,(PushesFrame.canonical ..).back']; exact h.second t a

lemma strandExchange {g : SolidTorusChart.X → X.X} {r t}
    (h : StrandExchange X.orientation g r t m n s) :
    StrandExchange Y.orientation (H.f.f ∘ g) r t (m.place H.f) (n.place H.f) (H.extend s) where
  pos x i := (h.pos x i).comp (H.f.preservesOrientation.pointwise _)
  inj := H.f.inj.injOn.comp h.inj (mapsTo_univ ..)
  short_r := h.short_r
  short_t := h.short_t
  ne := h.ne
  red_eq_zero := by
    rw [extend, ColoredLink.union_s, ColoredLink.place_s, image_comp]
    exact (disjoint_image_of_injective H.f.inj h.red_eq_zero).union_left
      (H.range_disjoint.symm.mono_right (image_subset_range ..))
  negative := place_coil _ h.negative
  positive := place_coil _ h.positive
  aligned := place_coil _ h.aligned
  off := by change pushFrame _ n.red = 0; rw [h.off,pushesFrame_zero]

lemma disjoint_support (d : Disjoint m.s n.s) :
    Disjoint (m.place H.f).s (H.extend n).s := by
  rw [extend, ColoredLink.union_s]
  refine Disjoint.union_right ?_ (H.sep m)
  rw [ColoredLink.place_s, ColoredLink.place_s]
  exact disjoint_image_of_injective H.f.inj d

lemma extend_union (d : Disjoint m.s n.s) :
    H.extend (m.union n d) = (m.place H.f).union (H.extend n) (H.disjoint_support d) := by
  apply ColoredLink.ext <;> simp only [extend, ColoredLink.union, ColoredLink.place, pushesFrame_add, add_assoc]

lemma writheRelation {k : ℤ} (h : WritheRelation X.orientation m n k) :
    WritheRelation Y.orientation (H.extend m) (H.extend n) k := by
  induction h with
  | move a => exact .move (H.move a)
  | replaceInChart c d a b =>
    exact .replaceInChart (pushChart H.f c) (H.outside d) ((H.writheCount_iff ..).mpr a)
      ((H.writheCount_iff ..).mpr b)
  | strandExchange g =>
    rw [H.extend_union, H.extend_union]
    exact WritheRelation.strandExchange (H.strandExchange g)
  | refl m => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

end DisjointPlacement
end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.EnhancedSewing
open Skein.PhasedTangle (Inner)

inductive PlacedRelation :
    ∀ M : Manifold.Collars.CollaredPiece 2, ColoredLink (Inner M) → ColoredLink (Inner M) → Degree →
      Prop
  | post {M m n d} : GradedRelation M.inside.orientation m n d → PlacedRelation M m n d
  | symm {M m n d} : PlacedRelation M m n d → PlacedRelation M n m (-d)
  | trans {M m n s d e} : PlacedRelation M m n d → PlacedRelation M n s e → PlacedRelation M m s (d+e)
  | extend {M N m n d} :
      PlacedRelation M m n d → (H : DisjointPlacement M.inside N.inside) → PlacedRelation N (H.extend m) (H.extend n) d

def curlDegree (k d : ℤ) : Degree := (0, -k) + writheShift (-d)

def RealizedDegree (M : Manifold.Collars.CollaredPiece 2) (m n : ColoredLink (Inner M)) (k : ℤ) :
    Prop :=
  ∃ d : ℤ, WritheRelation M.inside.orientation n m (k + 2*d) ∧ PlacedRelation M n m (curlDegree k d)

variable {M N : Manifold.Collars.CollaredPiece 2} {m n s : ColoredLink (Inner M)} {k l : ℤ}

namespace RealizedDegree

lemma symm (p : RealizedDegree M m n k) : RealizedDegree M n m (-k) := by
  obtain ⟨d, t, v⟩ := p
  exact ⟨-d,by rw [mul_neg,← neg_add]; exact t.symm,by
    convert v.symm using 1; unfold curlDegree writheShift; ext <;> simp; omega⟩

lemma trans (p : RealizedDegree M m n k) (q : RealizedDegree M n s l) :
    RealizedDegree M m s (k+l) := by
  obtain ⟨d, t, v⟩ := p
  obtain ⟨e, u, w⟩ := q
  refine ⟨d+e, by convert u.trans t using 1; omega, ?_⟩
  convert w.trans v using 1
  unfold curlDegree writheShift; ext <;> simp; omega

lemma extend (p : RealizedDegree M m n k) (H : DisjointPlacement M.inside N.inside) :
    RealizedDegree N (H.extend m) (H.extend n) k :=
  let ⟨cost, t, v⟩ := p
  ⟨cost, H.writheRelation t, v.extend H⟩

lemma cast (p : RealizedDegree M m n k) (e : k = l) : RealizedDegree M m n l := e ▸ p

lemma first (t : WritheRelation M.inside.orientation n m k)
    (v : GradedRelation M.inside.orientation n m (0, -k)) :
    RealizedDegree M m n k :=
  ⟨0, by simpa, by rw [curlDegree, show writheShift (-0) = 0 from rfl, add_zero]; exact .post v⟩

lemma relatedWrithe (p : RelatedWrithe M.inside.orientation m n) : RealizedDegree M m n 0 := by
  obtain ⟨d, t, v⟩ := p
  refine symm (k := 0) ⟨d, by rwa [zero_add], ?_⟩
  rw [curlDegree, show ((0, -(0 : ℤ)) : Degree) = 0 from rfl, zero_add]
  exact .post v

lemma refl (m : ColoredLink (Inner M)) : RealizedDegree M m m 0 := first (.refl m) (.refl m)

lemma move (p : m.Isotopic n) : RealizedDegree M m n 0 := symm (first (.move p) (.move p))

end RealizedDegree
end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

inductive Color where | blue | red

namespace Color
variable {X : OpenManifold 3} (b : Color)

def contribution : Color → ℤ → ℤ
  | .blue, k => k
  | .red, _ => 0

lemma contribution_add (k l) : b.contribution (k+l) = b.contribution k + b.contribution l := by
  cases b <;> rfl

lemma contribution_neg (k) : b.contribution (-k) = -b.contribution k := by cases b <;> rfl

lemma contribution_zero : b.contribution 0 = 0 := by cases b <;> rfl

def pick : Color → ColoredLink X → Frame X
  | .blue => ColoredLink.blue
  | .red => ColoredLink.red

def other : Color → ColoredLink X → Frame X
  | .blue => ColoredLink.red
  | .red => ColoredLink.blue

variable {m n : ColoredLink X}

lemma ext (p : b.pick m = b.pick n) (q : b.other m = b.other n) : m = n := by
  cases b <;> apply ColoredLink.ext <;> assumption

lemma apart (m : ColoredLink X) : Disjoint (TangleCategory.support (b.pick m)) (TangleCategory.support (b.other m)) := by
  cases b
  · exact m.disjointSupports
  · exact m.disjointSupports.symm

lemma tidy (m : ColoredLink X) : CompactFraming X (b.pick m) := by
  cases b
  · exact m.compactFramingBlue
  · exact m.compactFramingRed

lemma both (m : ColoredLink X) : TangleCategory.support (b.pick m) ∪ TangleCategory.support (b.other m) = m.s := by
  cases b
  · rfl
  · exact union_comm ..

lemma patch (m : ColoredLink X) {w} (t : CompactFraming X w) (s : TangleCategory.support w ⊆ TangleCategory.support (b.pick m)) :
    ∃ n, b.pick n = w ∧ b.other n = b.other m := by
  have d := (b.apart m).mono_left s
  cases b
  · exact ⟨⟨_, _, t, m.compactFramingRed, d⟩, rfl, rfl⟩
  · exact ⟨⟨_, _, m.compactFramingBlue, t, d.symm⟩, rfl, rfl⟩

def pure {w} (t : CompactFraming X w) : Color → ColoredLink X
  | .blue => ColoredLink.blueLink _ t
  | .red => ColoredLink.redLink _ t

lemma pure_pick {w} (t : CompactFraming X w) : b.pick (b.pure t) = w := by cases b <;> rfl

variable {Y Z : Manifold.Collars.OrientedManifold 3}

lemma extend (H : DisjointPlacement Y Z) (m : ColoredLink Y.toOpenManifold) :
    b.pick (H.extend m) = pushFrame H.f (b.pick m) + b.pick H.complement := by cases b <;> rfl

lemma extend_other (H : DisjointPlacement Y Z) {w} (t : CompactFraming _ w) :
    b.other (H.extend (b.pure t)) = b.other H.complement := by
  have e v : pushFrame H.f 0 + v = v := by rw [pushesFrame_zero,zero_add]
  cases b <;> exact e _

open Manifold.Surface

lemma circuit_in (F : Manifold.Collars.OrientedEmbedding Y Z)
    {w : Frame Y.toOpenManifold} {g : Circle → Y.X}
    (c : OrientedLoop Z.orientation (pushFrame F w) (F.f ∘ g)) :
    OrientedLoop Y.orientation w g := by
  have : Nonempty Y.X := ⟨g 1⟩
  have e : invFun F.f ∘ F.f = id := funext (leftInverse_invFun F.inj)
  have s t := (c.smoothAt t).comp_smoothMap
    ((placeHere F (g t)).of_left (.of_eq e)).smoothAt
  rw [← Function.comp_assoc, e, Function.id_comp] at s
  refine ⟨s, c.inj.of_comp, fun t => ?_⟩
  have h := c.head t
  rw [CompatibleOrientation.post_iff _ _ (s t) (F.preservesOrientation.pointwise _),
      (PushesFrame.canonical ..).back'] at h
  exact h

open Skein.EnhancedSewing

lemma excise {m : ColoredLink Z.toOpenManifold} {f : Circle → Z.X}
    (c : OrientedLoop Z.orientation (b.pick m) f) :
    ∃ (M : Manifold.Collars.CollaredPiece 2) (H : DisjointPlacement M.inside Z)
      (g : Circle → M.inside.X)
      (w : _) (t : CompactFraming M.inside.toOpenManifold w),
      f = H.f.f ∘ g ∧ m = H.extend (b.pure t) ∧
      OrientedLoop M.inside.orientation w g ∧ TangleCategory.support w = range g := by
  have a := c.wedge (b.tidy m)
  have u := (b.tidy m).restrictFrame a
  obtain ⟨n, p, q⟩ := b.patch m ((b.tidy m).restrictFrame a.compl)
    (by rw [restrictFrame_supp]; exact inter_subset_left)
  have d : Disjoint (range f) n.s := by
    rw [← b.both, p, q, restrictFrame_supp]
    exact (disjoint_compl_right.mono_right inter_subset_right).union_right
      ((b.apart m).mono_left (range_subset_iff.mpr c.mem))

  obtain ⟨M, F, S, D⟩ :=
    exists_chamber_containing Z (isCompact_range c.ct).isClosed (compact_motley n).isClosed d
  let H : DisjointPlacement M.inside Z := ⟨F, n, D⟩
  choose g eg using (show ∀ t, ∃ x, H.f.f x = f t from fun _ => S (mem_range_self _))
  obtain ⟨w, t, e⟩ := draw_back H.f u (c.restrictFrame_supp.symm ▸ S)
  have r : H.f.f ∘ g = f := funext eg
  refine ⟨M, H, g, w, t, r.symm, b.ext ?_ ?_, circuit_in H.f ?_, ?_⟩
  · rw [b.extend, b.pure_pick, ← e, show H.complement = n from rfl, p, restrictFrame_sum]
  · rw [b.extend_other]; exact q.symm
  · rw [r, ← e]; exact c.frame (piecewiseFrame_in _ _ _).symm
  · apply image_injective.mpr H.f.inj
    rw [← range_comp, r, ← (PushesFrame.canonical ..).supp_eq, ← e, c.restrictFrame_supp]

lemma pick_at (H : DisjointPlacement Y Z) (m : ColoredLink Y.toOpenManifold) (x) :
    b.pick (H.extend m) (H.f.f x) = pushFrame H.f (b.pick m) (H.f.f x) := by
  cases b
  · exact H.blue_at m x
  · exact H.red_at m x

lemma pick_circuit (H : DisjointPlacement Y Z) {m : ColoredLink Y.toOpenManifold} {g}
    (c : OrientedLoop Y.orientation (b.pick m) g) :
    OrientedLoop Z.orientation (b.pick (H.extend m)) (H.f.f ∘ g) :=
  (c.place H.f).frame (by rintro _ ⟨x, rfl⟩; exact (b.pick_at ..).symm)

lemma pick_back (H : DisjointPlacement Y Z) (m : ColoredLink Y.toOpenManifold) :
    pullFrame Y.toOpenManifold H.f.f (b.pick (H.extend m)) = b.pick m := by
  refine Eq.trans ?_ (PushesFrame.canonical H.f (b.pick m)).back'
  funext x; exact pullFrame_mono (b.pick_at ..)

lemma pick_regrade (H : DisjointPlacement Y Z) {m n : ColoredLink Y.toOpenManifold} {g k}
    (r : Reframing Y.orientation g (b.pick m) (b.pick n) k) :
    Reframing Z.orientation (H.f.f ∘ g) (b.pick (H.extend m)) (b.pick (H.extend n)) k := by
  obtain ⟨N, rN, e, t⟩ := r.cycle
  refine ⟨b.tidy _, b.tidy _, b.pick_circuit _ r.axis, b.pick_circuit _ r.axis',
    fun x h => ?_, N, rN, fun y => ?_, t⟩
  · by_cases i : x ∈ range H.f.f
    · obtain ⟨y, rfl⟩ := i
      have l : y ∉ range g := by rintro ⟨_,rfl⟩; exact h (mem_range_self _)

      apply (placeHere H.f y).cancel.mp
      rw [b.pick_back, b.pick_back, r.off l]
    rw [b.extend, b.extend, Pi.add_apply, Pi.add_apply, (PushesFrame.canonical ..).off x i,
      (PushesFrame.canonical ..).off x i]
  · specialize e y
    rw [← b.pick_back H m, ← b.pick_back H n] at e
    apply DFunLike.ext _ _
    intro v
    obtain ⟨y', rfl⟩ := (placeHere H.f (g y)).bij.2 v
    exact DFunLike.congr_fun e y'

lemma emptySlots {m n : ColoredLink Z.toOpenManifold} {g}
    (h : Reframing Z.orientation g (b.pick m) (b.pick n) 0) (e : b.other m = b.other n) :
    n.Isotopic m := by
  obtain ⟨p, c, e0, e1, s⟩ := h.deforms
  let : Nonempty (ColoredLink Z.toOpenManifold) := ⟨m⟩
  choose! z r q using fun t a => b.patch m (family_compactFraming c a) (s t a).subset
  have x : 0 ∈ seg := ⟨le_rfl, zero_le_one⟩
  have y : 1 ∈ seg := ⟨zero_le_one, le_rfl⟩
  refine ⟨z, b.ext ((r 0 x).trans e0) ((q 0 x).trans e),
    b.ext ((r 1 y).trans e1) (q 1 y), ?_⟩
  have a := c.congr (g' := fun t => b.pick (z t)) (fun _ i => (r _ i).symm)
  cases b
  · exact ⟨a, (family_const _ m.compactFramingRed).congr (fun _ i => (q _ i).symm)⟩
  · exact ⟨(family_const _ m.compactFramingBlue).congr (fun _ i => (q _ i).symm), a⟩

end Color
end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.EnhancedSewing
open Skein.PhasedTangle (Inner)

variable {X : Manifold.Collars.OrientedManifold 3} {m n : ColoredLink X.toOpenManifold} {k : ℤ}

lemma WritheRelation.wt (a : WritheRelation X.orientation m n k) : m.charge = n.charge := by
  induction a with
  | move q => exact q.charge
  | replaceInChart c d _ _ => exact slot_wt c d
  | strandExchange q => rw [ColoredLink.charge_union,ColoredLink.charge_union,q.weight_eq]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

lemma WritheRelation.writhe_eq_add (a : WritheRelation X.orientation m n k) (W : WritheLaws)
    (z : m.charge = 0) :
    W.writhe X m = W.writhe X n + k := by
  induction a with
  | move q => rw [W.writhe_move X q,add_zero]
  | replaceInChart c d p q =>
    have := W.writhe_writheCount c d p q z; omega
  | strandExchange q => rw [add_zero]; exact W.writhe_strandExchange q z
  | refl => rw [add_zero]
  | symm a ih => rw [ih (a.wt.trans z)]; omega
  | trans a _ ih ik => rw [ih z,ik (a.wt.symm.trans z)]; omega

lemma RealizedDegree.wt {M : Manifold.Collars.CollaredPiece 2} {m n : ColoredLink (Inner M)}
    (p : RealizedDegree M m n k) : m.charge = n.charge :=
  let ⟨_, t, _⟩ := p
  t.wt.symm

end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.WritheRelations
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel CouponChart
  Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

open Skein.EnhancedSewing
open Skein.PhasedTangle (Inner)

variable {X : Manifold.Collars.OrientedManifold 3}

lemma spectator_empty {m n : ColoredLink X.toOpenManifold} {d}
    (c : IsPreconnected (m.union n d).s) (p : m.s.Nonempty) :
    n = .empty _ := by
  rw [ColoredLink.union_s] at c
  obtain ⟨x, a⟩ := p
  have g (y) (b : y ∈ n.s) : False :=
    let ⟨_, _, l, r⟩ := isPreconnected_closed_iff.mp c _ _
      (compact_motley m).isClosed (compact_motley n).isClosed Subset.rfl
      ⟨_, .inl a, a⟩ ⟨_, .inr b, b⟩
    Set.disjoint_left.mp d l r
  exact ColoredLink.ext (funext fun z => by_contradiction fun h => g _ (.inl h))
    (funext fun z => by_contradiction fun h => g _ (.inr h))

lemma union_empty (m : ColoredLink X.toOpenManifold) (d) : m.union (.empty _) d = m :=
  ColoredLink.ext (add_zero _) (add_zero _)

lemma carry_reverse {Y : Manifold.Collars.OrientedManifold 3}
    (F : Manifold.Collars.OrientedEmbedding X Y) (w : Frame X.toOpenManifold) :
    pushFrame F (reverse w) = reverse (pushFrame F w) :=
  (PushesFrame.eq ⟨by rw [← reverse_back,(PushesFrame.canonical ..).back'],
    fun _ h => by_contradiction fun g => h (carry_off F w ((supp_reverse _) ▸ g))⟩).symm

namespace ExchangeLaw

variable {M : Manifold.Collars.CollaredPiece 2} (R : ExchangeLaw)
include R

lemma pure_twistDegree {w f} (t : CompactFraming (Inner M) w)
    (c : OrientedLoop M.inside.orientation w f) (s : TangleCategory.support w = range f) :
    ∃ n : ColoredLink (Inner M), n.blue = reverse w ∧ RealizedDegree M (.blueLink w t) n 0 := by
  obtain ⟨D, n, m, l, d, e, h, k, j⟩ := StrandExchange.correction (.blueLink w t) c
  have z : l = .empty _ := by
    apply spectator_empty (d := d)
    · rw [← k, ColoredLink.blueLink_s, s]; exact isPreconnected_range c.ct
    obtain ⟨x,b⟩ : (TangleCategory.support m.blue).Nonempty := by rw [h.aligned.support]; apply range_nonempty
    exact ⟨x, .inl b⟩
  subst l
  have g := WritheRelation.strandExchange (d := e) (e := d) h
  rw [union_empty, union_empty] at g
  rw [union_empty] at k j
  rw [k]
  refine ⟨n,j.trans ?_,RealizedDegree.first g (R _ h)⟩
  change piecewiseFrame (range f) (reverse w) w = reverse w
  funext x
  by_cases i : x ∈ range f
  · exact piecewiseFrame_in _ _ _ i
  rw [piecewiseFrame_out _ _ _ i, zero_of_off (show x ∉ TangleCategory.support w from s.symm ▸ i),
    zero_of_off (show x ∉ TangleCategory.support (reverse w) by rwa [supp_reverse,s])]

lemma twistDegree {m : ColoredLink (Inner M)} {f}
    (c : OrientedLoop M.inside.orientation m.blue f) :
    ∃ n, RealizedDegree M m n 0 ∧ n.blue = revertAlong m.blue f := by
  obtain ⟨N, H, g, w, t, rfl, rfl, d, s⟩ := Color.blue.excise c
  obtain ⟨n, z, p⟩ := R.pure_twistDegree (M := N) t d s
  refine ⟨_, p.extend H, ?_⟩
  let K := range (H.f.f ∘ g)
  have a : TangleCategory.support (pushFrame H.f w) = K := by rw [(PushesFrame.canonical ..).supp_eq,s]; exact (range_comp ..).symm
  change pushFrame H.f n.blue + H.complement.blue = piecewiseFrame K
    (reverse (pushFrame H.f w + H.complement.blue)) (pushFrame H.f w + H.complement.blue)
  rw [z, carry_reverse]
  funext x
  rw [Pi.add_apply]
  by_cases i : x ∈ K
  · obtain ⟨y, rfl⟩ := carry_off H.f w (a.symm ▸ i)
    rw [piecewiseFrame_in _ _ _ i]
    unfold reverse
    rw [Pi.add_apply, H.spare_blue, add_zero, add_zero]
  rw [piecewiseFrame_out _ _ _ i, Pi.add_apply]
  congr 1
  rw [zero_of_off (show x ∉ TangleCategory.support (pushFrame H.f w) by rwa [a]),
    zero_of_off (show x ∉ TangleCategory.support (reverse (pushFrame H.f w)) by rwa [supp_reverse,a])]

lemma replace_blue {m : ColoredLink (Inner M)} {w v}
    (g : ReversalSequence M.inside.orientation w v) (e : m.blue = w) :
    ∃ n, RealizedDegree M m n 0 ∧ n.blue = v := by
  induction g with
  | refl => exact ⟨m,.refl m,e⟩
  | tail _ c ih =>
    obtain ⟨l, p, rfl⟩ := ih
    obtain ⟨n, q, r⟩ := R.twistDegree c
    exact ⟨n, p.trans q, r⟩

end ExchangeLaw
end Disk.WritheRelations

end

end OAI.Geometry.ExoticSphere

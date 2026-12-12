import OAI.Geometry.ExoticSphere.Excision.ProductCollars
import OAI.Geometry.Skein.BallGerm.Pullback

/-!
A tangle straight near the seam splits into two collared tangles with a fixed label permutation
along isotopies.
-/

/-! ## Splitting straight sheets -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open Manifold.TransverseHeight
open Skein.SeparatingCut (SignedPerm weight)

variable {c : Gluing} {p : Marks h s}
variable {l : LeftTangle s p} {n : RightTangle s p} {m m' : SeamTangle s p}

structure Straight (m : SeamTangle s p) (a : UnrestrictedSheet K W) : Prop where
  noLabels : Disjoint (range (centralSlice s)) a.centers
  center : ∀ᶠ t in 𝓝 (0 : Band), ∀ x, AgreesAtSeam m a.field (x, t)

lemma Straight.same {a : UnrestrictedSheet K W} (h : SeamIsotopy.Straight m a)
    (h' : SeamIsotopy.Straight m' a) :
    m = m' := by
  refine (basedTangleEquiv _).injective (DecoratedTangle.ext (funext fun x => ?_))
  have hh : seamField m (x, 0) = seamField m' (x, 0) :=
    (h.center.self_of_nhds x).symm.trans (h'.center.self_of_nhds x)
  refine (gaugePull_cancel ?_).mp hh
  rw [d_fst]
  exact fun v => ⟨(v, 0), rfl⟩

lemma Straight.relist {a b : UnrestrictedSheet K W} (h : SeamIsotopy.Straight m a) {z}
    (e : SignedPermutation a z b) :
    SeamIsotopy.Straight m b :=
  ⟨e.centers ▸ h.noLabels, e.1 ▸ h.center⟩

lemma sheet_uniformBoundaryCollar {x : EnhancedSewing.PhasedTangle (boundarySite h W)}
    (w : Sheet K x)
    {ι : Type*} (I : Set ι) :
    UniformBoundaryCollar I (fun _ => x) (fun _ => w.val.field) := by
  unfold UniformBoundaryCollar
  rw [← nearBoundary_eq]
  exact w.ends.mono fun _ h _ _ => h

variable {w : Sheet K (whole c l n)}

lemma Straight.ends (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) (i : Bool) :
    Ends (pieceBoundary c l n m i) (halfField s i w.val.field) := by
  have hr : UniformProductCollar (univ : Set Unit) (fun _ => m) (fun _ => w.val.field) :=
    h.center.mono fun _ ht _ _ => ht
  unfold Ends
  rw [nearBoundary_eq]
  exact (hr.uniformBoundaryCollar hc (uniformEnds _ m) (sheet_uniformBoundaryCollar w _) i).mono
    fun _ hz => hz () trivial

abbrev pieceSpace (s : Manifold.Collars.CornerCut W) (i : Bool) := Interior (piece s i)

abbrev RestrictsToPiece (s : Manifold.Collars.CornerCut W) (i : Bool) (a : UnrestrictedSheet K W)
    (b : UnrestrictedSheet K (piece s i)) :=
  Restriction (pieceInclusion s i).f 1 a b

abbrev placedLabels (s : Manifold.Collars.CornerCut W) (i : Bool)
    (b : UnrestrictedSheet K (piece s i)) :
    List (LabeledGerm K (Interior W)) :=
  b.labeledGerms.map (LabeledGerm.map _ (pieceInclusion s i).f)

/-- Both pieces, in order. No seam condition (beyond having pieces). -/
structure GluesPieces (s : Manifold.Collars.CornerCut W) (a : UnrestrictedSheet K s.L)
    (b : UnrestrictedSheet K s.R) (w : UnrestrictedSheet K W) :
    Prop where
  left : halfField s false w.field = a.field
  right : halfField s true w.field = b.field
  pins : w.labeledGerms = placedLabels s false a ++ placedLabels s true b

section Lists

abbrev pieceInterior (s : Manifold.Collars.CornerCut W) (i : Bool) := range (pieceInclusion s i).f

abbrev labelsInPiece (K : BallOperations) (s : Manifold.Collars.CornerCut W) (i : Bool) :
    Set (LabeledGerm K (Interior W)) :=
  LabeledGerm.center ⁻¹' pieceInterior s i

variable {i : Bool} {b : UnrestrictedSheet K (piece s i)} {j : LabeledGerm K (Interior W)}

lemma over_placedLabels (hj : j ∈ placedLabels s i b) : j ∈ labelsInPiece K s i := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨k.center, (LabeledGerm.center_map ..).symm⟩

lemma apart_pieceInterior (hj : j ∈ labelsInPiece K s i) : j ∉ labelsInPiece K s (!i) :=
  let ⟨x, hx⟩ := hj
  fun h => pieceInclusion_apart s i x (hx.symm ▸ h)

lemma not_over_placedLabels (hj : j ∈ placedLabels s i b) : j ∉ labelsInPiece K s (!i) :=
  apart_pieceInterior (over_placedLabels hj)

lemma over_avoidsLabels (hj : j ∈ labelsInPiece K s i) : j.center ∉ range (centralSlice s) :=
  let ⟨x, hx⟩ := hj
  hx ▸ pieceInclusion_not_centralSlice s i x

lemma part_placedLabels :
    Algebra.KoszulSign.restrict (placedLabels s i b) (labelsInPiece K s i) = placedLabels s i b :=
  Algebra.KoszulSign.restrict_all fun _ => over_placedLabels

lemma part_not_placedLabels :
    Algebra.KoszulSign.restrict (placedLabels s i b) (labelsInPiece K s (!i)) = [] :=
  Algebra.KoszulSign.restrict_none fun _ => not_over_placedLabels

abbrev permutationSign (s : Manifold.Collars.CornerCut W) (a : UnrestrictedSheet K W) :=
  Algebra.KoszulSign.unshuffle LabeledGerm.gradeZ (labelsInPiece K s true) a.labeledGerms

lemma permutationSign_pieceLabels {a : UnrestrictedSheet K W}
    (h : Disjoint (range (centralSlice s)) a.centers) :
    SignedPerm LabeledGerm.gradeZ a.labeledGerms (a.marked (pieceInterior s false) ++ a.marked
        (pieceInterior s true)) (permutationSign s a) := by
  have e :
      Algebra.KoszulSign.restrict a.labeledGerms (labelsInPiece K s true)ᶜ =
        a.marked (pieceInterior s false) :=
    Algebra.KoszulSign.restrict_congr fun j hj =>
      ⟨fun hn => (pieceInclusion_cover s j.center (fun he => disjoint_left.mp h he ⟨j, hj, rfl⟩)).resolve_right hn,
        fun hv => apart_pieceInterior hv⟩
  rw [←e]
  exact Algebra.KoszulSign.signedPerm_restrict ..

variable {a : UnrestrictedSheet K s.L} {b' : UnrestrictedSheet K s.R} {z : UnrestrictedSheet K W}

namespace GluesPieces

lemma half_left (h : GluesPieces s a b' z) : RestrictsToPiece s false z a := by
  refine ⟨h.left, ?_⟩
  change placedLabels s false a = Algebra.KoszulSign.restrict z.labeledGerms
    (labelsInPiece K s false)
  rw [h.pins, Algebra.KoszulSign.restrict_append, part_placedLabels]
  erw [part_not_placedLabels (b := b') (i := true), List.append_nil]

lemma half_right (h : GluesPieces s a b' z) : RestrictsToPiece s true z b' := by
  refine ⟨h.right, ?_⟩
  change placedLabels s true b' = Algebra.KoszulSign.restrict z.labeledGerms
    (labelsInPiece K s true)
  rw [h.pins, Algebra.KoszulSign.restrict_append, part_placedLabels]
  erw [part_not_placedLabels (b := a) (i := false), List.nil_append]

lemma avoidsLabels (h : GluesPieces s a b' z) : Disjoint (range (centralSlice s)) z.centers := by
  rw [disjoint_right]
  rintro _ ⟨j, hj, rfl⟩
  rw [h.pins, List.mem_append] at hj
  exact hj.elim (fun h => over_avoidsLabels (over_placedLabels h)) (fun h => over_avoidsLabels
      (over_placedLabels h))

lemma permutationSign_one (h : GluesPieces s a b' z) : permutationSign s z = 1 := by
  unfold permutationSign
  rw [h.pins, Algebra.KoszulSign.unshuffle_append_all (fun _ => over_placedLabels)]
  exact Algebra.KoszulSign.unshuffle_none (fun _ => not_over_placedLabels (i := false))

end GluesPieces

end Lists

namespace Straight

def half (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) (i : Bool) :
    Sheet K (pieceBoundary c l n m i) :=
  let g := admissiblePullback_place (pieceInclusion s i) w.thick
  ⟨_, (g.isRestriction w.thick 1).admissible g w.thick .refl, h.ends hc i⟩

lemma split (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) (i : Bool) :
    RestrictsToPiece s i w.val (h.half hc i).val :=
  (admissiblePullback_place (pieceInclusion s i) w.thick).isRestriction w.thick 1

lemma half_eq (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) {i}
    {a : Sheet K (pieceBoundary c l n m i)} (ha : RestrictsToPiece s i w.val a.val) :
    h.half hc i = a :=
  Subtype.ext ((admissiblePullback_place (pieceInclusion s i) w.thick).unique w.thick
      (h.split hc i) ha)

abbrev left (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) :
    Sheet K (leftPieceWire c l m) := h.half hc false

abbrev right (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) :
    Sheet K (rightPieceWire c m n) := h.half hc true

lemma via (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) :
    SignedPerm LabeledGerm.gradeZ w.val.labeledGerms (placedLabels s false
        (h.left hc).val ++ placedLabels s true (h.right hc).val)
      (permutationSign s w.val) := by
  unfold placedLabels
  rw [(h.split hc false).labeledGerms, (h.split hc true).labeledGerms]
  exact permutationSign_pieceLabels h.noLabels

lemma sort (hc : c.PreservesSeam) (h : SeamIsotopy.Straight m w.val) :
    ∃ v : Sheet K (whole c l n), SignedPermutation w.val (permutationSign s w.val) v.val ∧
      SeamIsotopy.Straight m v.val ∧ GluesPieces s (h.left hc).val (h.right hc).val v.val := by
  let v := restoreGerms w (h.via hc).perm
  have e : SignedPermutation w.val (permutationSign s w.val) v.val := ⟨rfl, h.via hc⟩
  exact ⟨v, e, h.relist e, (h.split hc false).pull_mark, (h.split hc true).pull_mark, rfl⟩

end Straight

lemma mapPin_injective {U V : Manifold.Collars.OrientedManifold 4}
    (f : Manifold.Collars.OrientedEmbedding U V) :
    Injective (LabeledGerm.map (U := U) (K := K) V f.f) := by
  intro a b e
  let : Nonempty U.X := ⟨a.center⟩
  have h : LabeledGerm.map U (invFun f.f) ∘ LabeledGerm.map (U := U) (K := K) V f.f = id := by
    rw [←LabeledGerm.map_comp, (leftInverse_invFun f.inj).id, LabeledGerm.map_id]
  rw [← id_eq a, ← id_eq b, ← h, comp_apply, comp_apply, e]

lemma via_placedLabels (i : Bool) {a b : UnrestrictedSheet K (piece s i)} {z}
    (e : SignedPermutation a z b) :
    SignedPerm LabeledGerm.gradeZ (placedLabels s i a) (placedLabels s i b) z :=
  SignedPerm.map _ _ e.2

lemma halfOf_relist {i : Bool} {w v : UnrestrictedSheet K W}
    {a b : UnrestrictedSheet K (piece s i)} (ha : RestrictsToPiece s i w a)
      (hb : RestrictsToPiece s i v b)
    {z} (e : SignedPermutation w z v) : ∃ x, SignedPermutation a x b := by
  have p : (placedLabels s i a).Perm (placedLabels s i b) := by
    unfold placedLabels
    rw [ha.labeledGerms, hb.labeledGerms]
    exact Algebra.KoszulSign.restrict_perm e.2.perm
  obtain ⟨x, hx⟩ := SignedPerm.of_perm LabeledGerm.gradeZ p
  refine ⟨x, ?_, Algebra.KoszulSign.signedPerm_of_map (e := LabeledGerm.gradeZ)
      (f := LabeledGerm.map _ (pieceInclusion s i).f) hx
    (fun _ _ _ _ h => mapPin_injective (pieceInclusion s i) h)⟩
  rw [← ha.pull_mark, ← hb.pull_mark, e.1]

lemma Straight.half_relist (hc : c.PreservesSeam) {v : Sheet K (whole c l n)}
    (h : SeamIsotopy.Straight m w.val) (g : SeamIsotopy.Straight m v.val) {z}
      (e : SignedPermutation w.val z v.val) :
    ∃ x y, SignedPermutation (h.left hc).val x (g.left hc).val ∧
      SignedPermutation (h.right hc).val y (g.right hc).val ∧
      permutationSign s w.val * (x*y) = z * permutationSign s v.val := by
  obtain ⟨x, hx⟩ := halfOf_relist (h.split hc false) (g.split hc false) e
  obtain ⟨y, hy⟩ := halfOf_relist (h.split hc true) (g.split hc true) e
  exact ⟨x, y, hx, hy,
    ((h.via hc).trans ((via_placedLabels false hx).append (via_placedLabels true hy))).unique
      (e.2.trans (g.via hc)) (List.Nodup.of_map _ w.thick.distinctCenters)⟩

variable {k : ℕ} {P : OpenManifold k}

structure StraightFamily (s : Manifold.Collars.CornerCut W) (P : OpenManifold k) (I : Set P.X)
    {p : Marks h s} (m : P.X → SeamTangle s p)
    {z : EnhancedSewing.PhasedTangle (boundarySite h W)} (w : P.X → Sheet K z) :
      Prop extends SheetFamily P I w where
  straight (q) : SeamIsotopy.Straight (m q) (w q).val
  uniformProductCollar : UniformProductCollar I m (fun q => (w q).val.field)
  isFamily : DecoratedTangleFamilyOn P I (decoratedTangle ∘ m)

namespace StraightFamily

variable {I : Set P.X} {m : P.X → SeamTangle s p}
variable {w : P.X → Sheet K (whole c l n)} (u : StraightFamily s P I m w)

include u

lemma labels_stayInPiece (hI : IsPreconnected I) (i : Bool) :
    FixedCenters P I (fun q => (w q).val) (fun _ => pieceInterior s i) := by
  intro x hx hd p hp q hq hi
  have hdj : Disjoint (pieceInterior s i) (pieceInterior s (!i)) := disjoint_left.mpr (by
    rintro _ ⟨a, rfl⟩; exact pieceInclusion_apart s i a)
  have hcov : x '' I ⊆ pieceInterior s i ∪ pieceInterior s (!i) := by
    rintro _ ⟨p, hp, rfl⟩
    have hc := pieceInclusion_cover s (x p) (disjoint_right.mp (u.straight p).noLabels (hd p hp))
    cases i
    · exact hc
    · exact hc.symm
  have ho : ∀ i, IsOpen (pieceInterior s i) := fun i => (pieceInclusion s i).embedding.isOpen_range
  rcases IsPreconnected.subset_or_subset (ho i) (ho (!i)) hdj hcov (hI.image _ hx) with h|h
  · exact h ⟨_, hq, rfl⟩
  · exact (disjoint_left.mp hdj hi (h ⟨_, hp, rfl⟩)).elim

lemma permutationSign_const (hI : IsPreconnected I) {p q : P.X} (hp : p ∈ I) (hq : q ∈ I) :
    permutationSign s (w p).val = permutationSign s (w q).val := by
  obtain ⟨l, hl⟩ := u.spread.chartsRepresent
  unfold permutationSign
  rw [hl.labeledGerms p hp, hl.labeledGerms q hq, Algebra.KoszulSign.unshuffle_map,
      Algebra.KoszulSign.unshuffle_map]
  refine Algebra.KoszulSign.unshuffle_congr fun i hi => ?_
  have hc : ContinuousOn (fun p => i.center p) I := fun p hp =>
    (((hl.coneFamily i hi).smooth p hp).continuous hp).comp (f := fun x => (x, 0)) (s := I)
      (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun _ => id)
  have hd : ∀ p ∈ I, i.center p ∈ (w p).val.centers :=
    fun p hp => ⟨i.labeledGerm p, by rw [hl.labeledGerms p hp]; exact List.mem_map_of_mem hi, rfl⟩
  exact ⟨u.labels_stayInPiece hI true _ hc hd p hp q hq, u.labels_stayInPiece hI true _ hc hd q hq p
      hp⟩

lemma half (hc : c.PreservesSeam) (hI : IsPreconnected I) (i : Bool)
    (hv : DecoratedTangleFamilyOn P I (fun q => decoratedTangle (pieceBoundary c l n (m q) i))) :
    SheetFamily P I (fun q => (u.straight q).half hc i) := by
  have hg : PullbackFamily (U := pieceSpace s i) P I (fun _ => (pieceInclusion s i).f)
      (fun q => (w q).val) :=
    ⟨fun q _ => admissiblePullback_place _ (w q).thick,
      fun z _ => ((place_here (pieceInclusion s i) _).smoothAt.comp smoothAt_snd).smoothGermWithin, u.labels_stayInPiece hI i⟩
  refine ⟨hv, hg.diagramFamily u.spread .refl (fun q _ => (u.straight q).split hc i), ?_⟩
  have hd : UniformEnds I m := by
    unfold UniformEnds
    rw [← nearBoundary_eq]
    exact (eventually_edge_iff.mp u.isFamily.collar).mono fun _ h q hq z => h z q hq
  rw [nearBoundary_eq]
  have he := u.ends
  rw [nearBoundary_eq] at he
  exact u.uniformProductCollar.uniformBoundaryCollar hc hd he i

end StraightFamily

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

/-! ## Staying on the seam -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

section Continuity
variable {k : ℕ} {A : OpenManifold k} {x : A.X}

private lemma continuousAt_euclideanDerivative {x : Skein.Euclidean k}
    {f : Skein.Euclidean k → Skein.Euclidean 2}
    (hf : SmoothAt (TangleCategory.Euclidean k) (TangleCategory.Euclidean 2) f x) :
      ContinuousAt (derivAt (TangleCategory.Euclidean k) (TangleCategory.Euclidean 2) f) x := by
  have e : derivAt (TangleCategory.Euclidean k) (TangleCategory.Euclidean 2) f = fderiv ℝ f :=
    funext fun _ => mfderiv_eq_fderiv
  rw [e]
  have h := (contMDiffAt_iff_contDiffAt (f := f)).mp hf.atPoint
  exact h.continuousAt_fderiv (by simp)

private lemma deriv_eq_of_eventuallyEq {f g : A.X → Skein.Euclidean 2}
    (hf : SmoothAt A (TangleCategory.Euclidean 2) f x) (hg : SmoothAt A
        (TangleCategory.Euclidean 2) g x)
    (h : ∃ᶠ y in 𝓝 x, derivAt A (TangleCategory.Euclidean 2) f y =
        derivAt A (TangleCategory.Euclidean 2) g y) :
    derivAt A (TangleCategory.Euclidean 2) f x = derivAt A (TangleCategory.Euclidean 2) g x := by
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo A (TangleCategory.Euclidean k), x ∈ c.source :=
    A.atlas.exists_euclidean_chart x
  have hc' : LocalDiffeoAt A (TangleCategory.Euclidean k) c x := localDiffeoAt_partialDiffeo c hc
  let b := hc'.inv
  have hb : LocalDiffeoAt (TangleCategory.Euclidean k) A b (c x) := hc'.localDiffeoAt_inv
  have hx : b (c x) = x := hc'.at_inv
  suffices j :
      derivAt A (TangleCategory.Euclidean 2) f (b (c x)) = derivAt A (TangleCategory.Euclidean 2) g
        (b (c x)) from by
    rwa [hx] at j
  rw [← hx] at hf hg h
  have j :
      derivAt (TangleCategory.Euclidean k) (TangleCategory.Euclidean 2) (f ∘ b) (c x) =
        derivAt (TangleCategory.Euclidean k) (TangleCategory.Euclidean 2) (g ∘ b) (c x) := by
    apply tendsto_nhds_unique_of_frequently_eq (continuousAt_euclideanDerivative
        (hf.comp hb.smoothAt)) (continuousAt_euclideanDerivative (hg.comp hb.smoothAt))
    rw [← hb.map, frequently_map] at h
    refine (h.and_eventually (hb.smoothAt.near.and (hb.continuous.eventually
            (hf.near.and hg.near)))).mono ?_
    rintro y ⟨eq, s, sf, sg⟩
    rw [sf.d_comp s, sg.d_comp s, eq]
  rw [hf.d_comp hb.smoothAt, hg.d_comp hb.smoothAt] at j
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u, rfl⟩ := hb.bij.2 v
  exact DFunLike.congr_fun j u

lemma close_regular {a b : Frame A}
    (ha : RegularFrameAt A a x) (hb : RegularFrameAt A b x)
    (h : ∃ᶠ y in 𝓝 x, a y = b y ∧ y ∈ TangleCategory.support a) :
    a x = b x := by
  have hx : x ∈ TangleCategory.support a := by
    by_contra hn
    exact h ((ha.off hn).mono fun _ hy h => hy h.2)
  have hx' : x ∈ TangleCategory.support b := by
    by_contra hn
    exact h ((hb.off hn).mono fun _ hy ⟨e, k⟩ => hy (show b _ ≠ 0 from e ▸ k))
  obtain ⟨f, hf, sf⟩ := ha
  obtain ⟨g, hg, sg⟩ := hb
  rw [← (sf.self_of_nhds.2 hx).2, ← (sg.self_of_nhds.2 hx').2]
  apply deriv_eq_of_eventuallyEq hf hg
  refine (h.and_eventually (sf.and sg)).mono ?_
  rintro y ⟨⟨e, h⟩, s, t⟩
  rw [(s.2 h).2, (t.2 (show b _ ≠ 0 from e ▸ h)).2, e]

lemma close_field {a b : Field A} {L : A.X → LocalPhases}
    (ha : CompatibleAt h A L a univ x) (hb : CompatibleAt h A L b univ x)
    (hw : a.frame =ᶠ[𝓝 x] b.frame) (he : ∃ᶠ y in 𝓝 x, a y = b y) :
    a x = b x := by
  refine Fiber.ext hw.self_of_nhds ?_
  cases h with
  | bare => exact (ha.unphased rfl).trans (hb.unphased rfl).symm
  | lifted =>
    have hc : CompatibleAt .lifted A L (makeField b.frame a.phase) univ x :=
      ha.congr_sep trivial (.refl ..) hw (.refl ..)
    have ct : ContinuousAt (a.phase / b.phase) x :=
      ((hc.phased rfl).continuous (hb.phased rfl)).continuousAt univ_mem
    apply div_eq_one.mp
    exact tendsto_nhds_unique_of_frequently_eq ct tendsto_const_nhds
      (he.mono fun _ e => div_eq_one.mpr (congrArg Fiber.phase e))

end Continuity

lemma around_zero {P : Band → Prop}
    (h : ∀ i : Bool, ∀ᶠ t in inwardGerm, P (depth i t)) :
    ∀ᶠ t in 𝓝 (0 : Band), t ≠ 0 → P t := by
  obtain ⟨d, hd⟩ := inwardGerm_iff.mp ((h false).and (h true))
  have z : |(0:Band).val| < d.val := by rw [show (0:Band).val = 0 from rfl,abs_zero]; exact d.2.1
  filter_upwards [continuous_subtype_val.abs.continuousAt.eventually (eventually_lt_nhds z)]
    with t ht he
  obtain ⟨i, u, rfl⟩ := depth_span t he
  rw [depth_abs] at ht
  cases i
  · exact (hd u ht).1
  · exact (hd u ht).2

lemma frequently_off_slice (s : Manifold.Collars.CornerCut W)
    (x : s.seam.toCollaredPiece.inside.X) :
    ∃ᶠ z in 𝓝 ((x, 0) : (SeamCollar s).X), z.2 ≠ 0 :=
  (tendsto_const_nhds.prodMk_nhds (tends_depth false)).frequently
    (Eventually.of_forall (depth_ne false)).frequently

variable {c : Gluing} {p : Marks h s}
variable {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}

abbrev ApproachesSeam (s : Manifold.Collars.CornerCut W) (a : UnrestrictedSheet K W) :=
  ∀ x, centralSlice s x ∈ TangleCategory.support a.w →
    ∃ᶠ z in 𝓝 (centralSlice s x), z ∈ TangleCategory.support a.w ∧ z ∉ range (centralSlice s)

abbrev PuncturedProductCollar (m : SeamTangle s p) (a : UnrestrictedSheet K W) :=
  ∀ᶠ t in 𝓝 (0 : Band), t ≠ 0 → ∀ x, AgreesAtSeam m a.field (x, t)

lemma puncturedProductCollar_of_halves {w : Sheet K (whole c l n)}
    (hc : c.PreservesSeam)
    {a : Sheet K (leftPieceWire c l m)} {b : Sheet K (rightPieceWire c m n)}
    (hL : halfField s false w.val.field = a.val.field)
    (hR : halfField s true w.val.field = b.val.field) :
    PuncturedProductCollar m w.val := by
  apply around_zero
  intro i
  let u := (univ : Set Unit)
  have := uniformBoundaryCollar_iff hc (uniformEnds u m) (sheet_uniformBoundaryCollar w u) i
  refine (this.mp ?_).mono fun t ht => ht () trivial
  cases i
  · simp_rw [hL]
    exact sheet_uniformBoundaryCollar a u
  · simp_rw [hR]
    exact sheet_uniformBoundaryCollar b u

variable {a : UnrestrictedSheet K W}

lemma puncturedProductCollar_near (ha : PuncturedProductCollar m a)
    (x : s.seam.toCollaredPiece.inside.X) :
    ∀ᶠ z in 𝓝 ((x, 0) : (SeamCollar s).X), z.2 ≠ 0 → AgreesAtSeam m a.field z :=
  (continuous_snd.continuousAt.tendsto.eventually ha).mono fun z hz h => hz h z.1

lemma fst_onto (s : Manifold.Collars.CornerCut W) (z : (SeamCollar s).X) :
    Surjective (derivAt (SeamCollar s) (Inner s.seam.toCollaredPiece) Prod.fst z) := by
  rw [d_fst]
  exact fun v => ⟨(v, 0), rfl⟩

lemma supp_seamTangle (m : SeamTangle s p) (z : (SeamCollar s).X) :
    z ∈ TangleCategory.support (seamField m).frame ↔ z.1 ∈ TangleCategory.support (decoratedTangle m).field.frame :=
  not_congr (cancel_d (b' := 0) (fst_onto s z))

lemma framed_seamTangle (m : SeamTangle s p) (z : (SeamCollar s).X) :
    CompatibleAt h (SeamCollar s) 1 (seamField m) univ z :=
  let hm := (decoratedTangle m).compatible z.1
  hm.pull smoothAt_fst (.of_forall fun _ => trivial) .refl
    (fun hx => (hm.regularFrame.surjective hx).comp (fst_onto s z))

lemma lift_near (hs : ApproachesSeam s a) (x)
    (hx : (x, 0) ∈ TangleCategory.support (collarField s a.field).frame) :
    ∃ᶠ z in 𝓝 ((x, 0) : (SeamCollar s).X), z ∈ TangleCategory.support (collarField s a.field).frame ∧ z.2 ≠ 0 := by
  have hn := collar_localDiffeo s (x, 0)
  have h := hs x (hn.supp_iff.mp hx)
  unfold centralSlice at h
  rw [← hn.map, frequently_map] at h
  exact h.mono fun z hz => ⟨(collar_localDiffeo s z).supp_iff.mpr hz.1,
    fun e => hz.2 ((collar_centralSlice s z.1 z.2).mpr e)⟩

lemma lift_seamTangle (x) (hx : (x, 0) ∈ TangleCategory.support (seamField m).frame) :
    ∃ᶠ z in 𝓝 ((x, 0) : (SeamCollar s).X), z ∈ TangleCategory.support (seamField m).frame ∧ z.2 ≠ 0 :=
  (tendsto_const_nhds.prodMk_nhds (tends_depth false)).frequently
    (Eventually.of_forall (fun u => ⟨(supp_seamTangle m _).mpr ((supp_seamTangle m (x, 0)).mp hx),
            depth_ne false u⟩)).frequently

section
variable (ha : Admissible h 1 a)
  (hd : Disjoint (range (centralSlice s)) a.centers)
  (hs : ApproachesSeam s a)
  (hm : PuncturedProductCollar m a)

include ha hd

lemma framed_collar (x) : CompatibleAt h (SeamCollar s) 1 (collarField s a.field) univ (x, 0) :=
  let hn := collar_localDiffeo s (x, 0)
  let hg := ha.phaseCompatible (collar s (x, 0)) (disjoint_left.mp hd (mem_range_self x))
  hg.pull (W := univ) hn.smoothAt (.of_forall fun _ => trivial) .refl
    (fun hx => (hg.regularFrame.surjective hx).comp hn.bij.2)

include hs hm
lemma collar_frame (x) : (collarField s a.field).frame (x, 0) = (seamField m).frame (x, 0) := by
  have g := (framed_collar ha hd x).regularFrame
  have g' := (framed_seamTangle m (x, 0)).regularFrame
  have e := puncturedProductCollar_near hm x
  by_cases hx : (x, 0) ∈ TangleCategory.support (collarField s a.field).frame
  · exact close_regular g g' (((lift_near hs x hx).and_eventually e).mono
      fun _ ⟨⟨hz, h⟩, he⟩ => ⟨congrArg Fiber.frame (he h), hz⟩)
  by_cases hy : (x, 0) ∈ TangleCategory.support (seamField m).frame
  · exact (close_regular g' g (((lift_seamTangle x hy).and_eventually e).mono
      fun _ ⟨⟨hz, h⟩, he⟩ => ⟨congrArg Fiber.frame (he h).symm, hz⟩)).symm
  exact (not_not.mp hx).trans (not_not.mp hy).symm

lemma center_zero (x) : AgreesAtSeam m a.field (x, 0) := by
  have e := puncturedProductCollar_near hm x
  refine close_field (framed_collar ha hd x) (framed_seamTangle m (x, 0)) ?_
    (((frequently_off_slice s x).and_eventually e).mono fun _ ⟨hz, h⟩ => h hz)
  filter_upwards [e]
  rintro ⟨y, t⟩ h
  by_cases ht : t = 0
  · subst t; exact collar_frame ha hd hs hm y
  · exact congrArg Fiber.frame (h ht)

lemma straight_of_puncturedProductCollar : SeamIsotopy.Straight m a :=
  ⟨hd, hm.mono fun t ht => by
    by_cases e : t = 0
    · subst t; exact center_zero ha hd hs hm
    · exact ht e⟩

end

theorem straight_of_halves {w : Sheet K (whole c l n)}
    (hc : c.PreservesSeam)
    {a : Sheet K (leftPieceWire c l m)} {b : Sheet K (rightPieceWire c m n)}
    (hL : halfField s false w.val.field = a.val.field)
    (hR : halfField s true w.val.field = b.val.field)
    (hd : Disjoint (range (centralSlice s)) w.val.centers)
    (hs : ApproachesSeam s w.val) : SeamIsotopy.Straight m w.val :=
  straight_of_puncturedProductCollar w.thick hd hs (puncturedProductCollar_of_halves hc hL hR)

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

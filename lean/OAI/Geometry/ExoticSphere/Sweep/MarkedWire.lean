import OAI.Geometry.ExoticSphere.Sweep.SupportGluing
import OAI.Geometry.Skein.WeightedTangle.Substitution

/-!
Record the marks and underlying frame of a diagram. These data are additive under superposition and
natural under placement.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {t : ∀ i, Skein.WeightedTangle.Site (L i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}

section

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {V : Type} [AddCommMonoid V] {a b : RawSupport S V}

namespace RawSupport

open Classical in
def footprint (g : Prop) (a : RawSupport S V) : SupportPair S :=
  if g then a.fullSupport else a.reducedSupport

lemma footprint_pos (h : g) : a.footprint g = a.fullSupport :=
  ite_eq_left h

lemma footprint_neg (h : ¬g) : a.footprint g = a.reducedSupport :=
  ite_eq_right h

lemma reducedSupport_footprint : a.reducedSupport ≤ a.footprint g := by
  unfold footprint; split
  · exact reducedSupport_le
  exact le_rfl

lemma footprint_fullSupport : a.footprint g ≤ a.fullSupport := by
  unfold footprint; split
  · exact le_rfl
  exact reducedSupport_le

lemma pre_footprint {f : T → S} (hf : Continuous f) :
    (a.pre f).footprint g ≤ supportBack f (a.footprint g) := by
  unfold footprint; split
  · exact le_rfl
  exact a.pre_reducedSupport hf

lemma const_footprint (a : RawSupport S V) :
    (totalSupport (fun _ : T => a)).footprint g ≤ supportBack Prod.snd (a.footprint g) :=
  a.pre_footprint continuous_snd

lemma pull_footprint {U : Type} [TopologicalSpace U] (a : T → RawSupport S V)
    {f : U → T} (hf : Continuous f) :
    (totalSupport (a ∘ f)).footprint g ≤ supportBack (Prod.map f id)
      ((totalSupport a).footprint g) :=
  (totalSupport a).pre_footprint (hf.prodMap continuous_id)

lemma slice_footprint (a : T → RawSupport S V) (p : T) :
    (a p).footprint g ≤ supportBack (Prod.mk p) ((totalSupport a).footprint g) :=
  (totalSupport a).pre_footprint (continuous_const.prodMk continuous_id)

end RawSupport

lemma Separated.footprint_sum (h : Separated a.reducedSupport b.reducedSupport) (g : Prop) :
    (a+b).footprint g = a.footprint g ⊔ b.footprint g := by
  unfold RawSupport.footprint; split
  · exact h.fullSupport_sum
  exact h.reducedSupport_sum

namespace RawSupport

variable {W : Type} [AddCommMonoid W]

structure Inside (f : T → S) (a : RawSupport S V) (b : RawSupport T W) : Prop where
  wire (c) : _root_.Function.support (a.w c) ⊆ f '' _root_.Function.support (b.w c)
  hole : a.hole ⊆ f '' b.hole

namespace Inside
variable {f : T → S} {d : RawSupport T W}

omit [TopologicalSpace S] [TopologicalSpace T] in
lemma totalSupport {U : Type} {f : U → T → S}
    {a : U → RawSupport S V} {d : U → RawSupport T W}
    (h : ∀ p, Inside (f p) (a p) (d p)) :
    Inside (fun z => (z.1, f z.1 z.2)) (RawSupport.totalSupport a) (RawSupport.totalSupport d) where
  wire c := by
    rintro ⟨p, y⟩ hy
    obtain ⟨x, hx, rfl⟩ := (h p).wire c hy
    exact ⟨(p, x), hx, rfl⟩
  hole := by
    rintro ⟨p, y⟩ hy
    obtain ⟨x, hx, rfl⟩ := (h p).hole hy
    exact ⟨(p, x), hx, rfl⟩

omit [TopologicalSpace S] [TopologicalSpace T] in
lemma nonblackSupport (h : Inside f a d) : a.nonblackSupport ⊆ f '' d.nonblackSupport := by
  rintro _ (r|⟨c,k,r⟩)
  · exact image_mono hole_nonblackSupport (h.hole r)
  obtain ⟨_, t, rfl⟩ := h.wire c r
  exact ⟨_, .inr ⟨c, k, t⟩, rfl⟩

omit [TopologicalSpace S] [TopologicalSpace T] in
lemma fullSupport (h : Inside f a d) : a.fullSupport ≤ supportPush f d.fullSupport :=
  ⟨h.nonblackSupport, union_subset (h.nonblackSupport.trans (image_mono nonblackSupport_active))
    ((h.wire 0).trans (image_mono subset_union_right))⟩

lemma footprint (h : Inside f a d) (o : IsOpenMap f) (i : Injective f) :
    a.footprint g ≤ supportPush f (d.footprint g) := by
  unfold RawSupport.footprint; split
  · exact h.fullSupport
  refine ⟨h.nonblackSupport, union_subset ((h.wire 0).trans (image_mono subset_union_left)) ?_⟩
  rintro _ ⟨r, c⟩
  obtain ⟨x, hx, rfl⟩ := h.nonblackSupport r
  refine ⟨x, .inr ⟨hx, ?_⟩, rfl⟩
  rw [← preimage_image_eq d.hole i]
  exact o.preimage_closure_subset_closure_preimage (closure_mono h.hole c)

end Inside
end RawSupport
end

open Skein.FramedCurve (pushFrame)

/-- Exterior recording wire and marks but not variable slots. -/
structure MarkedWire (X : Labels) (M : Manifold.Collars.CollaredPiece 2) where
  w : Profile M
  marks : Set (Mark X M)

namespace MarkedWire

variable {a b : MarkedWire X M}

lemma ext (hw : a.w = b.w) (hm : a.marks = b.marks) : a = b := by
  cases a; cases b; cases hw; cases hm; rfl

instance : Zero (MarkedWire X M) := ⟨⟨0,∅⟩⟩

instance : Add (MarkedWire X M) := ⟨fun a b => ⟨a.w+b.w, a.marks ∪ b.marks⟩⟩

instance : AddCommMonoid (MarkedWire X M) where
  add_assoc _ _ _ := ext (add_assoc ..) (union_assoc ..)
  zero_add _ := ext (zero_add _) (empty_union _)
  add_zero _ := ext (add_zero _) (union_empty _)
  add_comm _ _ := ext (add_comm ..) (union_comm ..)
  nsmul := nsmulRec

lemma w_zero : (0 : MarkedWire X M).w = 0 := rfl

lemma marks_zero : (0 : MarkedWire X M).marks = ∅ := rfl

lemma w_add : (a+b).w = a.w + b.w := rfl

lemma marks_add : (a+b).marks = a.marks ∪ b.marks := rfl

lemma sum_w (z : I → MarkedWire X M) (F : Finset I) :
    (∑ i ∈ F, z i).w = ∑ i ∈ F, (z i).w := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,w_zero]
  | @insert i F h ih => rw [Finset.sum_insert h,Finset.sum_insert h,w_add,ih]

lemma sum_marks (z : I → MarkedWire X M) (F : Finset I) :
    (∑ i ∈ F, z i).marks = ⋃ i ∈ F, (z i).marks := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [marks_zero]
  | @insert i F h ih =>
    rw [Finset.sum_insert h, marks_add, ih]
    simp

def push (e : Skein.WeightedTangle.Placement M N) (a : MarkedWire X M) : MarkedWire X N :=
  ⟨fun c => pushFrame e (a.w c), (fun z => z.post e) '' a.marks⟩

lemma push_zero (e : Skein.WeightedTangle.Placement M N) : push e (0 : MarkedWire X M) = 0 :=
  ext (funext fun _ => Skein.FramedCurve.pushesFrame_zero e) (image_empty _)

lemma push_add (e : Skein.WeightedTangle.Placement M N) (a b : MarkedWire X M) :
    push e (a+b) = push e a + push e b :=
  ext (funext fun _ => Skein.FramedCurve.pushesFrame_add ..) (image_union ..)

lemma push_push (f : Skein.WeightedTangle.Placement N R) (e : Skein.WeightedTangle.Placement M N)
    (a : MarkedWire X M) :
    push f (push e a) = push (e.comp f) a :=
  ext (funext fun _ => (Skein.FramedCurve.pushesFrame_then ..).symm) (image_image ..)

lemma push_refl (a : MarkedWire X M) :
    push (N := M) (Manifold.Collars.OrientedEmbedding.refl _) a = a :=
  ext (funext fun _ => (pullFrame_id _).symm.trans (Skein.FramedCurve.PushesFrame.canonical ..).back') (image_id _)

def chartRanges (m : Set (Mark X M)) := ⋃ z ∈ m, range z.placement.f

lemma chartRanges_union (m n : Set (Mark X M)) :
    chartRanges (m ∪ n) = chartRanges m ∪ chartRanges n :=
  biUnion_union ..

lemma chartRanges_mono : Monotone (chartRanges (X := X) (M := M)) :=
  fun _ _ h => iUnion₂_subset fun _ m _ k => mem_iUnion₂.mpr ⟨_, h m, k⟩

def framedSupport (a : MarkedWire X M) : FramedSupport M :=
  ⟨chartRanges a.marks, a.w⟩

lemma framedSupport_add (a b : MarkedWire X M) :
    (a+b).framedSupport = a.framedSupport + b.framedSupport :=
  RawSupport.ext (chartRanges_union ..) rfl

lemma framedSupport_zero : (0 : MarkedWire X M).framedSupport = 0 :=
  RawSupport.ext (show chartRanges ∅ = ∅ by simp [chartRanges]) rfl

lemma push_inside (e : Skein.WeightedTangle.Placement M N) (a : MarkedWire X M) :
    RawSupport.Inside e.f (push e a).framedSupport a.framedSupport where
  wire c := (Skein.FramedCurve.PushesFrame.canonical e (a.w c)).supp_eq.le
  hole := by
    refine iUnion₂_subset fun z hz => ?_
    rcases hz with ⟨w, h, rfl⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨w.placement.f x, mem_iUnion₂.mpr ⟨w, h, x, rfl⟩, rfl⟩

lemma hole {z} (m : z ∈ a.marks) (x) : z.placement.f x ∈ a.framedSupport.hole :=
  mem_iUnion₂.mpr ⟨z, m, x, rfl⟩

def InhabitedMarks (a : MarkedWire X M) : Prop :=
  ∀ z ∈ a.marks, Nonempty z.labelAtSite.chamber.inside.X

lemma disjoint_marks (h : Separated a.framedSupport.fullSupport b.framedSupport.fullSupport)
    (big : a.InhabitedMarks) :
    Disjoint a.marks b.marks :=
  disjoint_left.mpr fun z x y =>
    disjoint_left.mp h.high (RawSupport.hole_nonblackSupport (a.hole x (big z x).some))
      (RawSupport.hole_nonblackSupport (b.hole y _))

lemma cancel {c : MarkedWire X M} (eq : a+c = b+c)
    (h : Separated a.framedSupport.fullSupport c.framedSupport.fullSupport)
    (k : Separated b.framedSupport.fullSupport c.framedSupport.fullSupport)
    (big : c.InhabitedMarks) :
    a = b := by
  refine ext (add_right_cancel (congrArg w eq)) ?_
  have e : a.marks ∪ c.marks = b.marks ∪ c.marks := congrArg marks eq
  refine Subset.antisymm (fun z x => ?_) (fun z x => ?_)
  · exact ((Set.ext_iff.mp e z).mp (.inl x)).resolve_right
      (disjoint_right.mp (disjoint_marks h.symm big) x)
  · exact ((Set.ext_iff.mp e z).mpr (.inl x)).resolve_right
      (disjoint_right.mp (disjoint_marks k.symm big) x)

private lemma distribute {V : Type*} {a b A B : Set V} (e : a ∪ b = A ∪ B)
    (d : Disjoint b B) :
    (a ∩ A) ∪ B = a := by
  rw [inter_union_distrib_right, ← e, ← union_inter_distrib_left,
    disjoint_iff_inter_eq_empty.mp d.symm, union_empty]

lemma residue {A B : MarkedWire X M} (eq : a+b = A+B)
    (h : Separated a.framedSupport.fullSupport b.framedSupport.fullSupport)
    (k : Separated A.framedSupport.fullSupport B.framedSupport.fullSupport)
    (g : Separated b.framedSupport.fullSupport B.framedSupport.fullSupport)
    (big : b.InhabitedMarks) :
    ∃ z : MarkedWire X M, z + B = a ∧ z + b = A ∧
      Separated z.framedSupport.fullSupport b.framedSupport.fullSupport ∧
        Separated z.framedSupport.fullSupport B.framedSupport.fullSupport := by
  have d := disjoint_marks g big
  obtain ⟨p, l, r, s, t⟩ :=
    RawSupport.residue (by rw [← MarkedWire.framedSupport_add, ← MarkedWire.framedSupport_add, eq])
      h k g
  let z : MarkedWire X M := ⟨p.w, a.marks ∩ A.marks⟩
  have sub : z.framedSupport.hole ⊆ p.hole := by
    have f : z.framedSupport.hole ⊆ a.framedSupport.hole := chartRanges_mono inter_subset_left
    have f' : z.framedSupport.hole ⊆ A.framedSupport.hole := chartRanges_mono inter_subset_right
    rw [← l] at f
    rw [← r] at f'
    intro x hx
    rcases f hx with m|m
    · exact m
    rcases f' hx with n|n
    · exact n
    exact (disjoint_left.mp g.high (RawSupport.hole_nonblackSupport n)
        (RawSupport.hole_nonblackSupport m)).elim
  have high : z.framedSupport.nonblackSupport ⊆ p.nonblackSupport :=
    union_subset_union sub Subset.rfl
  have bold : z.framedSupport.fullSupport ≤ p.fullSupport :=
    ⟨high, union_subset_union high Subset.rfl⟩
  refine ⟨z, ext (congrArg RawSupport.w l) (distribute (congrArg marks eq) d),
    ext (congrArg RawSupport.w r) ?_, s.mono bold le_rfl, t.mono bold le_rfl⟩
  change (_ ∩ _) ∪ _ = _
  rw [inter_comm]
  exact distribute (congrArg marks eq.symm) d.symm

end MarkedWire

def markedWire (x : Term X g t s) : MarkedWire X M := ⟨x.profile, x.marks⟩

lemma term_ext {x y : Term X g t s}
    (h : markedWire x = markedWire y) (e : x.placements = y.placements) : x = y :=
  Term.ext (congrArg MarkedWire.w h) (congrArg MarkedWire.marks h) (congrFun e)

lemma markedWire_ext {x y : ClosedTerm X g s} (h : markedWire x = markedWire y) : x = y :=
  term_ext h (funext fun i => i.elim)

lemma markedWire_large (x : Term X g t s) (ne : Nonempty M.inside.X) :
    (markedWire x).InhabitedMarks := by
  obtain ⟨d, A, r⟩ := x.rep
  intro z hz
  obtain ⟨j, rfl⟩ := (Set.ext_iff.mp r.marks z).mpr hz
  exact (A.nondegenerateInputs (.inr j)).resolve_right fun e => e.1.false ne.some

lemma var_clean (x : Term X g t s) : (RawDiagram.mk x.placements x.profile).Clean where
  apart := by
    rintro i j h; refine disjoint_left.mpr ?_
    rintro _ ⟨p, rfl⟩; exact x.distinct h p
  erased := x.erase
  big i := by
    obtain ⟨d, A, _⟩ := x.rep
    rcases A.nondegenerateInputs (.inl i) with b|⟨e,k⟩
    · exact .inl b
    exact .inr ⟨e, ⟨fun _ _ => Sum.inl.inj (k.allEq ..)⟩⟩

lemma paste_fill (x : Term X g t s) (v : ∀ i, Profile (L i)) :
    x.paste v = (RawDiagram.mk x.placements x.profile).fill v := by
  have := x.finite
  exact (x.paste_unique v _ (fun c _ h => RawDiagram.fill_ext (RawDiagram.mk x.placements x.profile)
        v c h)
    (fun i c => (var_clean x).fill_read v c i)).symm

lemma markedWire_windowCompatibility (x : Term X g t s)
    {J : I → Type} {K : Type} {L' : K → Manifold.Collars.CollaredPiece 2}
    {r : ∀ i, J i → K}
    (v : ∀ k, Skein.WeightedTangle.Site (L' k)) (hr : InputPartition r)
    (y : ∀ i, Term X g (fun j => v (r i j)) (t i)) :
    markedWire (x.splice v hr y) = markedWire x + ∑ᶠ i, (markedWire (y i)).push
      (x.placements i) := by
  have := x.finite
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  apply MarkedWire.ext
  · rw [MarkedWire.w_add, MarkedWire.sum_w]
    change (x.splice v hr y).profile = _
    rw [Term.splice_profile, paste_fill]
    funext c
    rw [RawDiagram.fill, finsum_eq_sum_of_fintype, Pi.add_apply, Finset.sum_apply]
    rfl
  · rw [MarkedWire.marks_add, MarkedWire.sum_marks]
    change (x.splice v hr y).marks = _
    simp only [Term.splice_marks, Finset.mem_univ, iUnion_true]
    rfl

lemma markedWire_plug (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) :
    markedWire (x.plug y) = markedWire x + ∑ᶠ i, (markedWire (y i)).push (x.placements i) :=
  markedWire_windowCompatibility ..

lemma markedWire_fill (A : Context X g u s) (x : ClosedTerm X g u) :
    markedWire (A.fill x) = markedWire A + (markedWire x).push (A.placements ()) := by
  rw [Context.fill, markedWire_plug, finsum_eq_sum_of_fintype, Fintype.sum_unique]

lemma markedWire_on (A : Context X g u s) (x : Term X g t u) :
    markedWire (A.onTerm x) = markedWire A + (markedWire x).push (A.placements ()) := by
  rw [Context.onTerm, markedWire_windowCompatibility, finsum_eq_sum_of_fintype, Fintype.sum_unique]

lemma markedWire_pre (A : Context X g u s) {v : Skein.WeightedTangle.Site R} (B : Context X g v u) :
    markedWire (A.pre B) = markedWire A + (markedWire B).push (A.placements ()) :=
  markedWire_on ..

def framedSupport (x : Term X g t s) : FramedSupport M :=
  ⟨(markedWire x).framedSupport.hole ∪ slotImages x.placements, x.profile⟩

lemma framedSupport_phrase (x : ClosedTerm X g s) :
    framedSupport x = (markedWire x).framedSupport :=
  RawSupport.ext (show _ ∪ slotImages x.placements =
      _ by rw [slotImages, iUnion_of_empty, union_empty]) rfl

lemma hole_mark (x : Term X g t s) {z} (m : z ∈ x.marks) (p) :
    z.placement.f p ∈ (framedSupport x).hole := Or.inl ((markedWire x).hole m p)

lemma hole_variable (x : Term X g t s) (i p) :
    (x.placements i).f p ∈ (framedSupport x).hole := Or.inr (mem_iUnion.mpr ⟨_, _, rfl⟩)

lemma framedSupport_writer {d : LabelFamily X} {A : Presentation d t s} {x : Term X g t s}
    (h : Represents A x) :
    (underlyingDiagram A).framedSupport = framedSupport x := by
  refine RawSupport.ext (Subset.antisymm (iUnion_subset ?_)
    (union_subset (iUnion₂_subset ?_) (iUnion_subset ?_))) h.profile

  · rintro (i|j) _ ⟨p,rfl⟩
    · have hw := hole_variable x i p
      rw [← h.placements] at hw
      exact hw
    · exact hole_mark x ((Set.ext_iff.mp h.marks _).mp ⟨j, rfl⟩) p
  · intro z m
    obtain ⟨j, rfl⟩ := (Set.ext_iff.mp h.marks z).mpr m
    exact fun _ k => mem_iUnion.mpr ⟨.inr j, k⟩
  · intro i
    rw [← h.placements]
    exact fun _ k => mem_iUnion.mpr ⟨.inl i, k⟩

lemma framedSupport_add {x : ClosedTerm X g s}
    {y : Term X g t (vac M)} {z : Term X g t s}
    (h : markedWire z = markedWire x + markedWire y) (e : z.placements = y.placements) :
    framedSupport z = framedSupport x + framedSupport y := by
  rw [framedSupport_phrase]
  refine RawSupport.ext ?_ (congrArg MarkedWire.w h)
  rw [RawSupport.add_hole]
  change (markedWire z).framedSupport.hole ∪ slotImages z.placements = _
  rw [h, e, MarkedWire.framedSupport_add, RawSupport.add_hole, union_assoc]
  rfl

lemma framedSupport_push (e : Skein.WeightedTangle.Placement N M)
    {x : Term X g t u} {y : Term X g t s}
    (h : markedWire y = (markedWire x).push e)
    (hs : ∀ i, y.placements i = (x.placements i).comp e) :
    RawSupport.Inside e.f (framedSupport y) (framedSupport x) := by
  have k : RawSupport.Inside e.f (markedWire y).framedSupport (markedWire x).framedSupport :=
    h.symm ▸ MarkedWire.push_inside ..
  refine ⟨k.wire, union_subset (k.hole.trans (image_mono subset_union_left)) (iUnion_subset ?_)⟩
  intro i
  rw [hs]
  rintro _ ⟨p, rfl⟩; exact ⟨_, hole_variable x i p, rfl⟩

end Sweep

end

end OAI.Geometry.ExoticSphere

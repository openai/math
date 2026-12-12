module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialSingleton
public import OAI.AlgebraicGeometry.ZilberPink.AG.QPt

/-!
# Cover by closed-open pieces carrying special structure
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

variable {S : Type} [Var S]

structure ClopenPiece (special : Set S → Prop)
    {s : System} {Y : Type} [Var Y] (p : QuotientComponent s Y) (i : Y → S) : Prop where
  closed : ClosedImm i
  zo : ZO (range i)
  sp (W) : special (i '' W) ↔ p.Special W

structure ComponentCover (s : System) (special : Set S → Prop) (cm : Set S) : Prop where
  zi (A) : special A → ZI A
  point (x) : x ∈ cm ↔ special {x}
  panes (x) : ∃ (Y : Type) (_ : Var Y) (p : QuotientComponent s Y) (i : Y → S),
    ClopenPiece special p i ∧ x ∈ range i

variable {special : Set S → Prop} {cm : Set S} {s : System}
variable {Y : Type} [Var Y] {p : QuotientComponent s Y} {i : Y → S}

lemma ClopenPiece.capture (u : ClopenPiece special p i) {A} (a : ZI A) (n : (A ∩ range i).Nonempty) :
    A ⊆ range i := by
  apply subset_zcl.trans
  rw [← a.zcl_inter u.zo n]
  exact zcl_minimal inter_subset_right u.closed.zc_range

namespace ComponentCover
variable (h : ComponentCover s special cm)
include h

lemma pane {A} (a : ZI A) :
    ∃ (Y : Type) (_ : Var Y) (p : QuotientComponent s Y) (i : Y → S),
      ClopenPiece special p i ∧ A ⊆ range i := by
  obtain ⟨x,b⟩ := a.nonempty
  obtain ⟨_,_,_,_,u,r⟩ := h.panes x
  exact ⟨_,_,_,_,u,u.capture a ⟨x,b,r⟩⟩

lemma present {A} (a : ZI A) :
    ∃ (Y : Type) (_ : Var Y) (p : QuotientComponent s Y) (i : Y → S), ∃ W,
      ClopenPiece special p i ∧ i '' W = A := by
  obtain ⟨_,_,_,_,u,r⟩ := h.pane a
  exact ⟨_,_,_,_,_,u,image_preimage_eq_of_subset r⟩

lemma zc (A) (a : special A) : ZC A := by
  obtain ⟨_,_,_,_,W,u,rfl⟩ := h.present (h.zi A a)
  exact ((u.sp _).mp a).zc.image u.closed

lemma hull_eq (u : ClopenPiece special p i) {W} (w : ZI W) :
    specialClosure special (i '' W) = i '' p.hull W := by
  refine subset_antisymm ?_ (subset_iInter fun A => subset_iInter fun a => subset_iInter fun k => ?_)
  · have c := (u.sp _).mpr (p.special_hull w)
    exact specialClosure_min_zcl _ c (zcl_minimal (image_mono (subset_specialClosure _)) (h.zc _ c))
  · obtain ⟨x,b⟩ := w.nonempty
    have r := u.capture (h.zi _ a) ⟨_,k (subset_zcl ⟨x,b,rfl⟩),x,rfl⟩
    exact image_subset_iff.mpr
      (((u.sp _).mp (by rwa [image_preimage_eq_of_subset r])).min
        (image_subset_iff.mp (subset_zcl.trans k)))

lemma spec : SpecialSpec special where
  irr := h.zi
  closed := h.zc
  least A a := by
    refine ⟨⟨?_,zcl_subset_specialClosure _⟩,fun _ k => specialClosure_min_zcl _ k.1 k.2⟩
    obtain ⟨_,_,q,_,W,u,rfl⟩ := h.present a
    have w := u.closed.imm.zi_image_iff.mp a
    rw [h.hull_eq u w,u.sp]
    exact q.special_hull w

lemma defect_image (u : ClopenPiece special p i) {W} (w : ZI W) :
    defect special (i '' W) = defect p.Special W := by
  rw [defect,amplitude,h.hull_eq u w,u.closed.imm.dimZ_image,u.closed.imm.dimZ_image]
  rfl

lemma dense {A} (a : special A) : zcl (A ∩ cm) = A := by
  refine subset_antisymm (zcl_minimal inter_subset_left (h.zc _ a)) ?_
  obtain ⟨_,_,_,_,W,u,rfl⟩ := h.present (h.zi _ a)
  refine image_subset_iff.mpr (((u.sp _).mp a).cm_dense.ge.trans
    (zcl_minimal ?_ (zc_zcl.preimage u.closed.morph)))
  rintro y ⟨w,c⟩
  exact subset_zcl ⟨⟨y,w,rfl⟩,(h.point _).mpr (by simpa using (u.sp _).mpr c)⟩

lemma defined [QForm S] (q : ∀ x ∈ cm, QPt x) (A) (a : special A) :
    Defined A := by
  rw [← h.dense a]
  exact (defined_of_qpt fun _ k => q _ k.2).zcl

lemma shrink {S' : Type} [Var S'] {f : S' → S} (g : Imm f)
    (c : ZC (range f)) (o : ZO (range f)) :
    ComponentCover s (fun W => special (f '' W)) (f ⁻¹' cm) where
  zi _ a := g.zi_image_iff.mp (h.zi _ a)
  point x := by rw [mem_preimage,image_singleton,h.point]
  panes x := by
    obtain ⟨Y,_,p,i,u,y,e⟩ := h.panes (f x)
    have zi : ZI (range i) := image_univ ▸ h.zi _ ((u.sp _).mpr p.special_full)
    have r : range i ⊆ range f := by
      apply subset_zcl.trans
      rw [← zi.zcl_inter o ⟨_,⟨y,e⟩,x,rfl⟩]
      exact zcl_minimal inter_subset_right c
    choose j k using fun z => r (mem_range_self z)
    have q : range j = f ⁻¹' range i := by
      rw [← g.injective.preimage_image (range j), ← range_comp, show f ∘ j = i from funext k]
    have m : Imm j := g.comp_iff.mp (u.closed.imm.congr (fun z => (k z).symm))
    exact ⟨Y,_,p,j,⟨m.closedImm (by rw [q]; exact u.closed.zc_range.preimage g.morph),
      by rw [q]; exact u.zo.preimage g.morph,
      fun W => by rw [image_image,funext k,u.sp]⟩,y,g.injective ((k y).trans e)⟩

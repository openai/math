module

public import OAI.NumberTheory.Langlands.AG.GD.Extraction
public import OAI.NumberTheory.Langlands.AG.API
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-!
# Equivariant framings by a coset test

A generic construction over charted stacks. Input: frames in an affine group;
goodness defined at geometric points; locally liftable to good frames;
any frame differs from a good one by an element in a fixed closed set
iff good itself. A cocycle respects goodness.

The reduced space of good frames is closed. The actions required for
a frame cover are unambiguous on this reduction; construct them by
testing goodness at geometric points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open _root_.CategoryTheory Space Set

variable {k : Type} [Field k] {X : Space k}

structure FrameScene (G : GD X) (J : Space k) where
  roof : Set J.Pt
  good : Set (X ×ₛ J).Pt
  change : G.arr ⟶ J

namespace FrameScene

variable {G : GD X} {J : Space k} (s : FrameScene G J)

abbrev frames := (X ×ₛ J).red s.good
abbrev stage := s.frames.space
def foot : s.stage ⟶ X := s.frames.ι ≫ prod.fst
def dress : s.stage ⟶ J := s.frames.ι ≫ prod.snd

variable [∀ A, Group (J A)]

structure Valid : Prop where
  base : G.TileBase
  chart : Charted J
  affine : IsAffine J
  mul_map {A B} (φ : A ⟶ B) (x y : J A) :
    J.map φ (x * y) = J.map φ x * J.map φ y
  change_id {A} (x : X A) : s.change.app (G.id.app x) = 1
  change_comp {A} (a b : G.arr A) (h) :
    s.change.app (G.comp a b h) = s.change.app b * s.change.app a
  closed : IsClosed s.roof
  cover : FpqcSurj s.foot
  coset {K : Type} [Field K] [Algebra k K] [IsAlgClosed K]
    (x : X (CommAlgCat.of k K)) (g h : J (CommAlgCat.of k K))
    (hg : point (x,g) ⊥ ∈ s.good) :
    point (x, g*h) ⊥ ∈ s.good ↔ point h ⊥ ∈ s.roof
  move {K : Type} [Field K] [Algebra k K] [IsAlgClosed K]
    (a : G.arr (CommAlgCat.of k K)) (g : J (CommAlgCat.of k K))
    (hg : point (G.src.app a,g) ⊥ ∈ s.good) :
    point (G.tgt.app a, s.change.app a * g) ⊥ ∈ s.good

omit [∀ A, Group (J A)] in
lemma mem {A} (y : s.stage A) (p) :
    point (s.foot.app y,s.dress.app y) p ∈ s.good := by
  change point (s.frames.ι.app y) p ∈ _
  rw [← ptMap_point]
  exact (range_red s.good).subset (mem_range_self _)

lemma geometric (x : X.Pt) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (_ : IsAlgClosed K) (a : X (CommAlgCat.of k K)), point a ⊥ = x := by
  induction x using Pt.inductionField with
  | point K x =>
    let φ : CommAlgCat.of k K ⟶ CommAlgCat.of k (AlgebraicClosure K) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k K _)
    exact ⟨_,_,_,inferInstance,X.map φ x,(point_map ..).trans (congrArg _ (Subsingleton.elim ..))⟩

namespace Valid

variable {s} (h : s.Valid)
include h

def maps {A B} (φ : A ⟶ B) : J A →* J B :=
  MonoidHom.mk' (J.map φ) (h.mul_map φ)

set_option backward.isDefEq.respectTransparency.types false in
lemma good_closed : IsClosed s.good := by
  let f : X ×ₛ J ⟶ X := prod.fst
  let d : pb s.foot f ⟶ J :=
    ⟨fun y => (s.dress.app y.val.1)⁻¹ * y.val.2.2, by
      intro A B φ y
      change (s.dress.app (s.stage.map φ _))⁻¹ * J.map φ _ = h.maps φ (_ * _)
      rw [map_mul,map_inv,s.dress.naturality]; rfl⟩
  have q := h.cover.base (pb.isPullback _ f)
  apply q.quotient_pt.isClosed_preimage.mp
  convert h.closed.preimage (continuous_ptMap d) using 1
  ext a
  obtain ⟨K,_,_,_,⟨⟨y,x,g⟩,e⟩,rfl⟩ := geometric a
  change s.foot.app y = x at e
  subst x
  rw [mem_preimage, mem_preimage, ptMap_point, ptMap_point]
  have e := h.coset _ _ ((s.dress.app y)⁻¹ * g) (s.mem y ⊥)
  rw [mul_inv_cancel_left] at e
  exact e

variable [ChartedAPI k]

lemma charted : Charted s.stage :=
  (h.base.obj.prod h.chart).red h.good_closed.isLocallyClosed

omit h [∀ A, Group (J A)] [ChartedAPI k] in
lemma red_mem {W : Space k} (hw : Reduced W)
    (f : W ⟶ X ×ₛ J)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
      (w : W (CommAlgCat.of k K)), point (f.app w) ⊥ ∈ s.good)
    {A} (w : W A) : s.frames.mem (f.app w) := by
  obtain ⟨g,rfl⟩ := hw.exists_red_lift (T := s.good) f (by
    rintro _ ⟨a,rfl⟩
    obtain ⟨_,_,_,_,y,rfl⟩ := geometric a
    rw [ptMap_point]
    exact hf _ y)
  exact (g.app w).property

lemma act_here {A} (a : G.arr A) (y : s.stage A)
    (e : G.src.app a = s.foot.app y) :
    s.frames.mem (G.tgt.app a, s.change.app a * s.dress.app y) := by
  let f : pb G.src s.foot ⟶ X ×ₛ J :=
    prod.lift (pb.fst _ _ ≫ G.tgt)
      ⟨fun u => s.change.app u.val.1 * s.dress.app u.val.2, by
        intro A B φ u
        change s.change.app (G.arr.map φ _) * s.dress.app (s.stage.map φ _) = _
        rw [s.change.naturality,s.dress.naturality,h.mul_map]⟩
  refine red_mem (h.base.base (pb.isPullback ..) h.charted) f ?_ ⟨(a,y),e⟩
  rintro K _ _ _ ⟨⟨b,z⟩,hb⟩
  apply h.move b (s.dress.app z)
  change G.src.app b = s.foot.app z at hb
  rw [hb]
  exact s.mem ..

def action : G.Action s.foot where
  act a y e := ⟨_,h.act_here a y e⟩
  app_act _ _ _ := rfl
  act_map φ a y _ := by
    refine Subtype.ext (Prod.ext (G.tgt.naturality ..) ?_)
    change s.change.app _ * s.dress.app _ = J.map φ (_ * _)
    rw [s.change.naturality,s.dress.naturality,h.mul_map]
  act_id x y e := by
    apply Subtype.ext
    apply Prod.ext
    · change G.tgt.app _ = s.foot.app y
      rw [← e,G.src_id,G.tgt_id]
    · change s.change.app _ * s.dress.app y = s.dress.app y
      rw [h.change_id,one_mul]
  act_comp a b y _ _ := by
    refine Subtype.ext (Prod.ext (G.tgt_comp ..) ?_)
    change s.change.app _ * _ = s.change.app b * (s.change.app a * s.dress.app y)
    rw [h.change_comp,mul_assoc]

lemma rt_mem {A} (y : s.stage A) (u : (J.red s.roof).space A) :
    s.frames.mem (s.foot.app y, s.dress.app y * u.val) := by
  let f : s.stage ×ₛ (J.red s.roof).space ⟶ X ×ₛ J :=
    prod.lift (prod.fst ≫ s.foot) ⟨fun p => s.dress.app p.1 * p.2.val, by
      intro A B φ p
      change s.dress.app (s.stage.map φ _) * _ = _
      rw [s.dress.naturality,h.mul_map]; rfl⟩
  refine red_mem (h.charted.prod (h.chart.red h.closed.isLocallyClosed)).reduced f ?_ (y,u)
  rintro K _ _ _ ⟨v,t⟩
  exact (h.coset _ _ t.val (s.mem v _)).mpr
    ((range_red _).subset ⟨point t ⊥, rfl⟩)

def family : s.stage ×ₛ (J.red s.roof).space ⟶ s.stage where
  app p := ⟨_,h.rt_mem p.1 p.2⟩
  naturality φ p := by
    refine Subtype.ext (Prod.ext (s.foot.naturality ..) ?_)
    change s.dress.app (s.stage.map φ _) * _ = J.map φ (_ * _)
    rw [s.dress.naturality,h.mul_map]
    rfl

variable [IsAlgClosed k]

/-- Given a frame exists over k, k-points of the roof form a group by the coset test. -/
def troupe (y : s.stage (baseAlg k)) : Subgroup (J (baseAlg k)) where
  carrier := {g | point g ⊥ ∈ s.roof}
  mul_mem' {a b} ha hb := by
    apply (h.coset _ _ (a*b) (s.mem y ⊥)).mp
    rw [← mul_assoc]
    exact (h.coset _ _ b ((h.coset _ _ a (s.mem y ⊥)).mpr ha)).mpr hb
  one_mem' := (h.coset _ _ 1 (s.mem y ⊥)).mp (by rw [mul_one]; exact s.mem ..)
  inv_mem' {a} ha :=
    (h.coset _ _ a⁻¹ ((h.coset _ _ a (s.mem y ⊥)).mpr ha)).mp (by
      rw [mul_inv_cancel_right]
      exact s.mem ..)

variable (w : s.stage (baseAlg k))

def actor (g : h.troupe w) : (J.red s.roof).space (baseAlg k) :=
  ⟨g.val,(mem_red_iff _).mpr (fun p => by rw [Subsingleton.elim p ⊥]; exact g.property)⟩

def right (g : h.troupe w) : s.stage ⟶ s.stage where
  app y := h.family.app (y,(J.red s.roof).space.map (fromBase _) (h.actor w g))
  naturality φ y := by
    erw [← h.family.naturality]
    congr 1
    refine Prod.ext rfl ?_
    change (J.red s.roof).space.map _ _ = (J.red s.roof).space.map φ _
    rw [← Space.map_comp,fromBase_comp]

def coverOf (hex : h.action.gd.Extracts) :
    G.FrameCover s.foot (h.troupe w) where
  charted := h.charted
  cover := h.cover
  action := h.action
  extracts := hex
  right := h.right w
  one := by
    ext A y : 2
    refine Subtype.ext (Prod.ext rfl ?_)
    change s.dress.app y * h.maps (fromBase A) 1 = s.dress.app y
    rw [map_one,mul_one]
  mul g j := by
    ext A y : 2
    refine Subtype.ext (Prod.ext rfl ?_)
    let t := h.maps (fromBase A)
    change s.dress.app y * t (g * j : J (baseAlg k)) =
      (s.dress.app y * t g) * t j
    rw [map_mul,mul_assoc]
  equivariant g := ⟨fun _ => rfl,fun _ _ _ => Subtype.ext (Prod.ext rfl (mul_assoc ..))⟩
  transitive y z e := by
    let g := (s.dress.app y)⁻¹ * s.dress.app z
    have hg : g ∈ h.troupe w :=
      (h.coset _ _ g (s.mem y ⊥)).mp (by
        rw [e, show _ = s.dress.app z from mul_inv_cancel_left ..]
        exact s.mem ..)
    refine ⟨⟨g,hg⟩,Subtype.ext (Prod.ext e ?_)⟩
    change s.dress.app y * J.map (fromBase (baseAlg k)) g = s.dress.app z
    rw [fromBase_baseAlg,J.map_id]
    exact mul_inv_cancel_left ..
  family := by
    have hc := h.chart.red_closed h.closed
    refine ⟨_,?_,h.family,rfl,fun g => ⟨h.actor w g, fun _ _ => rfl⟩⟩
    exact Affine.isAffine hc.affine h.affine

theorem rich [ExtractionAPI k] (x : X.Pt) (p : ℕ) [Fact p.Prime] [CharP k p]
    (hex : h.action.gd.Extracts)
    (hv : ∀ w, VirtuallyP p (h.troupe w)) : G.Rich := by
  obtain ⟨y,_⟩ := h.cover.pt x
  obtain ⟨u,_⟩ := h.charted.exists_ratPt isOpen_univ.isLocallyClosed ⟨y,mem_univ _⟩
  exact ExtractionAPI.rich p h.base (h.coverOf u hex) (hv u)

end Valid
end FrameScene
end OAI.NumberTheory.Langlands.AG.GD

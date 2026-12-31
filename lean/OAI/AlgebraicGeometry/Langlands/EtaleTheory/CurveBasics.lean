module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.LineFacts

import OAI.NumberTheory.Langlands.AG.Lyn.Graph
import OAI.NumberTheory.Langlands.AG.CartierSection
import OAI.NumberTheory.Langlands.AG.Lyn.LynFibers
import OAI.NumberTheory.Langlands.AG.ImClosed
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Coordinates

/-! # Basic curve properties -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

/-- Last step for curves. -/
@[expose] def CurveOrder : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] {C : Space ℤ} {f : C ⟶ spec K}
    (_ : Curve f) (_ : ConnectedSpace C.Pt) {x : spec K ⟶ C},
    x ≫ f = 𝟙 _ → (imIdeal x).Stamped →
    ∀ {n a : ℕ} [NeZero n] {m : Pic C}, a • ofDivisor x = n • m → n ∣ a

variable {S T C D : Space ℤ} {f : C ⟶ S}

lemma Curve.basics_isScheme (h : Curve f) [IsScheme S] : IsScheme C :=
  h.smooth.representable.scheme

lemma Curve.basics_closed (h : Curve f) {x : S ⟶ C} (hx : x ≫ f = 𝟙 _) :
    ClosedImm x :=
  .of_comp (by rw [hx]; exact CompStable.id _) h.proper.separated

lemma Curve.basics_lyn [Grass.API] (S : Space ℤ) : Curve (Lyn.π S) :=
  ⟨Lyn.smooth S,Lyn.fibers S,Lyn.proper S,𝟙 _,rfl,FiniteMap.of_isIso _⟩

lemma Curve.basics_stamp [IsScheme S] [CartierAPI] (h : Curve f)
    {x : S ⟶ C} (hx : x ≫ f = 𝟙 S) : (imIdeal x).Stamped :=
  have := h.basics_isScheme
  (h.smooth.curve_cartier h.fibers hx (h.basics_closed hx)).stamped

theorem curveAPI_of_order [CartierAPI] [Grass.API] [LynFacts] (ord : CurveOrder) :
    CurveAPI where
  lyn := Curve.basics_lyn
  base {S T C D f g i u} h sq := by
    refine ⟨h.smooth.base sq,h.fibers.base sq,h.proper.base sq,?_⟩
    obtain ⟨k,rfl,hk⟩ := h.cover
    have r := Lyn.pullback u
    obtain ⟨j,e,p⟩ := r.exists_lift (i ≫ k) g ((Category.assoc ..).trans sq.w)
    exact ⟨j,p,hk.base (.of_bot (by rwa [p]) e.symm r)⟩
  component h ho hc := by
    refine ⟨ho.etale.smooth.comp h.smooth, h.fibers.etale h.smooth.locallyFiniteExpansion ho.etale,
      hc.finiteMap.proper.comp h.proper, ?_⟩
    obtain ⟨g,rfl,hg⟩ := h.cover
    exact ⟨_,Category.assoc ..,hc.finiteMap.comp hg⟩
  cartier h _ hx := h.smooth.curve_cartier h.fibers hx (h.basics_closed hx)
  off h _ hx _ i hd := by
    obtain ⟨s,-,e⟩ := h.basics_stamp hx
    rw [ofDivisor, (h.basics_stamp hx).pic_eq s e, map_neg, s.pull_cls_eq_zero, neg_zero]
    rw [e]
    rw [(imIdeal.defines (h.basics_closed hx)).pt_range] at hd
    exact fun _ ht hw => Set.disjoint_left.mp hd hw ht
  pull h _ hx hg _ hy _ _ sq := by
    rw [ofDivisor, ofDivisor, (h.basics_stamp hx).pull_pic, (h.basics_closed hx).pull_imIdeal sq]
    rw [(h.basics_closed hx).pull_imIdeal sq]
    exact hg.basics_stamp hy
  pole S _ i := by
    rw [← Lyn.graph_zero]
    exact Lyn.graph_pic _ _ ((Curve.basics_lyn _).basics_stamp rfl)
  lyn_field hx := by
    obtain ⟨i,s,rfl⟩ := Lyn.eq_graph_local hx
    exact Lyn.graph_pic _ _ ((Curve.basics_lyn _).basics_stamp hx)
  order h hc _ hx _ _ _ _ hm := ord h hc hx (h.basics_stamp hx) hm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

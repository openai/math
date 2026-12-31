module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RecipeFacts
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand

public import OAI.NumberTheory.Langlands.Twig
import OAI.NumberTheory.Langlands.AG.ClosedReduced

import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.Immersion

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [Field k] [ChartDimAPI k] {X Y Z : Space k} {d : ℤ}

omit [ChartDimAPI k] in
lemma monoPb {f : X ⟶ Z} {i : Y ⟶ Z} [Mono i] {p : X ⟶ Y} (e : p ≫ i = f) :
    IsPullback (𝟙 X) p f i :=
  .mk' (by simp [e]) (fun _ _ _ h _ => (cancel_mono _).mp h)
    (fun _ a b h => ⟨a, Category.comp_id _, by rw [← cancel_mono i, Category.assoc, e, h]⟩)

lemma ClosedImm.chart_red {i : Y ⟶ X} (hi : ClosedImm i) (hx : Charted X) (hy : Reduced Y) :
    Charted Y := by
  have hs := hi.pt.isClosed_range
  have hu := hx.red hs.isLocallyClosed
  have hc := hx.red_closed hs
  obtain ⟨f,e⟩ := hc.exists_lift hy i (by rw [range_red])
  obtain ⟨g,p⟩ := hi.exists_lift hu.reduced (X.red _).ι (by rw [range_red])
  have := hi.mono
  have := hc.mono
  refine .of_iso ⟨f,g,?_,?_⟩ hu
  · rw [← cancel_mono i, Category.assoc,p,e, Category.id_comp]
  · rw [← cancel_mono (X.red _).ι, Category.assoc,e,p, Category.id_comp]

omit [ChartDimAPI k] in
lemma GD.Bed.top {G : GD X} (h : G.Bed d) (hd : DimLE X d) (hne : Nonempty X.Pt) :
    ∃ x : X.Pt, HasDim x d := by
  by_contra! ha
  refine h.floor isClosed_univ (fun _ => Iff.rfl) univ_nonempty ?_
  exact .of_miss (by simpa) fun x _ => by simpa using ha x

lemma GD.Bed.alcove {G : GD Z} (h : G.Bed d)
    (hx : Charted X) (hd : DimLE X d) (hir : IrreducibleSpace X.Pt)
    {H : GD X} {f : X ⟶ Z} {F : H.Map G f} (hf : Cup.Cart F)
    {i : Y ⟶ Z} (hi : ClosedImm i) (hy : Reduced Y)
    (hr : range (ptMap i) = closure (range (ptMap f))) :
    Cup.Thin G d i ∧ IrreducibleSpace Y.Pt ∧ ∃ x : Y.Pt, HasDim x d := by
  have cy := hi.chart_red h.charted hy
  have dy := Cup.Slim.dimLE (hr ▸ Cup.Slim.closure_range_image hx h.charted f hd)
    cy h.charted hi.immersion
  have hs : G.Stable (range (ptMap i)) := hr ▸ hf.stable.close h.charted h.fresh.toAiry
  obtain ⟨p,hp⟩ := hi.exists_lift hx.reduced f (by rw [hr]; apply subset_closure)
  have : Nonempty Y.Pt := Nonempty.map (ptMap p) inferInstance
  refine ⟨⟨cy,dy,hi,hs⟩, ?_, (h.lift cy (Cup.cart_restrict cy h.fresh.toAiry hi hs)).top dy ‹_›⟩
  have he : closure (ptMap p '' univ) = univ := by
    apply image_injective.mpr hi.pt.injective
    rw [show ptMap i '' univ = _ from image_univ,hr]
    apply le_antisymm
    · rw [← hr]; exact image_subset_range _ _
    apply closure_minimal _ (hi.pt.isClosedMap _ isClosed_closure)
    rw [← image_univ, ← hp, ptMap_comp', image_comp]
    exact image_mono subset_closure
  rw [irreducibleSpace_def, Set.top_eq_univ, ← he]
  exact ((IrreducibleSpace.isIrreducible_univ _).image _ (continuous_ptMap p).continuousOn).closure

end OAI.NumberTheory.Langlands.AG
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Set

variable {R : Roster} {S : Shape R} {X : Space R.k} {H : GD X} {O : Layer S}
  {f : X ⟶ O.sp}


lemma Display.nonempty [ChartedAPI R.k]
    (ha : Charted (S.atlas O.level)) (hb : Charted O.sp) (hx : Charted X) :
    Nonempty (Display f) := by
  let a := (S.atlas _).red (closure (range (ptMap (f ≫ O.spBase))))
  let b := O.sp.red (closure (range (ptMap f)))
  have ca : ClosedImm a.ι := ha.red_closed isClosed_closure
  have cb : ClosedImm b.ι := hb.red_closed isClosed_closure
  have ra : Reduced a.space := (ha.red isClosed_closure.isLocallyClosed).reduced
  have rb : Reduced b.space := (hb.red isClosed_closure.isLocallyClosed).reduced
  obtain ⟨proj,hp⟩ := cb.exists_lift hx.reduced f (by unfold b; rw [range_red]; exact subset_closure)
  obtain ⟨tr,ht⟩ := ca.exists_lift rb (b.ι ≫ O.spBase) (by
    unfold a b
    rw [ptMap_comp', range_comp, range_red, range_red, ptMap_comp', range_comp]
    exact image_closure_subset_closure_image (continuous_ptMap _))
  exact ⟨⟨_,_,_,_,tr,proj,ca,cb,ra,rb,by unfold a; rw [range_red],
    by unfold b; rw [range_red],ht.symm,hp⟩⟩

structure Display.Perch (t : Display f) : Prop where
  thinA : Cup.Thin (S.gd O.level) (S.overhead O.level) t.raw
  thinB : Cup.Thin O.spAct.gd (S.overhead O.level) t.sp
  irredA : IrreducibleSpace t.A.Pt
  irredB : IrreducibleSpace t.B.Pt
  topA : ∃ x : t.A.Pt, HasDim x (S.overhead O.level)
  topB : ∃ x : t.B.Pt, HasDim x (S.overhead O.level)
  topX : ∃ x : X.Pt, HasDim x (S.overhead O.level)
  proper : PQPProper t.proj
  etale : MiniEtale t.toRaw

variable [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [Reading.Steam R.k] [RiseAPI R] [S.BedAPI] [NeZero O.level]

lemma Display.perch (t : Display f) (ho : O.Valid)
    (h : Cup.Stage O.spAct.gd H f) (hd : DimLE X (S.overhead O.level))
    (hir : IrreducibleSpace X.Pt) : t.Perch := by
  obtain ⟨F,hf⟩ := h.cart
  obtain ⟨a,ia,ta⟩ := (S.bed _).alcove h.charted hd hir
    (hf.trans O.equivariant_spBase.actor_cart) t.closedRaw t.redRaw t.rangeRaw
  obtain ⟨b,ib,tb⟩ := ho.bed.alcove h.charted hd hir hf t.closedSp t.redSp t.rangeSp
  have := t.closedSp.mono
  exact ⟨a,b,ia,ib,ta,tb,(ho.bed.lift h.charted hf).top hd inferInstance,
    h.proper.base (monoPb t.fac), Reading.twig ho b a t.sq.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

module

public import OAI.NumberTheory.Langlands.AG.GD.PD
public import OAI.NumberTheory.Langlands.AG.GD.Crystal
public import OAI.NumberTheory.Langlands.AG.GD.TileTransfer
import OAI.NumberTheory.Langlands.AG.Trivial

/-!
# Calculus of proper descent witnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Set _root_.CategoryTheory Space

set_option autoImplicit false

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {F : Map H G f}

namespace FinLit

lemma mono {S T : Set X.Pt} {v} (h : G.FinLit S v) (d : T ⊆ S) : G.FinLit T v := by
  induction h with
  | scaled c s r => exact scaled c (d.trans s) r
  | add _ _ i j => exact i.add j

lemma pull {S : Set X.Pt} {v} (h : G.FinLit S v) (F : Map H G f) :
    H.FinLit (ptMap f ⁻¹' S) (EPicR.pull F v) := by
  induction h with
  | scaled c s r =>
    rw [map_smul]
    exact scaled (c.pull F) (preimage_mono s) r
  | add _ _ i j => rw [map_add]; exact i.add j

/-- spread out nonvanishing. -/
lemma spread (c : F.Cart) (u : UniversallyClosed f) {x} {v}
    (h : H.FinLit (ptMap f ⁻¹' {x}) v) :
    ∃ U, G.Stable U ∧ IsOpen U ∧ x ∈ U ∧ H.FinLit (ptMap f ⁻¹' U) v := by
  induction h with
  | scaled d s t =>
    refine ⟨_, (c.image d.stable.compl).compl,
      (u.isClosedMap _ d.isOpen.isClosed_compl).isOpen_compl, ?_, scaled d ?_ t⟩
    · rintro ⟨y,b,e⟩; exact b (s e)
    · exact fun y a => by_contra fun b => a ⟨y,b,rfl⟩
  | add _ _ i j =>
    obtain ⟨U,a,b,d,g⟩ := i
    obtain ⟨V,a',b',d',g'⟩ := j
    exact ⟨_, a.inter a', b.inter b', ⟨d,d'⟩,
      (g.mono inter_subset_left).add (g'.mono inter_subset_right)⟩

end FinLit

namespace PD

open Langlands

lemma zero {x} (cy : Charted Y) (m : x ∈ range (ptMap f)) : H.PD f x 0 :=
  ⟨_,_,_, refl _, cart_refl _, (ClosedImm.of_isIso _).universallyClosed, cy, m,
    by rw [map_zero]; exact .zero⟩

lemma pb [ChartedAPI k] {X' Y' : Space k} {H' : GD Y'}
    {f' : Y' ⟶ X'} {g : Y' ⟶ Y} {u : X' ⟶ X} (D : Map H' H g) {x' : X'.Pt} {v}
    (cy : Charted Y) (cy' : Charted Y') (sq : IsPullback g f' f u)
    (h : H.PD f (ptMap u x') v) : H'.PD f' x' (EPicR.pull D v) := by
  obtain ⟨Z,I,i,A,c,w,z,⟨a,e⟩,l⟩ := h
  let P := (Crystal.action c).pull D
  let j := Crystal.Arm.head c D
  have s := (pb.isPullback i g).paste_vert sq
  obtain ⟨b,-,d⟩ := s.exists_pt a x' e
  refine ⟨_,_,_, P.map,P.cart,w.pb_snd _,z.pb cy' cy _ _,⟨b,d⟩,?_⟩
  rw [← EPicR.pull_comp, ← pull_eq (j.map.trans A) _ j.comm j.arr, EPicR.pull_comp]
  refine (l.pull j.map).mono fun t m => ?_
  change ptMap (i ≫ f) (ptMap (pb.fst i g) t) = _
  rw [← ptMap_comp, s.w, ptMap_comp]
  exact congrArg _ m

lemma trans {i : Z ⟶ Y} {I : GD Z} {A : Map I H i} (c : A.Cart) (u : UniversallyClosed i)
    {v x} (h : I.PD (i ≫ f) x (EPicR.pull A v)) : H.PD f x v := by
  obtain ⟨W,J,j,B,d,w,t,m,l⟩ := h
  rw [← EPicR.pull_comp] at l
  exact ⟨W,J,_,B.trans A,d.trans c,w.comp u,t,m,l⟩

variable [ChartDimAPI k] {x : X.Pt}

/-- Reduce around a minimal point of this fiber, making all fiber points principal. -/
private lemma principal (b : H.TileBase) (m : x ∈ range (ptMap f)) :
    ∃ y, ptMap f y = x ∧
    ∀ z, ptMap ((Y.red (H.hull {y})).ι ≫ f) z = x →
      (H.red (H.hull {y})).PrincipalPoint z := by
  obtain ⟨y,e,t⟩ := Crystal.minimal (H := H) b.obj m
  have l := H.isClosed_hull {y}
  have c := b.cart_red (H.stable_hull _) l.isLocallyClosed
  refine ⟨y,e,fun z d => c.principal_closed (b.obj.red_closed l) ?_⟩
  rw [ptMap_comp] at d
  rw [range_red]
  exact t _ ((range_red _).subset (mem_range_self z)) d

lemma of_lit {v} (b : H.TileBase) (c : F.Cart) (u : UniversallyClosed f)
    (m : x ∈ range (ptMap f))
    (l : ∀ y, ptMap f y = x → H.LitOn (H.hull {y}) (EPicR.pull F v) y) :
    G.PD (𝟙 X) x v := by
  obtain ⟨y,e,p⟩ := principal b m
  obtain ⟨U,d,t⟩ := l y e
  obtain ⟨z,g,-⟩ := b.hull_point y
  have n := H.isClosed_hull {y}
  have a := b.cart_red (H.stable_hull _) n.isLocallyClosed
  refine ⟨_,_,_, (H.redMap _).trans F, a.trans c, (b.obj.red_closed n).universallyClosed.comp u,
    b.obj.red n.isLocallyClosed, ⟨z, by rw [Category.comp_id, ptMap_comp, g, e]⟩, ?_⟩
  rw [EPicR.pull_comp]
  exact FinLit.atom d fun w h => (p w h).mem_of_isOpen d.stable d.isOpen ⟨z,t z g⟩

/-- Require simultaneous nonvanishing above the new base point.
Choose minimal orbit hull first; then pull back a PEff witness,
using openness + principality for the whole fiber. -/
lemma base (b : H.TileBase) (m : x ∈ range (ptMap f)) {v} (h : H.PEff v) : H.PD f x v := by
  obtain ⟨y,e,p⟩ := principal b m
  have n := H.isClosed_hull {y}
  have a := b.cart_red (H.stable_hull _) n.isLocallyClosed
  obtain ⟨z,g,-⟩ := b.hull_point y
  apply trans a (b.obj.red_closed n).universallyClosed
  obtain ⟨W,J,j,D,c,u,r,⟨w,q⟩,l⟩ := pb (H.redMap _) (x' := z)
    b.obj (b.obj.red n.isLocallyClosed) (.id_vert _) (h _)
  rw [Category.comp_id] at q l
  obtain ⟨U,s,o,k,L⟩ := l.spread c u
  refine ⟨W,J,j,D,c,u,r,⟨w, by rw [ptMap_comp,q,ptMap_comp,g,e]⟩, L.mono fun t d => ?_⟩
  rw [mem_preimage, ptMap_comp] at d
  exact (p _ d).mem_of_isOpen s o ⟨z,k⟩

lemma add {v w} (b : H.TileBase) (h : H.PD f x v) (g : H.PEff w) : H.PD f x (v+w) := by
  obtain ⟨Z,I,i,A,c,u,r,m,l⟩ := h
  apply trans c u
  have e : I.PEff (EPicR.pull A w) := fun _ => pb A b.obj r (.id_vert _) (g _)
  obtain ⟨W,J,j,D,d,t,s,n,L⟩ := base (b.pull A c r) m e
  refine ⟨W,J,j,D,d,t,s,n,?_⟩
  rw [map_add, map_add]
  refine ((l.pull D).mono ?_).add L
  intro a ha
  rw [mem_preimage, ptMap_comp] at ha
  exact ha

end PD

lemma PD.on_inj {i : X ⟶ Z} (a : Function.Injective (ptMap i)) {x v}
    (h : H.PD f x v) : H.PD (f ≫ i) (ptMap i x) v := by
  obtain ⟨W,J,j,D,c,u,r,⟨z,e⟩,l⟩ := h
  refine ⟨W,J,j,D,c,u,r,⟨z, by rw [← Category.assoc, ptMap_comp, e]⟩, l.mono fun _ t => ?_⟩
  rw [mem_preimage, ← Category.assoc, ptMap_comp] at t
  exact a t

/-- Restrict Y over a closed part of X. -/
lemma PD.restrict [ChartedAPI k] {X' : Space k} {G' : GD X'} {i : X' ⟶ X} {D : Map G' G i}
    (d : D.Cart) (e : ClosedImm i) (c : F.Cart) (u : UniversallyClosed f)
    (cx : Charted X) (cy : Charted Y) (cx' : Charted X') :
    ∃ (Y' : Space k) (H' : GD Y') (f' : Y' ⟶ X') (F' : Map H' G' f') (j : Y' ⟶ Y) (A : Map H' H j),
      Charted Y' ∧ F'.Cart ∧ UniversallyClosed f' ∧
      (∀ v, EPicR.pull A (EPicR.pull F v) = EPicR.pull F' (EPicR.pull D v)) ∧
      ∀ x v, H.PD f (ptMap i x) v ↔ H'.PD f' x (EPicR.pull A v) := by
  let a := Crystal.Arm.head c D
  let P := (Crystal.action c).pull D
  have r := cy.pb cx' cx f i
  refine ⟨_,_,_,P.map,_,a.map,r,P.cart,u.pb_snd i,fun v => ?_,
    fun _ _ => ⟨PD.pb _ cy r (pb.isPullback ..), fun h => ?_⟩⟩
  · rw [← EPicR.pull_comp, pull_eq _ (P.map.trans D) a.comm a.arr, EPicR.pull_comp]
  · have b := (a.map.trans F).cart_congr (P.map.trans D) a.comm a.arr
    apply PD.trans (Map.Cart.of_trans (b.mpr (P.cart.trans d)) c)
      (e.universallyClosed.pb_fst f)
    rw [a.comm]
    exact h.on_inj e.pt.injective

/-! ### Uniform absorption by a tile -/

open Filter

namespace FinLit

private lemma cut_zero {l : EPic G} (h : l.Cut univ) : l = 0 := by
  obtain ⟨L,rfl,s,g,t⟩ := h
  have := QC.Sec.isIso_hom_of_univ (L := L.val) s t
  refine L.cls_eq_zero_iff.mpr ⟨(EQC.mkIso (asIso s.hom) ?_).symm⟩
  intro A x y _ e v
  change (v : A) • s.eval y = L.sheaf.act e ((v : A) • s.eval x)
  rw [map_smul, g e]

variable [Clear k] {A v : EPicR G} {U : Set X.Pt}

/-- Reverse finite generation on a cut by adding enough copies of that cut. -/
lemma reverse (b : G.TileBase) (s : A.Shade U) (h : G.FinLit U v) :
    ∃ r : ℝ, G.FinLit U (r • A - v) := by
  induction h with
  | @scaled v V t σ i ht =>
    obtain ⟨n,hn,l,e,c⟩ := σ
    obtain ⟨L,g⟩ : ∃ L : ELine G, L.cls = -l := Quotient.exists_rep _
    have d := c.pull (G.onSetMap U)
    rw [preimage_eq_univ_iff.mpr ((range_ptMap_onSet U).subset.trans i)] at d
    have z : EPicR.Shade (EPicR.cls (L.pull (G.onSetMap U))) univ := by
      change EPicR.Shade (RealCoeff.of _) _
      rw [← EPic.pull_cls, g, map_neg, cut_zero d, neg_zero, map_zero]
      exact .zero
    obtain ⟨m,p⟩ := (Clear.shade b s L z).exists
    have q : EPicR.cls L = -(n • v) := by
      change RealCoeff.of L.cls = _
      rw [g, map_neg, e]
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [image_univ, range_ptMap_onSet, q, add_comm, ← sub_eq_add_neg,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at p
    have r := scaled p subset_rfl (div_nonneg ht pos.le)
    rw [smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ pos.ne'] at r
    exact ⟨_,r⟩
  | add _ _ i j =>
    obtain ⟨r,d⟩ := i
    obtain ⟨t,e⟩ := j
    exact ⟨r+t, by rw [add_smul, add_sub_add_comm]; exact d.add e⟩

lemma eventually (b : G.TileBase) (s : A.Shade U) (h : G.FinLit U v) :
    ∀ᶠ r : ℝ in atTop, G.FinLit U (r • A - v) := by
  obtain ⟨t,d⟩ := h.reverse b s
  filter_upwards [eventually_ge_atTop t] with r hr
  rw [← sub_add_cancel r t, add_smul, add_sub_assoc]
  exact (scaled s subset_rfl (sub_nonneg.mpr hr)).add d

end FinLit

namespace PD

variable [Clear k] [TileAPI k] {A : EPicR G} {v : EPicR H}

/-- At a principal point through a single proper witness.
Nonvanishing spreads out on the base; shrink to a patch there.
The previous lemma then reverses generation after sufficient twist,
already uniform over that patch. -/
lemma neighborhood (b : G.TileBase) (c : F.Cart) (u : UniversallyClosed f)
    (t : G.Tile A) {x} (p : G.PrincipalPoint x) (h : H.PD f x v) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᶠ r : ℝ in atTop, ∀ y ∈ U,
      H.PD f y (EPicR.pull F (r • A) - v) := by
  obtain ⟨Z,I,i,D,d,w,a,m,l⟩ := h
  have dc := d.trans c
  have wu := w.comp u
  have range := p wu.isClosedMap.isClosed_range dc.range m
  obtain ⟨S,s,o,z,g⟩ := l.spread dc wu
  obtain ⟨U,hx,q,e⟩ := t.inside b p s o z
  refine ⟨U,q.isOpen,hx,?_⟩
  filter_upwards [(g.mono (preimage_mono e)).eventually (b.pull _ dc a)
    (q.shade.pull (D.trans F))] with r ht y hy
  refine ⟨Z,I,i,D,d,w,a,range.symm.subset (mem_univ y),?_⟩
  rw [map_sub, ← EPicR.pull_comp, map_smul]
  exact ht.mono (preimage_mono (singleton_subset_iff.mpr hy))

variable [ChartDimAPI k]

private lemma germ (b : G.TileBase) (cy : Charted Y) (c : F.Cart) (u : UniversallyClosed f)
    (t : G.Tile A) {x} (h : H.PD f x v) :
    ∃ T, IsClosed T ∧ x ∉ T ∧ ∀ᶠ r : ℝ in atTop, ∀ y ∈ closure {x} \ T,
      H.PD f y (EPicR.pull F (r • A) - v) := by
  -- Reduce to principal by restricting the proper witness over the hull.
  obtain ⟨z,e,p⟩ := b.hull_point x
  have l := G.isClosed_hull {x}
  have s := G.stable_hull {x}
  have i := b.obj.red_closed l
  have b' := b.red s l.isLocallyClosed
  obtain ⟨Y',H',f',F',j,D,-,c',u',g,q⟩ := restrict (b.cart_red s l.isLocallyClosed) i
    c u b.obj cy b'.obj
  obtain ⟨U,o,hz,w⟩ := neighborhood b' c' u' (t.red b s l) p
    ((q z v).mp (by rwa [e]))
  refine ⟨_,i.universallyClosed.isClosedMap _ o.isClosed_compl,?_,?_⟩
  · rintro ⟨a,ha,d⟩
    exact ha ((i.pt.injective (e.trans d.symm)) ▸ hz)
  filter_upwards [w] with r ht y hy
  obtain ⟨a,rfl⟩ := (range_red _).symm.subset (closure_minimal G.subset_hull l hy.1)
  rw [q, map_sub, g, map_smul]
  exact ht a (by_contra fun d => hy.2 ⟨a,d,rfl⟩)

lemma uniform (b : G.TileBase) (cy : Charted Y) (c : F.Cart) (u : UniversallyClosed f)
    (t : G.Tile A) (h : H.PEff v) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ range (ptMap f), H.PD f x (EPicR.pull F (r • A) - v) := by
  have := b.obj.noetherian
  have := b.obj.quasiSober
  refine ((eventually_gt_atTop 0).and (uniform_noetherian _ ?_)).exists
  intro x
  by_cases m : x ∈ range (ptMap f)
  · obtain ⟨T,l,d,w⟩ := germ b cy c u t (base (b.pull F c cy) m h)
    exact ⟨T,l,d,w.mono fun _ ht y hy _ => ht y hy⟩
  exact ⟨_,u.isClosedMap.isClosed_range,m,.of_forall fun _ _ hy e => (hy.2 e).elim⟩

end PD
end OAI.NumberTheory.Langlands.AG.GD

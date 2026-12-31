module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-! # Constructing maps to action groupoids -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Action
open Space CategoryTheory

variable {k : Type} [CommRing k] {X Y U W : Space k} {G : GD X} {H : GD U}
  {f : Y ⟶ X} (P : G.Action f)
  {u : U ⟶ X} (m : Map H G u)

lemma exists_over (g : U ⟶ Y) (e : g ≫ f = u)
    (hb : ∀ {A} (b : H.arr A) h,
      P.act (m.arr.app b) (g.app (H.src.app b)) h = g.app (H.tgt.app b)) :
    ∃ n : Map H P.gd g, n.arr ≫ P.map.arr = m.arr := by
  exact ⟨{
    arr := pb.lift m.arr (H.src ≫ g) (by
      rw [Category.assoc,e]
      exact Space.hom_ext fun _ b => m.src b)
    src _ := rfl
    tgt _ := hb _ _
    comp b c h := Subtype.ext (Prod.ext (m.comp b c h)
      (congrArg g.app (H.src_comp b c h)))
    }, rfl⟩

lemma desc [Zariski Y] [ZariskiSep X]
    {p : W ⟶ U} (sur : ZarSurj p) {g : W ⟶ Y}
    (r : Map (H.restrict p) P.gd g)
    (e : g ≫ f = p ≫ u)
    (a : r.arr ≫ P.map.arr = (H.restrictMap p).arr ≫ m.arr) :
    ∃ (l : U ⟶ Y) (n : Map H P.gd l),
      p ≫ l = g ∧ l ≫ f = u ∧
      (H.restrictMap p).arr ≫ n.arr = r.arr ∧ n.arr ≫ P.map.arr = m.arr := by
  have key {A} (b : (H.restrict p).arr A) :
      ∃ h, P.act (m.arr.app b.val) (g.app b.left) h = g.app b.right := by
    have h1 : (r.arr.app b).val.1 = m.arr.app b.val := congrArg (fun f => f.app b) a
    have h2 : (r.arr.app b).val.2 = g.app b.left := r.src b
    rw [←h1, ←h2]
    exact ⟨_, r.tgt b⟩
  have well {A} (x y : W A) (h : p.app x = p.app y) : g.app x = g.app y := by
    have k : ∃ h, P.act (m.arr.app (H.id.app (p.app x))) (g.app x) h = g.app y :=
      key ⟨x,y,_,⟨H.src_id _,(H.tgt_id _).trans h⟩⟩
    simp at k
    exact k.2
  obtain ⟨l,hl⟩ := sur.exists_desc g well
  have el : l ≫ f = u := sur.hom_ext (by rw [←Category.assoc,hl,e])
  have act {A} (b : H.arr A) h :
      P.act (m.arr.app b) (l.app (H.src.app b)) h = l.app (H.tgt.app b) := by
    refine LocEq.eq (((sur (H.src.app b)).and (sur (H.tgt.app b))).mono ?_)
    rintro B φ ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨_,w⟩ := key ⟨x,y,H.arr.map φ b,
      ⟨(H.src.naturality ..).trans hx.symm, (H.tgt.naturality ..).trans hy.symm⟩⟩
    have hx' : Y.map φ (l.app (H.src.app b)) = g.app x := by
      rw [← l.naturality,←hx,←hl]; rfl
    have hy' : Y.map φ (l.app (H.tgt.app b)) = g.app y := by
      rw [← l.naturality,←hy,←hl]; rfl
    rw [← P.act_map,hy']
    exact (P.act_congr (m.arr.naturality ..).symm hx').trans w
  obtain ⟨n,hn⟩ := P.exists_over m l el act
  refine ⟨l,n,hl,el,?_,hn⟩
  ext A b : 1
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have eq : (H.restrictMap p).arr ≫ n.arr ≫ P.map.arr = r.arr ≫ P.map.arr := by rw [hn,a]
    exact congrArg (fun f => f.app b) eq
  · exact (n.src b.val).trans ((congrArg l.app b.edge.src).trans
      ((congrArg (fun f => f.app b.left) hl).trans (r.src b).symm))

lemma Equivariant.desc {Y' : Space k} {f' : Y' ⟶ X} {P : G.Action f} {Q : G.Action f'}
    [Zariski Y] [ZariskiSep X] [ZariskiSep Y']
    {j : Y ⟶ Y'} (hj : P.Equivariant Q (refl _) j)
    {b : U ⟶ Y'} (t : Map H Q.gd b)
    {p : W ⟶ U} (sur : ZarSurj p) {g : W ⟶ Y}
    (r : Map (H.restrict p) P.gd g)
    (e : g ≫ j = p ≫ b)
    (a : r.arr ≫ hj.map.arr = (H.restrictMap p).arr ≫ t.arr) :
    ∃ (l : U ⟶ Y) (n : Map H P.gd l),
      p ≫ l = g ∧ l ≫ j = b ∧
      (H.restrictMap p).arr ≫ n.arr = r.arr ∧ n.arr ≫ hj.map.arr = t.arr := by
  have eq : j ≫ f' = f := Space.hom_ext fun _ y => hj.over y
  obtain ⟨l,n,h,_,v,w⟩ := P.desc (t.trans Q.map) sur r
    (by rw [←eq, ←Category.assoc, e]; rfl)
    (congrArg (· ≫ Q.map.arr) a)
  have obj : l ≫ j = b := sur.hom_ext (by rw [←Category.assoc, h, e])
  refine ⟨l,n,h,obj,v,?_⟩
  ext A z : 1
  exact Subtype.ext (Prod.ext (congrArg (fun f => f.app z) w)
    (((n.trans hj.map).src z).trans (by rw [obj]; exact (t.src z).symm)))

end OAI.NumberTheory.Langlands.AG.GD.Action

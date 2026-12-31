module

public import OAI.NumberTheory.Langlands.AG.GD.Cart

/-!
# Writing a cartesian functor of internal groupoids as an action
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : X ⟶ Y} {F : Map G H f}

lemma Map.Cart.normalize (h : F.Cart) :
    ∃ (P : H.Action f) (a : Map P.gd G (𝟙 X)), a.arr ≫ F.arr = P.map.arr := by
  let v := h.sq.lift _ _ (pb.condition H.src f)
  have vf {A} (a : pb H.src f A) : F.arr.app (v.app a) = a.val.1 :=
    congrArg (·.app a) (h.sq.lift_fst _ _ (pb.condition H.src f))
  have vs {A} (a : pb H.src f A) : G.src.app (v.app a) = a.val.2 :=
    congrArg (·.app a) (h.sq.lift_snd _ _ (pb.condition H.src f))
  let P : H.Action f := {
    act a x hx := G.tgt.app (v.app ⟨(a,x),hx⟩)
    app_act a x hx := by erw [← F.tgt,vf]
    act_map φ a x hx := (v ≫ G.tgt).naturality φ ⟨(a,x),hx⟩
    act_id y x hx := by
      rw [show v.app ⟨(H.id.app y,x),hx⟩ = G.id.app x from h.sq.app_ext
        (by erw [vf,F.map_id,← hx,H.src_id]) (by erw [vs,G.src_id]), G.tgt_id]
    act_comp a b x ab ax := by
      let e := v.app ⟨(a,x),ax⟩
      let d : pb H.src f _ := ⟨(b,G.tgt.app e),by
        change H.src.app b = _
        rw [← ab, ← F.tgt]; unfold e; erw [vf]⟩
      refine Eq.trans ?_ (G.tgt_comp e (v.app d) (vs d).symm)
      congr 1
      apply h.sq.app_ext
      · erw [vf,F.comp]
        exact H.comp_congr (vf ⟨(a,x),ax⟩).symm (vf d).symm
      · unfold e; erw [vs,G.src_comp,vs]
  }
  refine ⟨P, ⟨v, vs, fun _ => rfl, ?_⟩, h.sq.lift_fst ..⟩
  intro _ a b e
  apply h.sq.app_ext
  · erw [vf,F.comp]
    exact H.comp_congr (vf _).symm (vf _).symm
  · erw [vs,G.src_comp,vs]; rfl

variable {Z : Space k} {I : GD Z}

def Action.liftMap (P : H.Action f) {u : Z ⟶ Y} (a : Map I H u) (g : Z ⟶ X)
    (e : g ≫ f = u)
    (h : ∀ ⦃A⦄ (b : I.arr A),
      P.act (a.arr.app b) (g.app (I.src.app b))
        ((a.src b).trans (congrArg (·.app (I.src.app b)) e.symm)) = g.app (I.tgt.app b)) :
    Map I P.gd g where
  arr := pb.lift a.arr (I.src ≫ g) (by rw [Category.assoc,e,a.square_src])
  src _ := rfl
  tgt b := h b
  comp b c bc := Subtype.ext (Prod.ext (a.comp b c bc) (congrArg g.app (I.src_comp ..)))

end OAI.NumberTheory.Langlands.AG.GD

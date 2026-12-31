module

public import OAI.NumberTheory.Langlands.AG.Cup.Stage
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# Strict pullback of groupoids, for a cup wedge
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace Cup

open Langlands

open GD

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
variable {f : X ⟶ Z} {g : Y ⟶ Z} (F : Map G I f) (L : Map H I g)

lemma map_inv_joint {A} (a : G.arr A) :
    F.arr.app (G.inv.app a) = I.inv.app (F.arr.app a) :=
  I.cancel_right (c := F.arr.app a) (h := by simp) (i := by simp) (by
    rw [I.inv_comp, ← F.comp _ _ (by simp), G.inv_comp, F.map_id, F.tgt])

def joint : GD (pb f g) where
  arr := pb F.arr L.arr
  src := pb.lift (pb.fst .. ≫ G.src) (pb.snd .. ≫ H.src)
    (hom_ext fun _ a => (F.src _).symm.trans
      ((congrArg I.src.app a.2).trans (L.src _)))
  tgt := pb.lift (pb.fst .. ≫ G.tgt) (pb.snd .. ≫ H.tgt)
    (hom_ext fun _ a => (F.tgt _).symm.trans
      ((congrArg I.tgt.app a.2).trans (L.tgt _)))
  id := pb.lift (pb.fst .. ≫ G.id) (pb.snd .. ≫ H.id)
    (hom_ext fun _ x => (F.map_id _).trans
      ((congrArg I.id.app x.2).trans (L.map_id _).symm))
  inv := pb.lift (pb.fst .. ≫ G.inv) (pb.snd .. ≫ H.inv)
    (hom_ext fun _ a => (map_inv_joint F _).trans
      ((congrArg I.inv.app a.2).trans (map_inv_joint L _).symm))
  comp a b h :=
    have h₁ := congrArg (fun x => x.val.1) h
    have h₂ := congrArg (fun x => x.val.2) h
    ⟨(G.comp _ _ h₁,H.comp _ _ h₂),
      (F.comp _ _ h₁).trans ((I.comp_congr a.2 b.2).trans (L.comp _ _ h₂).symm)⟩
  map_comp _ _ _ _ := Subtype.ext (Prod.ext (G.map_comp ..) (H.map_comp ..))
  src_id _ := Subtype.ext (Prod.ext (G.src_id ..) (H.src_id ..))
  tgt_id _ := Subtype.ext (Prod.ext (G.tgt_id ..) (H.tgt_id ..))
  src_inv _ := Subtype.ext (Prod.ext (G.src_inv ..) (H.src_inv ..))
  tgt_inv _ := Subtype.ext (Prod.ext (G.tgt_inv ..) (H.tgt_inv ..))
  src_comp _ _ _ := Subtype.ext (Prod.ext (G.src_comp ..) (H.src_comp ..))
  tgt_comp _ _ _ := Subtype.ext (Prod.ext (G.tgt_comp ..) (H.tgt_comp ..))
  id_comp _ _ _ := Subtype.ext (Prod.ext (G.id_comp ..) (H.id_comp ..))
  comp_id _ _ _ := Subtype.ext (Prod.ext (G.comp_id ..) (H.comp_id ..))
  comp_inv _ _ := Subtype.ext (Prod.ext (G.comp_inv ..) (H.comp_inv ..))
  inv_comp _ _ := Subtype.ext (Prod.ext (G.inv_comp ..) (H.inv_comp ..))
  assoc _ _ _ _ _ := Subtype.ext (Prod.ext (G.assoc ..) (H.assoc ..))

def joint_fst : Map (joint F L) G (pb.fst ..) where
  arr := pb.fst ..
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

def joint_snd : Map (joint F L) H (pb.snd ..) where
  arr := pb.snd ..
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

lemma joint_cart (h : Cart L) : Cart (joint_fst F L) := by
  unfold Cart
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b e s
    change a.val.1 = b.val.1 at e
    apply Subtype.ext
    refine Prod.ext e (h.pb.app_ext ?_ ?_)
    · rw [← a.property, ← b.property,e]
    · have := congrArg (fun x => x.val.2) s
      exact this
  · intro A a x e
    change G.src.app a = x.val.1 at e
    obtain ⟨b,e',s⟩ := h.pb.exists_app (F.arr.app a) x.val.2 (by
      rw [F.src,e]; exact x.property)
    exact ⟨⟨(a,b),e'.symm⟩, rfl, Subtype.ext (Prod.ext e s)⟩

variable {W : Space k} {J : GD W} {a : W ⟶ X} {b : W ⟶ Y}

def joint_lift (A : Map J G a) (B : Map J H b) (e : a ≫ f = b ≫ g)
    (e' : A.arr ≫ F.arr = B.arr ≫ L.arr) :
    Map J (joint F L) (pb.lift a b e) where
  arr := pb.lift _ _ e'
  src _ := Subtype.ext (Prod.ext (A.src _) (B.src _))
  tgt _ := Subtype.ext (Prod.ext (A.tgt _) (B.tgt _))
  comp _ _ _ := Subtype.ext (Prod.ext (A.comp ..) (B.comp ..))

end Cup
end OAI.NumberTheory.Langlands.AG

module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.Space.Sheafify
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Descending spaces with an action of a pair groupoid

A relatively Zariski space with a Čech action comes from the base. Used in
descending classifiers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z W : Space k}

private lemma base_zarEquiv {f : X ⟶ Y} {g : Z ⟶ Y} {u : W ⟶ X} {v : W ⟶ Z}
    (h : ZarEquiv f) (s : IsPullback u v f g) : ZarEquiv v where
  inj {A} x y e :=
    (h.inj (x := u.app x) (y := u.app y) (by rw [s.w_app x,s.w_app y,e])).mono fun φ r =>
      s.app_ext (by simpa using r) (by simp [e])
  surj _ z := (h.surj (g.app z)).mono (by
    rintro _ φ ⟨x,e⟩
    obtain ⟨w,_,hw⟩ := s.exists_app _ _ (e.trans (g.naturality _ _).symm)
    exact ⟨w,hw⟩)

private lemma iso_rel {f : X ⟶ Y} (h : ZarEquiv f) (hf : RelZariski f) : IsIso f :=
  letI := FpqcLocal.targetLocal (k := k) IsIso
    (fun _ _ _ _ => (OpenImm.of_isIso _).representable)
  TargetLocal.mk_local hf fun _ y => ZLocal.of_forall fun φ =>
    letI : Zariski _ := hf (pb.isPullback f (ofPoint (Y.map φ y)))
    (base_zarEquiv h (pb.isPullback _ _)).isIso

private lemma descend_pb [Zariski W] {a : X ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ W} {q : Y ⟶ W}
    (s : IsPullback a f g q) (hf : RelZariski f) :
    ∃ (V : Space k) (i : Z ⟶ V) (b : V ⟶ W), RelZariski b ∧ IsPullback (a ≫ i) f b q := by
  have h := Z.zarEquiv_toSheafify
  obtain ⟨b,rfl⟩ := h.exists_desc g
  let j := pb.lift (a ≫ Z.toSheafify) f (g := q) (f := b) (by rw [Category.assoc,s.w])
  have r : IsPullback a j Z.toSheafify (pb.fst b q) :=
    .of_bot (by exact s) rfl (pb.isPullback ..)
  have hj : IsIso j := iso_rel (base_zarEquiv h r)
    (RelZariski.of_comp (by exact hf) ((relZariski b).base (pb.isPullback _ q)))
  have t : IsPullback j f (pb.snd b q) (𝟙 _) := .of_horiz_isIso ⟨rfl⟩
  exact ⟨_,Z.toSheafify,b,relZariski b,t.paste_horiz (pb.isPullback ..)⟩

namespace GD

variable {A : CommAlgCat.{0} k}

private def orb (G : GD X) (A : CommAlgCat.{0} k) : Setoid (X A) where
  r x y := ∃ a, G.src.app a = x ∧ G.tgt.app a = y
  iseqv := {
    refl x := ⟨G.id.app x, by simp⟩
    symm := by rintro _ _ ⟨a,rfl,rfl⟩; exact ⟨G.inv.app a, by simp⟩
    trans := by
      rintro _ _ _ ⟨a,rfl,rfl⟩ ⟨b,e,rfl⟩
      exact ⟨G.comp a b e.symm, by simp⟩
  }

private def coin (G : GD X) : Space k where
  obj A := Quotient (orb G A)
  map φ := Quotient.map (X.map φ) (by rintro _ _ ⟨a,rfl,rfl⟩; exact ⟨G.arr.map φ a,by simp⟩)
  map_id := Quotient.ind fun x => congrArg (Quotient.mk _) (X.map_id x)
  map_comp φ ψ := Quotient.ind fun x => congrArg (Quotient.mk _) (X.map_comp φ ψ x)

private def coinProj (G : GD X) : X ⟶ coin G where
  app := Quotient.mk _
  naturality _ _ := rfl

variable {q : Y ⟶ W} {f : X ⟶ Y} (P : (pair q).Action f)

private def pairOut : coin P.gd ⟶ W where
  app := Quotient.lift (f ≫ q).app (by
    rintro _ _ ⟨⟨⟨a,x⟩,e⟩,rfl,rfl⟩
    change q.app (f.app x) = q.app (f.app (P.act a x e))
    rw [P.app_act,← e]; exact a.2)
  naturality φ := Quotient.ind fun x => (f ≫ q).naturality φ x

private lemma coin_pb :
    IsPullback (coinProj P.gd) f (pairOut P) q := by
  refine isPullback_of_app rfl ?_ ?_
  · intro _ x y e h
    obtain ⟨⟨⟨a,x⟩,s⟩,rfl,rfl⟩ := Quotient.exact e
    change f.app x = f.app (P.act a x s) at h
    rw [P.app_act] at h
    have : a = (pair q).id.app (f.app x) := Subtype.ext <| Prod.ext s h.symm
    subst a
    exact (P.act_id ..).symm
  · intro A z y h
    obtain ⟨x,rfl⟩ := Quotient.exists_rep z
    let a : (pair q).arr A := ⟨⟨f.app x,y⟩,h⟩
    exact ⟨P.act a x rfl, Eq.symm (Quotient.sound ⟨⟨⟨a,x⟩,rfl⟩,rfl,rfl⟩), P.app_act ..⟩

/-- A relatively Zariski space with descent datum over a Zariski base
is pulled back from a relatively Zariski space there. -/
lemma Action.descend_pair [Zariski W] (hf : RelZariski f) :
    ∃ (V : Space k) (i : X ⟶ V) (b : V ⟶ W), RelZariski b ∧ IsPullback i f b q ∧
      P.gd.src ≫ i = P.gd.tgt ≫ i := by
  obtain ⟨V,j,b,r,s⟩ := descend_pb (coin_pb P) hf
  refine ⟨V,_,b,r,s,?_⟩
  exact hom_ext fun _ a => congrArg j.app (Quotient.sound ⟨a,rfl,rfl⟩)

end GD
end OAI.NumberTheory.Langlands.AG

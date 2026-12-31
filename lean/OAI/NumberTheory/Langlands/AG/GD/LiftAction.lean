module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.Equiv
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.PerfectLocal.Equal

/-!
# Lifting an action to perfect tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {G : GD X} {H : GD Y} {I : GD Z} {f : X ⟶ Y} {F : G.Map H f}

namespace Map.Cart
variable (c : F.Cart)
  {A B : CommAlgCat.{0} k}

/-- Lift of `a` starting at `x`. -/
def ascend (a : H.arr A) (x : X A) (h : H.src.app a = f.app x) : G.arr A :=
  (c.sq.exists_app a x h).choose

lemma arr_ascend (a : H.arr A) (x : X A) (h) : F.arr.app (c.ascend a x h) = a :=
  (c.sq.exists_app a x h).choose_spec.1

lemma src_ascend (a : H.arr A) (x : X A) (h) : G.src.app (c.ascend a x h) = x :=
  (c.sq.exists_app a x h).choose_spec.2

lemma tgt_ascend (a : H.arr A) (x : X A) (h) :
    f.app (G.tgt.app (c.ascend a x h)) = H.tgt.app a := by
  rw [← F.tgt, arr_ascend]

lemma ascend_map (φ : A ⟶ B) (a : H.arr A) (x : X A) (hm)
    (h : H.src.app a = f.app x) :
    c.ascend (H.arr.map φ a) (X.map φ x) hm = G.arr.map φ (c.ascend a x h) := by
  apply c.sq.app_ext
  · rw [arr_ascend, F.arr.naturality, arr_ascend]
  · rw [src_ascend, G.src.naturality, src_ascend]


/-- Action encoded by a cartesian map. -/
def toAction : H.Action f where
  act a x h := G.tgt.app (c.ascend a x h)
  app_act := c.tgt_ascend
  act_map φ a x h := by rw [c.ascend_map _ _ _ _ h, G.tgt.naturality]
  act_id y x h := by
    have e : c.ascend _ _ h = G.id.app x := c.sq.app_ext
      (by rw [arr_ascend, F.map_id, ← h, H.src_id])
      (by rw [src_ascend, G.src_id])
    rw [e, G.tgt_id]
  act_comp a b x h hx := by
    let a' := c.ascend a x hx
    let b' := c.ascend b (G.tgt.app a') (c.tgt_ascend .. |>.trans h |>.symm)
    rw [← G.tgt_comp a' b' (c.src_ascend ..).symm]
    congr 1
    apply c.sq.app_ext
    · rw [arr_ascend, F.comp]
      exact H.comp_congr (c.arr_ascend ..).symm (c.arr_ascend ..).symm
    · rw [src_ascend, G.src_comp]
      exact (c.src_ascend ..).symm

/-- Factor as soon as the action between endpoints agrees. -/
lemma factor_act {u : Z ⟶ Y} (U : I.Map H u)
    (v : Z ⟶ X) (e : v ≫ f = u)
    (h : ∀ {C} (a : I.arr C) h,
      c.toAction.act (U.arr.app a) (v.app (I.src.app a)) h = v.app (I.tgt.app a)) :
    ∃ V : I.Map G v, V.arr ≫ F.arr = U.arr := by
  subst u
  let w : I.arr ⟶ G.arr :=
    { app := fun a => c.ascend (U.arr.app a) (v.app (I.src.app a)) (U.src a)
      naturality := fun φ a => by
        rw [← c.ascend_map φ _ _ (by simp)]
        apply c.sq.app_ext <;> simp [arr_ascend, src_ascend] }
  have wa {C} (a : I.arr C) : F.arr.app (w.app a) = U.arr.app a := c.arr_ascend _ _ (U.src a)
  have ws {C} (a : I.arr C) : G.src.app (w.app a) = _ := c.src_ascend _ _ (U.src a)
  exact ⟨⟨w, ws, fun a => h a (U.src a), fun a b _ => c.sq.app_ext (by
    rw [wa, U.comp, F.comp]
    exact H.comp_congr (wa _).symm (wa _).symm) (by rw [ws, I.src_comp, G.src_comp, ws])⟩,
    by ext C a; exact wa a⟩

end Map.Cart

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma Map.Cart.factor_perfect [PerfectLocal p I.arr] [ZariskiSep X]
    (c : F.Cart) (pf : PerfectEquiv p f)
    {u : Z ⟶ Y} (U : I.Map H u) (v : Z ⟶ X) (e : v ≫ f = u) :
    ∃ V : I.Map G v, V.arr ≫ F.arr = U.arr := by
  subst u
  apply c.factor_act U v rfl
  let w := pb.lift U.arr (I.src ≫ v) (show _ ≫ H.src = _ ≫ f from U.square_src)
  have e : w ≫ c.toAction.action = I.tgt ≫ v := pf.hom_injective _ (by
    ext A a
    exact (c.toAction.app_act ..).trans (U.tgt a))
  exact fun _ a _ => congrArg (·.app a) e

lemma Map.Cart.perfectLocal [PerfectLocal p Y] [PerfectLocal p H.arr] [PerfectLocal p X]
    (c : F.Cart) : PerfectLocal p G.arr :=
  c.sq.perfectLocal _


set_option backward.isDefEq.respectTransparency.types false in
/-- Lift an action across a perfect equivalence. -/
lemma Action.exists_lift_perfect [PerfectLocal p Y] [PerfectLocal p H.arr]
    [PerfectLocal p Z] [ZariskiSep X] [Zariski Z]
    (P : H.Action f) {g : Z ⟶ Y} {v : Z ⟶ X}
    (pv : PerfectEquiv p v) (e : v ≫ f = g) :
    ∃ Q : H.Action g, Q.Equivariant P (refl H) v := by
  subst g
  let g := v ≫ f
  let T := pb H.src g
  let u : T ⟶ pb H.src f :=
    pb.lift (pb.fst ..) (pb.snd .. ≫ v) (pb.condition _ g)
  obtain ⟨q, hq⟩ := (pv.hom T).surjective (u ≫ P.action)
  have eq {A} (a : H.arr A) (z : Z A) (h : H.src.app a = g.app z) :
      v.app (q.app ⟨(a, z), h⟩) = P.act a (v.app z) h :=
    congrArg (·.app ⟨(a,z), h⟩) hq
  have qb {A} (a : H.arr A) (z : Z A) (h) :
      f.app (v.app (q.app ⟨(a,z), h⟩)) = H.tgt.app a := by rw [eq, P.app_act]
  refine ⟨⟨fun a z h => q.app ⟨(a,z), h⟩, qb,
    fun φ a z h => q.naturality φ ⟨(a,z), h⟩, ?_, ?_⟩,
    ⟨fun _ => rfl, eq⟩⟩
  · intro A y z h
    have hy : y = g.app z := (H.src_id y).symm.trans h
    subst y
    exact PerfectLocal.check p z
      (fun z => q.app ⟨(H.id.app (g.app z), z), H.src_id _⟩) (fun z => z)
      (by intros; rw [← q.naturality]; congr 1; simp [T]) (by intros; rfl)
      (by intro C _ z'; apply (pv C).injective; rw [eq, P.act_id])
  · intro A a b z h hz
    let t : pb (pb.fst H.src g ≫ H.tgt) H.src |>.obj A :=
      ⟨(⟨(a,z), hz⟩, b), h⟩
    refine PerfectLocal.check p t
      (fun t => q.app ⟨(H.comp t.val.1.val.1 t.val.2 t.2, t.val.1.val.2),
        (H.src_comp ..).trans t.val.1.2⟩)
      (fun t => q.app ⟨(t.val.2, q.app t.val.1),
        ((qb ..).trans t.2).symm⟩)
      ?_ ?_ ?_
    · intros; rw [← q.naturality]; congr 1; simp [T, H.map_comp]
    · intro _ _ φ t; rw [← q.naturality]; congr 1; exact Subtype.ext (Prod.ext rfl (q.naturality _ _).symm)
    · rintro C _ ⟨⟨⟨⟨a,z⟩, hz⟩, b⟩, h⟩
      apply (pv C).injective
      rw [eq, eq]
      exact (P.act_comp _ _ _ h hz).trans (P.act_congr rfl (eq a z hz).symm)

lemma Map.Cart.exists_lift_perfect [PerfectLocal p Y] [PerfectLocal p H.arr]
    [PerfectLocal p Z] [ZariskiSep X] [Zariski Z]
    (c : F.Cart) {g : Z ⟶ Y} {v : Z ⟶ X}
    (pv : PerfectEquiv p v) (e : v ≫ f = g) :
    ∃ (J : GD Z) (U : J.Map H g) (V : J.Map G v),
      U.Cart ∧ V.Cart ∧ V.arr ≫ F.arr = U.arr := by
  obtain ⟨Q, h⟩ := c.toAction.exists_lift_perfect pv e
  obtain ⟨V, hv⟩ := c.factor_act Q.map v e
    (fun a _ => (h.act a.val.1 a.val.2 a.2).symm)
  exact ⟨Q.gd, Q.map, V, Q.cart, Cart.of_trans
    (((V.trans F).cart_congr Q.map e hv).mpr Q.cart) c, hv⟩

end OAI.NumberTheory.Langlands.AG.GD

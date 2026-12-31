module

public import OAI.NumberTheory.Langlands.AG.GD.Action
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# Actions on a product

Convenient form for the raw plate `Raw ×ₛ F` and its special-fiber comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD.Action

open CategoryTheory Space
variable {k : Type} [CommRing k] {X X' V : Space k}
  {G : GD X} {G' : GD X'} {f : X' ⟶ X}
  (P : G.Action (prod.fst (Y := V))) (F : G'.Map G f)
  {A B : CommAlgCat.{0} k}

/-- Fiber map of an arrow. -/
def turn (a : G.arr A) (v : V A) : V A :=
  (P.act a (G.src.app a, v) rfl).2

lemma act_prod (a : G.arr A) (xv) (h) :
    P.act a xv h = (G.tgt.app a, P.turn a xv.2) := by
  rcases xv with ⟨x, v⟩
  change _ = x at h
  subst x
  exact Prod.ext (P.app_act ..) rfl

lemma turn_map (φ : A ⟶ B) (a : G.arr A) (v : V A) :
    P.turn (G.arr.map φ a) (V.map φ v) = V.map φ (P.turn a v) := by
  have e := P.act_map φ a (G.src.app a, v) rfl
  erw [P.act_prod, P.act_prod] at e
  exact congrArg Prod.snd e

lemma turn_id (x : X A) (v : V A) : P.turn (G.id.app x) v = v :=
  congrArg Prod.snd (P.act_id x (G.src.app (G.id.app x), v) rfl)

lemma turn_comp (a b : G.arr A) (h) (v : V A) :
    P.turn (G.comp a b h) v = P.turn b (P.turn a v) := by
  have e := P.act_comp a b (G.src.app a, v) h rfl
  erw [P.act_prod, P.act_prod, P.act_prod] at e
  have z := congrArg Prod.snd e
  exact z

/-- Action along a change of base. -/
def whisker : G'.Action (prod.fst (Y := V)) where
  act a xv _ := (G'.tgt.app a, P.turn (F.arr.app a) xv.2)
  app_act _ _ _ := rfl
  act_map φ a xv _ := Prod.ext (G'.tgt.naturality φ a) (by
    change P.turn (F.arr.app _) (V.map φ _) = _
    rw [F.arr.naturality, P.turn_map]
    rfl)
  act_id x xv h := Prod.ext (by simpa using h) (by
    change P.turn (F.arr.app _) _ = _
    rw [F.map_id, P.turn_id])
  act_comp a b _ hab _ := Prod.ext (G'.tgt_comp ..) (by
    change P.turn (F.arr.app _) _ = _
    rw [F.comp, P.turn_comp])

lemma turn_whisker (a : G'.arr A) (v : V A) :
    (P.whisker F).turn a v = P.turn (F.arr.app a) v := rfl

lemma equivariant_whisker :
    (P.whisker F).Equivariant P F (prod.map f (𝟙 V)) where
  over _ := rfl
  act a xv hx := by
    rw [P.act_prod]
    exact Prod.ext (F.tgt a).symm rfl

/-- Canonical map to the action groupoid on the product. -/
def viaTurn (z : X' ⟶ V)
    (hz : ∀ {A} (a : G'.arr A),
      P.turn (F.arr.app a) (z.app (G'.src.app a)) = z.app (G'.tgt.app a)) :
    G'.Map P.gd (prod.lift f z) where
  arr := pb.lift F.arr (G'.src ≫ prod.lift f z) (by ext A a; exact F.src a)
  src _ := rfl
  tgt a := by
    change P.act _ _ _ = _
    rw [P.act_prod]
    exact Prod.ext (F.tgt a) (hz a)
  comp a b h := Subtype.ext (Prod.ext (F.comp a b h)
    (congrArg (prod.lift f z).app (G'.src_comp a b h)))

lemma viaTurn_arr (z : X' ⟶ V) (hz) :
    (P.viaTurn F z hz).arr ≫ P.map.arr = F.arr := rfl

variable {W : Space k} (Q : G'.Action (prod.fst (Y := W)))

lemma equivariant_prod (z : W ⟶ V)
    (hz : ∀ {A} (a : G'.arr A) w, z.app (Q.turn a w) = P.turn (F.arr.app a) (z.app w)) :
    Q.Equivariant P F (prod.map f z) where
  over _ := rfl
  act a _ _ := by
    rw [Q.act_prod, P.act_prod]
    exact Prod.ext (F.tgt a).symm (hz a _)

variable {P F Q}

lemma Equivariant.turn {z : W ⟶ V}
    (h : Q.Equivariant P F (prod.map f z)) (a : G'.arr A) (w : W A) :
    z.app (Q.turn a w) = P.turn (F.arr.app a) (z.app w) := by
  have e := h.act a (G'.src.app a, w) rfl
  erw [Q.act_prod, P.act_prod] at e
  have e' := congrArg Prod.snd e
  exact e'

lemma Equivariant.whisker {P' : G.Action (prod.fst (Y := W))} {z : W ⟶ V}
    (h : P'.Equivariant P (refl _) (prod.map (𝟙 _) z))
    (F : G'.Map G f) :
    (P'.whisker F).Equivariant (P.whisker F) (refl _) (prod.map (𝟙 _) z) :=
  equivariant_prod _ _ _ _ (fun a w => h.turn (F.arr.app a) w)

lemma equivariant_whisker_whisker {X'' : Space k} {G'' : GD X''}
    {f' : X'' ⟶ X} {g : X'' ⟶ X'}
    (P : G.Action (prod.fst (Y := V)))
    {F : G'.Map G f} {F' : G''.Map G f'}
    (H : G''.Map G' g) (e : H.arr ≫ F.arr = F'.arr) :
    (P.whisker F').Equivariant (P.whisker F) H (prod.map g (𝟙 _)) :=
  equivariant_prod _ _ _ _ (by
    intro A a v
    rw [turn_whisker, turn_whisker, ← e]
    rfl)

end OAI.NumberTheory.Langlands.AG.GD.Action

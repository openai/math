module

public import OAI.NumberTheory.Langlands.AG.GD.Action.Swing
public import OAI.NumberTheory.Langlands.AG.Stroke
import OAI.NumberTheory.Langlands.AG.GD.Action.Equivariant.RelativeAction
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! Invariance under right translation. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space GD

variable {k : Type} [CommRing k] {M : Space k} {G H : GD M}
    (F : Map G H (𝟙 _)) {X Y : Space k}

private def right : G.Action H.tgt where
  act a y e := H.comp y (F.arr.app a) (by simp [e])
  app_act _ _ _ := by simp
  act_map _ _ _ _ := by simp
  act_id _ _ _ := by simp
  act_comp _ _ _ _ _ := by simp [H.assoc]

private lemma right_equivariant : (right (refl G)).Equivariant (right F) (refl G) F.arr where
  over _ := by simp
  act _ _ _ := F.comp ..

structure GD.Triangle (G : GD M) {A} (x y z : G.arr A) : Prop where
  link : G.tgt.app x = G.src.app y
  comp : G.comp x y link = z

lemma Stroke.Copy.triangle [BM (Space k)] [Biv (Space k)]
    (ac : BAcyclic G.src)
    {γ : Stroke H.arr G.arr} (f : γ.f = F.arr)
    {u u' : X ⟶ H.arr} {v v' : Y ⟶ G.arr} {a : Stroke X Y}
    (s : γ.Copy u v a) (w : X ⟶ G.arr)
    (hx : ∀ {A} (x : X A), H.Triangle (u.app x) (F.arr.app (w.app x)) (u'.app x))
    (hy : ∀ {A} (y : Y A), G.Triangle (v.app y) (w.app (a.f.app y)) (v'.app y)) :
    γ.Copy u' v' a := by
  cases γ; cases f
  let P := (right_equivariant F).onRelative
  let z : X ⟶ (right F).gd.arr :=
    pb.lift w u (Space.hom_ext fun _ x => (show G.src.app _ = _ from
      (F.src _).symm.trans (hx x).link.symm))
  have e : z ≫ (right F).gd.tgt = u' := Space.hom_ext fun _ x => (hx x).comp
  have d : P.swing s.pb z rfl = v' := Space.hom_ext fun _ y => (hy y).comp
  rw [← e,← d]
  refine ⟨P.swingSquare s.pb z rfl,?_⟩
  erw [P.base_swing _ _ _ (by assumption) (ac.base (pb.isPullback ..))]
  exact s.act

end OAI.NumberTheory.Langlands.AG

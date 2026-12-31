module

public import OAI.NumberTheory.Langlands.AG.GD.Action.Turn
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-!
# Lines on the whiskered action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}
  {I : GD Z} {G : GD X} {H : GD Y} {f f' : X ⟶ Y}

lemma Map.obj_eq_of_arr (F : G.Map H f) (F' : G.Map H f') (h : F.arr = F'.arr) : f = f' := by
  ext A x
  simpa only [G.src_id] using calc
    _ = _ := (F.src (G.id.app x)).symm
    _ = _ := by rw [h]
    _ = _ := F'.src (G.id.app x)

lemma linePull_eq_of_arr (F : G.Map H f) (F' : G.Map H f') (h : F.arr = F'.arr) :
    linePull F = linePull F' := by
  cases F.obj_eq_of_arr F' h
  cases F; cases F'; cases h; rfl

namespace Action
variable (P : H.Action (prod.fst (Y := W))) (F : G.Map H f)

def lineWhisker : P.gd.lineR →ₗ[ℝ] (P.whisker F).gd.lineR :=
  linePull (P.equivariant_whisker F).map

variable {u : Z ⟶ Y ×ₛ W}

/-- The second component of a map to the action. -/
lemma turn_target (U : I.Map P.gd u) {A} (a : I.arr A) :
    P.turn ((U.arr ≫ P.map.arr).app a) ((u ≫ prod.snd).app (I.src.app a))
      = (u ≫ prod.snd).app (I.tgt.app a) := by
  change P.turn _ (u.app _).2 = (u.app _).2
  rw [← U.src, ← U.tgt]
  exact (congrArg Prod.snd (P.act_prod _ _ (U.arr.app a).2)).symm


/-- A map to the action is determined by its components. -/
lemma arr_ext {u' : Z ⟶ Y ×ₛ W} (U : I.Map P.gd u) (U' : I.Map P.gd u')
    (h : U.arr ≫ P.map.arr = U'.arr ≫ P.map.arr)
    (e : u ≫ prod.snd = u' ≫ prod.snd) :
    U.arr = U'.arr := by
  have hu := prod.hom_ext ((U.trans P.map).obj_eq_of_arr (U'.trans P.map) h) e
  apply pb.hom_ext h
  ext A a : 2
  exact (U.src a).trans ((congrArg (·.app (I.src.app a)) hu).trans (U'.src a).symm)

lemma lineWhisker_factor (U : I.Map P.gd u)
    {v : Z ⟶ X ×ₛ W} (V : I.Map (P.whisker F).gd v)
    (h : (V.arr ≫ (P.whisker F).map.arr) ≫ F.arr = U.arr ≫ P.map.arr)
    (e : v ≫ prod.snd = u ≫ prod.snd) (x) :
    linePull V (P.lineWhisker F x) = linePull U x := by
  let B := (P.equivariant_whisker F).map
  have eq := linePull_eq_of_arr (V.trans B) U (P.arr_ext _ _ h e)
  exact (linePull_trans V B x).symm.trans (DFunLike.congr_fun eq x)

lemma exists_map_whisker (U : I.Map P.gd u) {g : Z ⟶ X}
    (D : I.Map G g) (h : D.arr ≫ F.arr = U.arr ≫ P.map.arr) :
    ∃ V : I.Map (P.whisker F).gd (prod.lift g (u ≫ prod.snd)),
      V.arr ≫ (P.whisker F).map.arr = D.arr ∧
      ∀ x, linePull V (P.lineWhisker F x) = linePull U x := by
  have hz {A} (a : I.arr A) :
      (P.whisker F).turn (D.arr.app a) ((u ≫ prod.snd).app (I.src.app a)) =
        (u ≫ prod.snd).app (I.tgt.app a) := by
    change P.turn ((D.arr ≫ F.arr).app a) _ = _
    rw [h, P.turn_target]
  let V := (P.whisker F).viaTurn D _ hz
  exact ⟨V, rfl, P.lineWhisker_factor F U V h rfl⟩

lemma lineWhisker_whisker {g : Z ⟶ X} {u : Z ⟶ Y} (U : I.Map H u)
    (D : I.Map G g) (h : D.arr ≫ F.arr = U.arr) (x) :
    linePull (P.equivariant_whisker_whisker D h).map (P.lineWhisker F x) =
      P.lineWhisker U x := by
  refine P.lineWhisker_factor F (P.equivariant_whisker U).map (P.equivariant_whisker_whisker D h).map ?_ rfl x
  ext A a : 2
  exact congrArg (·.app a.val.1) h

end OAI.NumberTheory.Langlands.AG.GD.Action

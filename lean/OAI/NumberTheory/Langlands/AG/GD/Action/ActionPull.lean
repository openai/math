module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! # Pulling actions -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD.Action

open Space

variable {k : Type} [CommRing k]
variable {X Y X' : Space k} {G : GD X} {G' : GD X'}
variable {f : Y ⟶ X} (P : G.Action f)
variable {u : X' ⟶ X} (F : Map G' G u)

def pull : G'.Action (pb.snd f u) where
  act a y h := ⟨(P.act (F.arr.app a) y.val.1 (by simp [h, y.2]), G'.tgt.app a),
    by simp⟩
  app_act _ _ _ := rfl
  act_map φ a y h := Subtype.ext <| Prod.ext
    ((P.act_congr (F.arr.naturality ..) rfl).trans <|
      P.act_map _ _ _ (by simp [h, y.2]))
    (G'.tgt.naturality ..)
  act_id x y h := Subtype.ext <| Prod.ext
    ((P.act_congr (F.map_id x) rfl).trans (P.act_id _ _ <| by
      simpa [y.2] using congrArg u.app h)) (by simpa using h)
  act_comp a b y h hy := Subtype.ext <| Prod.ext
    ((P.act_congr (F.comp a b h) rfl).trans <|
      P.act_comp _ _ _ _ <| by simp [hy, y.2])
    (G'.tgt_comp ..)

lemma equivariant_pull : (P.pull F).Equivariant P F (pb.fst ..) :=
  ⟨fun y => y.2, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Langlands.AG.GD.Action

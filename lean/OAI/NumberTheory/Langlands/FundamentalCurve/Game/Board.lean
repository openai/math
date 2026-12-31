module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Site
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

/-- The affine chart with tautological labels. -/
abbrev board (res sep : Bool) (c : Context G.Z) : ((g.curve res).stage sep c).Test :=
  (g.curve res).point sep (g.grid res c) (𝟙 c)

@[simp] theorem under_board (res sep) (c) :
    (g.curve res).under (g.board res sep c) = g.grid res c := rfl
@[simp] theorem label_board (res sep) (c) :
    (g.curve res).label (g.board res sep c) = 𝟙 c := rfl

variable {res sep : Bool}
local notation "F" => g.curve res

variable {c d : Context G.Z}

abbrev atLabel (X : ((F).stage sep c).Test) : (g.stack c).Test :=
  (F).evalObj ((F).under X) ((F).label X)

/-- The chart evaluation of a labelled point. Even in the separated case we
use the *actual* label. -/
abbrev land (X : ((F).stage sep c).Test) : g.Chart c →ₐ[k] X.base.unop :=
  (g.stage c).coeffAt (g.atLabel X)

/-- The canonical arrow to the chart point. -/
def hit (X : ((F).stage sep c).Test) : X ⟶ g.board res sep c :=
  (F).stageArr ((F).arr ((F).label X) (Record.Chart.toChart (g.atLabel X))) (by
    rw [label_board, (F).subst_arr, Category.comp_id]
    apply (F).agree_refl)


theorem base_hit (X : ((F).stage sep c).Test) :
    baseMap (g.hit X) = Record.Chart.pt (g.atLabel X) :=
  Record.Chart.base_toChart _

theorem subst_hit (X : ((F).stage sep c).Test) :
    (F).subst ((F).forget (g.hit X)) = (F).label X := rfl

theorem on_eq (I : ((F).stage sep c).Eqn) (X) :
    I.on X = (I.on (g.board res sep c)).map (g.land X) := by
  have h := I.map (g.hit X)
  rw [g.base_hit] at h
  exact h.symm

/-- Taking a row step. -/
def gridRow (r : (g.stage c).Rows) : g.grid res c ⟶ g.grid res c :=
  (F).fiberMap ((g.stage c).recordChart.step r)

theorem subst_gridRow (r : (g.stage c).Rows) : (F).subst (g.gridRow r) = 𝟙 c := rfl

theorem coeff_gridRow (r : (g.stage c).Rows) :
    coeff (baseMap (g.gridRow (res := res) r)) = (g.stage c).rowMap r := by
  exact congrArg coeff
    (((F).baseMap_fiberMap _ _ _).trans ((g.stage c).recordChart.base_step r))

def boardRow (r : (g.stage c).Rows) : g.board res sep c ⟶ g.board res sep c :=
  (F).stageArr (g.gridRow r) (by
    rw [subst_gridRow, label_board, Category.id_comp]
    apply (F).agree_refl)

theorem forget_boardRow (r : (g.stage c).Rows) :
    (F).forget (g.boardRow (sep := sep) r) = g.gridRow r := rfl

theorem coeff_boardRow (r : (g.stage c).Rows) :
    coeff (baseMap (g.boardRow (res := res) (sep := sep) r)) = (g.stage c).rowMap r :=
  g.coeff_gridRow (res := res) r

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

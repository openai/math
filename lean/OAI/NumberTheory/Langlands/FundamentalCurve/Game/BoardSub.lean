module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.TransportOne.Arrive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

variable {c d : Context G.Z} {u : c ⟶ d}
variable {res sep : Bool}
local notation "F" => g.curve res

abbrev move (u : c ⟶ d) :=
  (Record.transport _ _).one (g.system.map u)

/-- The substitution plan used in the diagram. -/
def plan (u : c ⟶ d) : g.Plan u :=
  (g.move u).plan

/-- Substitution with arbitrary placement. -/
def originSub (p : g.Plan u) :
    (g.diagram.map u).obj (g.origin c) ⟶ g.origin d :=
  (g.move u).sub p

theorem coeff_originSub (p : g.Plan u) :
    coeff (baseMap (g.originSub p)) = g.map p :=
  congrArg coeff ((g.move u).base_sub p)

theorem origin_eval (I : (g.stack d).Eqn) (p : g.Plan u) :
    I.on ((g.diagram.map u).obj (g.origin c)) = (I.on (g.origin d)).map (g.map p) :=
  (g.move u).eqn_on p I

theorem grid_eval (I : (g.stack d).Eqn) (p : g.Plan u) :
    I.on ((F).evalObj (g.grid res c) u) = (I.on (g.origin d)).map (g.map p) :=
  g.origin_eval I p

/-- Curve-site arrow. -/
def gridSub (p : g.Plan u) : g.grid res c ⟶ g.grid res d :=
  (F).arr u (g.originSub p)

theorem subst_gridSub (p : g.Plan u) : (F).subst (g.gridSub p) = u := rfl

theorem coeff_gridSub (p : g.Plan u) :
    coeff (baseMap (g.gridSub (res := res) p)) = g.map p :=
  g.coeff_originSub p

/-- Stage-site arrow. -/
def boardSub (p : g.Plan u) :
    ((F).sub sep u).obj (g.board res sep c) ⟶ g.board res sep d :=
  (F).stageArr (g.gridSub p) (by
    rw [subst_gridSub, Frame.label_sub, label_board, label_board, Category.id_comp,
      Category.comp_id]
    apply (F).agree_refl)

theorem forget_boardSub (p : g.Plan u) :
    (F).forget (g.boardSub (sep := sep) p) = g.gridSub p := rfl

theorem coeff_boardSub (p : g.Plan u) :
    coeff (baseMap (g.boardSub (res := res) (sep := sep) p)) = g.map p :=
  g.coeff_gridSub (res := res) p

theorem restrict_sub_on (I : ((F).stage sep d).Eqn) (p : g.Plan u) :
    (I.restrict ((F).sub sep u)).on (g.board res sep c) =
      (I.on (g.board res sep d)).map (g.map p) := by
  have h := I.map (g.boardSub p)
  rw [g.coeff_boardSub] at h
  exact h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

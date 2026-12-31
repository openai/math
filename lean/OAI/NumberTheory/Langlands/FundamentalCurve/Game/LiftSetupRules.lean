module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Curve
public import OAI.NumberTheory.Langlands.Rules

/-! # Rules for comparing setups -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open CategoryTheory Sites Context Forms HeckeLFunctions
open scoped CompactlySupported

variable {k : Type} [Field k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
variable (g : Game G k) {A : Arena G} (s : Scores A g.R)

/-- A mode with action and compatible approvals. -/
structure Works (o : G.Retained) (α) : Prop where
  compatible (X) : Approvals.approved α X ⊆ (g.xMarks s o).approvals.approved X
  turn (z : G.Z) :
    (g.xMode s α).Compare (g.xMode s α)
      (g.diagram.map (Context.shift _ z)) (G.turn z)

/-- Unary rules, including for intrinsic mode. -/
structure XSetupRules : Prop where
  good (α) : (g.xMode s α).Good
  works (o) : g.Works s o (g.xMarks s o).approvals
  compare (o α) : g.Works s o α → (g.xMode s α).Compare (g.xSetup s o) (.id _) .id

/-- Comparison rules for X, C, powers of C. -/
structure SetupRules : Prop extends g.XSetupRules s where
  cGood (r o) : (g.cSetup r s o).Good
  powerGood (r o P) : (g.powerSetup r s o P).Good
  via (r o) : g.Works s o (g.viaAp r s o)
  enter (r o) : (g.cSetup r s o).Compare (g.xVia r s o) (g.enter r) .id
  exact (r o X) : (g.cSetup r s o).dec ((g.enter r).obj X) = (g.xVia r s o).dec X
  marksEnter (r o i) : (g.cMarks r s o i).restrict (g.enter r) = g.xMarks s o i
  marksRelax (o i) : (g.cMarks false s o i).restrict (g.relaxStage true _) = g.cMarks true s o i
  cTurn (r o z) :
    (g.cSetup r s o).Compare (g.cSetup r s o)
      ((g.curve r).sub true (Context.shift _ z)) (G.turn z)
  cRelax (o) :
    (g.cSetup false s o).Compare (g.cSetup true s o) (g.relaxStage true _) .id
  viaRelax (o) :
    (g.xVia false s o).Compare (g.xVia true s o) (.id _) .id
  powerSub (r o) {P Q : Permission G.Z} (f : P ⟶ Q) :
    (g.powerSetup r s o Q).Compare (g.powerSetup r s o P)
      ((g.curve r).sub true f.sub) (G.divPull f)
  powerRelax (o P) :
    (g.powerSetup false s o P).Compare (g.powerSetup true s o P) (g.relaxStage true _) .id
  powerCoord (r o P i) :
    (g.cSetup r s o).Compare (g.powerSetup r s o P)
      ((g.curve r).sub true (coord P.ctx i).toOne) (P.unary G.Pt i)
  powerOne (r o) :
    (g.cSetup r s o).Compare (g.powerSetup r s o (Permission.single G.Z))
      (.id _) (Permission.unaryEquiv G.Z G.Pt).toLinearMap
  powerOneSymm (r o) :
    (g.powerSetup r s o (Permission.single G.Z)).Compare (g.cSetup r s o)
      (.id _) (Permission.unaryEquiv G.Z G.Pt).symm.toLinearMap

section
variable {Z : Type} [Group Z] {c d : Context Z}
variable (F : Frame k Z) (sep : Bool) (u : c ⟶ d)

/-- Motion at home. -/
def homeSub {X} (h : F.good X) (h' : F.good ((F.P.map u).obj X)) :
    (F.sub sep u).obj (F.home sep X h) ⟶ F.home sep _ h' :=
  F.toHome (s := u)
    (show F.Agree sep (F.test X h) (𝟙 c ≫ u) u from by
      rw [Category.id_comp]; exact F.agree_refl _ _)
    (𝟙 ((F.P.map u).obj X))

lemma homeSub_base {X} (h : F.good X) (h' : F.good ((F.P.map u).obj X)) :
    baseMap (homeSub F sep u h h') = 𝟙 _ :=
  baseMap_id ((F.P.map u).obj X)

end

variable (r : Bool) (u : free G.Z 1 ⟶ free G.Z 1)
variable (X : (g.stack (free G.Z 1)).Test)

omit [ContinuousConstSMul G.Z G.Pt] in
lemma good_one : (g.curve r).good X := g.good_close r (fun i j => by rw [Subsingleton.elim i j]) X

/-- Comparison of motions when entering the curve. -/
def enterMap :
    ((g.curve r).sub true u).obj ((g.enter r).obj X) ⟶
      (g.enter r).obj ((g.diagram.map u).obj X) :=
  homeSub (g.curve r) true u (good_one g r X) (good_one g r _)

omit [ContinuousConstSMul G.Z G.Pt] in
lemma enterMap_base : baseMap (g.enterMap r u X) = 𝟙 _ :=
  homeSub_base (g.curve r) true u (good_one g r X) (good_one g r _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

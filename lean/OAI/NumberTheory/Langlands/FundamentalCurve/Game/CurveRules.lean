module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.PatternLaws

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

variable {A : Arena G} (s : Scores A g.R)
variable [ContinuousConstSMul G.Z G.Pt]

/-- Unary-stack laws (including at Lie level). -/
structure SingleRules : Prop where
  single : (g.single s).Fracs
  single_chart : (g.single s).Chart (g.origin C₁)
  single_on (a) :
    ((g.single s).ord a).on (g.origin C₁) = (g.stage C₁).unaryIdeal 1 s a
  single_turn (a z) :
    ((g.single s).ord a).restrict (g.diagram.map (Context.shift _ z)) =
      (g.single s).ord (a.turn z)
  single_regular {c} (u : c ⟶ C₁) :
    (g.single s).Regular ((g.diagram.map u).obj (g.origin c))

/-- Basic laws of the separated curve (not including recovery, or the formalism
of soft modules in addition to ideals). -/
structure CurveRules : Prop extends g.SingleRules s where
  double (p) : (g.double p).Fracs
  double_chart (p) : (g.double p).Chart (g.origin _)
  double_on (p b) :
    ((g.double p).ord b).on (g.origin (two G.Z p)) = g.graphIdeal p b
  double_regular {c} (u : c ⟶ C₂) (h : (u.label 0).leg ≠ (u.label 1).leg) :
    (g.double ⊥).Regular ((g.diagram.map u).obj (g.origin c))
  playable : g.Playable
  tubeLaw (res) : (g.curve res).TubeLaw
  single_descends (res a) :
    (g.curve res).Descends (c := C₁) ((g.single s).ord a)
  double_descends (res a) :
    (g.curve res).Descends (c := C₂) ((g.double ⊥).ord a)
  laws (res sep) : (g.curve res).PatternLaws sep (g.line res s sep) (g.plane res sep)
  line_chart (res sep) : (g.line res s sep).Chart (g.board res sep C₁)
  plane_chart (res sep) : (g.plane res sep).Chart (g.board res sep C₂)
  line_board (res sep a) :
    ((g.line res s sep).ord a).on (g.board res sep C₁) =
      (g.stage C₁).unaryIdeal 1 s a
  plane_board (res sep b) :
    ((g.plane res sep).ord b).on (g.board res sep C₂) =
      g.graphIdeal ⊥ b

namespace CurveRules
variable {g s} (h : g.CurveRules s) (res sep : Bool)
include h

theorem line_on (a) (X) :
    ((g.line res s sep).ord a).on X = ((g.single s).ord a).on (g.atLabel X) :=
  (g.curve res).descend_on _ (h.single_descends res a) sep X

theorem plane_on (a) (X) :
    ((g.plane res sep).ord a).on X = ((g.double ⊥).ord a).on (g.atLabel X) :=
  (g.curve res).descend_on _ (h.double_descends res a) sep X

theorem line_quot :
    (g.line res s true).restrict ((g.curve res).quot C₁) = g.line res s false :=
  (g.curve res).marking_quot _ (h.single_descends res)

theorem plane_quot :
    (g.plane res true).restrict ((g.curve res).quot C₂) = g.plane res false :=
  (g.curve res).marking_quot _ (h.double_descends res)

end CurveRules
end OAI.NumberTheory.Langlands.FundamentalCurve.Game

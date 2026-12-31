module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Descend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.CurveUnary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

variable {A : Arena G}
local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

/-- Unary-stack orders. -/
abbrev single (s : Scores A g.R) : Marks G.Pt (g.stack C₁) :=
  (g.stage C₁).umarks 1 s

/-- Unary orders on Y or on the separated curve. -/
def line (res : Bool) (s : Scores A g.R) (sep : Bool) :
    Marks G.Pt ((g.curve res).stage sep C₁) :=
  (g.curve res).marking (c := C₁) (g.single s) sep

/-- Graph orders on the square. -/
def plane (res sep : Bool) :
    Marks G.Z ((g.curve res).stage sep C₂) :=
  (g.curve res).marking (c := C₂) (g.double ⊥) sep

variable (res : Bool)

theorem line_false (s : Scores A g.R) :
    g.line res s false = (g.single s).restrict ((g.curve res).eval C₁) := rfl

theorem plane_false :
    g.plane res false = (g.double ⊥).restrict ((g.curve res).eval C₂) := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

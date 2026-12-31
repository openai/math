module

public import OAI.Geometry.Langlands.EF.Scale

/-! Interface between Assembly Worker and Outer. -/
@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

variable (s : Scale)

def G := 2^s.h / 8

abbrev Chunk := Fin s.Q → Bool
abbrev File := Fin (G s) → Chunk s
abbrev Prog := BitVec (s.tiny 13 / s.T)

end OAI.Geometry.Langlands.EF.Assembly

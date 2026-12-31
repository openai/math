module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace

/-- Embedding into a complete space. -/
class HaveComplete : Prop where
  exists_complete (S : RawSpace ℝ) : ∃ T : Space, Nonempty (S.NomEmb T)

theorem exists_complete [HaveComplete] (S : RawSpace ℝ) : ∃ T : Space, Nonempty (S.NomEmb T) :=
  HaveComplete.exists_complete S

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace

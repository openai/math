module
public import OAI.NumberTheory.EllipticRank.Desk.Luxury
import OAI.NumberTheory.EllipticRank.Low.Final

public section
namespace OAI.NumberTheory.EllipticRank.Desk

theorem luxury : Luxury := by
  intro z r a h
  obtain ⟨o, ok⟩ := Low.solve a
  exact ⟨o, fun _ => ⟨ok, h⟩⟩

end OAI.NumberTheory.EllipticRank.Desk

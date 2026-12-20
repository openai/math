module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.MiddleLaw

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

/-- Centered volume projection laws from the basic centered laws. -/
public class MiddleService : Prop where
  proveMiddle {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw] : S.MiddleLaw

end OAI.NumberTheory.BSD.RADCOM.C09.Sky

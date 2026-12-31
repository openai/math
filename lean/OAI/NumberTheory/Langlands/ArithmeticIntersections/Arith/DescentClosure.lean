module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.DescentProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Exact cut and balanced-form descent, for Paper 1 `uni:v-lattice` & Paper 2 `fc:O7:descent` (exact through-spectator part). -/
public theorem descentAPI : DescentAPI := by
  exact @Mirror.descent HaveTiltTrick.proved ECRetAPI.proved Spectator.priceAPI
    Spectator.modelAPI Elim.wrapAPI wireLiftAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

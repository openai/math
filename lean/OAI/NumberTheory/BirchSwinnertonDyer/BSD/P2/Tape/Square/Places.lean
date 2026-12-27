module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Pressure


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open H Rx _root_.CategoryTheory CategoryTheory
open Filter

namespace Tape

universe u
variable {A : Arith.{u}}
variable {F : Level} {W : ℝ} {D P Q R S : Rx}

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]

namespace Square

/-- The place length of the square equals the local contact integral at
that place. In particular, independent of the prior and width (in range). -/
theorem placeLen_eq (sq : Square F W D P Q) (v : Place F) :
    T.placeLen W D P Q v = P.localContact Q v := by
  exact Wild.length T v (Wild.trueLight T) sq

theorem placeLen_hasSum (sq : Square F W D P Q) :
    HasSum (T.placeLen W D P Q : Place F → ℝ) (P.contact Q) := by
  rw [funext (sq.placeLen_eq T)]
  exact hasSum_localContact sq.left sq.right sq.apart

theorem placeLen_support (sq : Square F W D P Q) :
    (Function.support (T.placeLen W D P Q : Place F → ℝ)).Finite := by
  rw [funext (sq.placeLen_eq T)]
  exact finite_support_localContact sq.left.reg.compact sq.right.reg.compact

theorem exhausted (sq : Square F W D P Q) :
    HasSum (fun v => (A.shiftAt F v).localGap (T.lat W D) (T.sumKernel W D P Q))
      (dgap (T.lat W D) (T.sumKernel W D P Q)) := by
  rw [sq.total T]
  exact sq.placeLen_hasSum T

end Square

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

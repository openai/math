module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch

/-!
# Basic tape bookkeeping
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Mixed
open P2 Log


namespace Reel
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {α : Type} (r : Reel α)

lemma span (i) : (r.band i).t - (r.band i).s = r.l.val i :=
  add_sub_cancel_left ..

lemma scaled_span : ScaledModerate r.b.v r.b.T
    (fun i => ((r.band i).t - (r.band i).s)⁺) := by
  have e : (fun i => ((r.band i).t - (r.band i).s)⁺) = fun i => r.l.val i := by
    funext i
    rw [span]
    exact posPart_eq_self.mpr (r.l.property _)
  rw [e]
  exact r.b.scaledModerate_of_expLin r.l.val.expLin

variable (R : Realization) [R.World] {m n : BSD.Shape}

lemma mat_tidy (M : Matrix n m ℤ) : r.Tidy (r.mat R M) :=
  ⟨R.good_archInt r.x r.scaled_span M, fun i => R.archInt_over ((r.B i).mem ()) _⟩

lemma clean (m : BSD.Shape) : R.plot.Clean r.b (r.live R) (r.roll R m) :=
  (r.mat_tidy R (1 : Matrix m m ℤ)).congr fun _ => R.archInt_one ..

end Reel
end BSD.P4.Mixed

end OAI.NumberTheory.BirchSwinnertonDyer
